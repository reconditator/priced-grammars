"""The forced law's skeleton tables and the numerics its towers share (`forced.py` is the facade; its docstring
holds the mathematics).

`skeleton(base)` builds, once per base, the condensation, stays, exit rules, stay rows and child tables every forced
law of that base reads (`Skeleton`), each cyclic component's local tables (`_Part`) and the plan of its exit-free
parts (`_Plan`); `Ranges` is the setting `(L_C, W_C)`. The shared numerics: log-sum-exp, the a-priori rounding pads,
the exit-free linear systems solved part by part with a checked super- and subsolution, the per-component sums of
out-of-component values, and the cycle sums of a no-choice component's closed forms. `CLOSED_FORMS` is read here at
every call by the pair, size and bound readings (`forced_pairs`, `forced_one_law`): set it on this module.
"""

from __future__ import annotations

import math
import weakref
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.linalg as sla
import scipy.sparse as sp
from scipy.sparse import csgraph

from ... import graph
from ..._frozen import set_frozen
from ...draw import pricing_rows
from ...errors import InvalidArgument, SolveFailed, WrongType
from ...moves.frame import read_pricing
from ...priced import PricedGrammar
from ...sample import whole_number

U = 2.0 ** -53
WIDEST = 2 ** 52  # the largest count a range may reach (integers exact in a double)
GRID_STATES = 6_000_000  # the most states (rules × counts × counts) of one component's pair tower
CLOSED_FORMS = True  # read a no-choice component by its closed forms (False: on its count tower, the tests' cross-check)
SIGN = np.array([-1.0, 0.0, 1.0])  # lower, value, upper


@dataclass(frozen=True)
class Ranges:
    """One range `(L_C, W_C)` per cyclic component (in condensation order): the entry draws `U{L, …, L + w − 1}`."""

    L: tuple[int, ...]
    w: tuple[int, ...]

    def __post_init__(self) -> None:
        if not (isinstance(self.L, Iterable) and isinstance(self.w, Iterable)):
            raise WrongType("Ranges(L, w) takes two sequences of ints, one entry per cyclic component")
        L = tuple(whole_number(x, "a range's L") for x in self.L)
        w = tuple(whole_number(x, "a range's w", least=1) for x in self.w)
        if len(L) != len(w):
            raise InvalidArgument("a range is (L, w) with L >= 0 and w >= 1, one per cyclic component")
        if any(a + b - 1 >= WIDEST for a, b in zip(L, w)):
            raise InvalidArgument(f"a range's largest count is below 2^52, got {max(a + b - 1 for a, b in zip(L, w))}")
        set_frozen(self, L=L, w=w)

    @classmethod
    def base(cls, n: int) -> "Ranges":
        """`L ≡ 0`, `w ≡ 1`: every count is zero, the caller's law."""
        return cls((0,) * n, (1,) * n)

    def __len__(self) -> int:
        return len(self.L)

    def top(self, k: int) -> int:
        """The largest count component `k` draws: `L + w − 1`."""
        return self.L[k] + self.w[k] - 1

    def deeper(self, k: int, d: int = 1) -> "Ranges":
        """`L_k + d`."""
        L = list(self.L)
        L[k] += int(d)
        return Ranges(tuple(L), self.w)

    def can_deepen(self, k: int, d: int = 1) -> bool:
        """Whether `deeper(k, d)` keeps every count below `WIDEST`."""
        return self.L[k] + int(d) + self.w[k] - 1 < WIDEST

    def wider(self, k: int) -> "Ranges":
        """`w_k` up one step: `+1` below 8, doubled from 8."""
        w = list(self.w)
        w[k] = w[k] + 1 if w[k] < 8 else 2 * w[k]
        return Ranges(self.L, tuple(w))

    def can_widen(self, k: int) -> bool:
        """Whether `wider(k)` keeps every count below `WIDEST`."""
        w = self.w[k] + 1 if self.w[k] < 8 else 2 * self.w[k]
        return self.L[k] + w - 1 < WIDEST

    @property
    def is_base(self) -> bool:
        """Whether every count is zero (`L ≡ 0`, `w ≡ 1`)."""
        return all(x == 0 for x in self.L) and all(x == 1 for x in self.w)


def logsumexp(a: Any, axis: int | None = None) -> Any:
    """`ln Σ e^a` (along `axis`): `-inf` for an empty or all-`-inf` sum (numpy alone: called per node)."""
    a = np.asarray(a, dtype=float)
    if a.size == 0:
        return -np.inf if axis is None else np.full(np.delete(a.shape, axis), -np.inf)
    m = np.max(a, axis=axis, keepdims=True)
    m = np.where(np.isfinite(m), m, 0.0)
    with np.errstate(divide="ignore", under="ignore", invalid="ignore"):
        out = np.log(np.sum(np.exp(a - m), axis=axis, keepdims=True)) + m
    return float(out.reshape(())) if axis is None else np.squeeze(out, axis=axis)


def _lse_at(acc: np.ndarray, index: np.ndarray, values: np.ndarray) -> None:
    """`acc[..., index[t]] ⊕= values[..., t]` (log-sum-exp, in place; the leading axes broadcast)."""
    if acc.ndim == 1:
        np.logaddexp.at(acc, index, values)
        return
    for ch in range(acc.shape[0]):
        np.logaddexp.at(acc[ch], index, values[ch])


# -- the skeleton's tables, once per base -----------------------------------------------------------------------

_SKELETONS: "weakref.WeakKeyDictionary[PricedGrammar, Skeleton]" = weakref.WeakKeyDictionary()


def skeleton(base: PricedGrammar) -> "Skeleton":
    """The tables of `base`'s skeleton and law that every forced law of it reads (built once per base)."""
    base = read_pricing(base)
    sk = _SKELETONS.get(base)
    if sk is None:
        sk = Skeleton(base)
        _SKELETONS[base] = sk
    return sk


class Skeleton:
    """The condensation, stays, exit rules, stay rows and child tables of a base pricing, with the caches its forced
    laws share (keyed by the ranges below each component, so a step on one component recomputes only what lies above
    it)."""

    def __init__(self, base: PricedGrammar):
        g = base.grammar
        self._base = weakref.ref(base)  # its laws hold the base: these tables go when it does
        self.grammar = g
        nR, nP = len(g.rules), len(g.productions)
        self.n_rules, self.n_prods = nR, nP
        rows = pricing_rows(base)  # the drawing layer's one read of the pricing output
        self.logP = rows.log
        if not np.all(np.isfinite(self.logP)):
            raise InvalidArgument("the forced law reads a strictly positive base law")
        comps = g.condensation
        self.comps = comps
        comp_of = graph.component_of(comps, nR)
        self.comp_of = comp_of
        self.cyclic = tuple(k for k, c in enumerate(comps) if c.cyclic)  # condensation indices, bottom-up
        cyc_pos = np.full(len(comps), -1, dtype=np.int64)
        cyc_pos[list(self.cyclic)] = np.arange(len(self.cyclic))
        self.cyc_pos = cyc_pos
        self.cyc = cyc_pos[comp_of]  # per rule: its cyclic component's position, or -1
        self.prod_rule = np.asarray(g.prod_rule, dtype=np.int64)
        self.children = [tuple(g.rule_positions[name] for name in p.refs) for p in g.productions]
        self.rule_prods = [[] for _ in range(nR)]
        for p, R in enumerate(self.prod_rule):
            self.rule_prods[int(R)].append(p)
        self.position = {p.key: k for k, p in enumerate(g.productions)}
        cyc_rule = self.cyc >= 0
        # in-component children positions, stays, exit rules, the stay row
        self.inside = [tuple(i for i, S in enumerate(self.children[p])
                             if cyc_rule[S] and comp_of[S] == comp_of[self.prod_rule[p]]) for p in range(nP)]
        self.stay = np.array([bool(self.inside[p]) for p in range(nP)], dtype=bool)
        self.is_exit_rule = np.zeros(nR, dtype=bool)  # a rule of a cyclic component with at least one exit
        for R in np.flatnonzero(cyc_rule):
            self.is_exit_rule[R] = not all(self.stay[p] for p in self.rule_prods[R])
        self.logPf = np.full(nP, -np.inf)
        for R in np.flatnonzero(cyc_rule):
            ps = [p for p in self.rule_prods[R] if self.stay[p]]
            z = logsumexp(self.logP[ps])
            self.logPf[ps] = self.logP[ps] - z
        # reach-a-component: a cyclic component reachable from the rule (bottom-up over the condensation)
        reaches_cyclic = np.zeros(len(comps), dtype=bool)
        self.child_comps: list[tuple[int, ...]] = []
        for k, c in enumerate(comps):
            below = sorted({int(comp_of[S]) for R in c.rules for p in self.rule_prods[R] for S in self.children[p]}
                           - {k})
            self.child_comps.append(tuple(below))
            reaches_cyclic[k] = c.cyclic or bool(reaches_cyclic[below].any()) if below else c.cyclic
        self.reaches_cyclic = reaches_cyclic[comp_of]  # per rule
        self.reaching_kids = [tuple(i for i, S in enumerate(self.children[p]) if self.reaches_cyclic[S]) for p in range(nP)]
        self.logPlr = np.full(nP, -np.inf)
        for R in np.flatnonzero(~cyc_rule & self.reaches_cyclic):
            ps = [p for p in self.rule_prods[R] if self.reaching_kids[p]]
            z = logsumexp(self.logP[ps])
            self.logPlr[ps] = self.logP[ps] - z
        self.lr = np.isfinite(self.logPlr)
        self.coef_mag = [abs(float(a)) + sum(abs(float(x)) for x in (b, c) if np.isfinite(x))
                         for a, b, c in zip(self.logP, self.logPf, self.logPlr)]  # the row logs a node may add
        self.start = g.start_index
        reach = graph.reachable(g.C_sparse, g.prod_rule, nR, self.start)
        self.reach_rule = reach  # per rule: reachable from the start
        self.reachable = np.array([bool(reach[list(comps[k].rules)].any()) for k in self.cyclic], dtype=bool)
        self.start_cyclic = bool(cyc_rule[self.start])
        self.cyclic_reached = bool(self.reachable.any())
        # per cyclic component: local tables
        self.local = np.full(nR, -1, dtype=np.int64)
        for c in comps:
            self.local[list(c.rules)] = np.arange(len(c.rules))
        self.parts = [_Part(self, k) for k in self.cyclic]
        # sampling rows: the caller's (checked to sum to one), the stay rows, the component-reaching rows
        self.rows = rows.cumulative()
        Pf, Plr = np.exp(self.logPf), np.exp(self.logPlr)
        self.forced_rows = [self._row([p for p in self.rule_prods[R] if self.stay[p]], Pf) if self.is_exit_rule[R] else None
                            for R in range(nR)]
        self.lr_rows = [self._row([p for p in self.rule_prods[R] if self.lr[p]], Plr)
                        if self.lr[self.rule_prods[R]].any() else None for R in range(nR)]
        self.ref_count = [len(c) for c in self.children]
        # caches
        self._intern: dict[Any, int] = {}
        self.pair_cache: dict[tuple, Any] = {}
        self.size_cache: dict[tuple, Any] = {}
        self.bound_cache: dict[tuple, Any] = {}
        self.vector_cache: dict[tuple, Any] = {}

    def __reduce__(self) -> tuple[Any, ...]:
        return skeleton, (self._base(),)  # the tables of its base, wherever that is copied to

    @staticmethod
    def _row(prods: list[int], P: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """A rule's productions and cumulative row (a restricted row renormalised: a stay row, a
        component-reaching row)."""
        prods = np.asarray(prods, dtype=np.int64)
        cum = np.cumsum(P[prods])
        cum /= cum[-1]
        return prods, cum

    def intern(self, key: Any) -> int:
        """A small whole number for a cache key, the same for equal keys."""
        got = self._intern.get(key)
        if got is None:
            got = len(self._intern)
            self._intern[key] = got
        return got

    def trim(self) -> None:
        """Bound the caches (they are keyed by settings; a long search adds many)."""
        for cache in (self.pair_cache, self.size_cache, self.bound_cache, self.vector_cache):
            if len(cache) > 400_000:
                cache.clear()


class _Plan:
    """The strongly connected parts of the exit-free rules of one component under "carries the count on to" (a stay's
    in-component child that is exit-free), grouped by level so that every part reads only parts of lower levels."""

    def __init__(self, m: int, owner: np.ndarray, kid: np.ndarray):
        self.m, self.owner, self.kid = m, owner, kid
        g = sp.csr_matrix((np.ones(len(owner)), (owner, kid)), shape=(m, m))
        ncomp, lab = csgraph.connected_components(g, directed=True, connection="strong")
        size = np.bincount(lab, minlength=ncomp)
        a, b = lab[owner], lab[kid]
        cross = a != b
        lev = np.zeros(ncomp, dtype=np.int64)
        for _ in range(ncomp + 1):
            new = lev.copy()
            np.maximum.at(new, a[cross], lev[b[cross]] + 1)
            if np.array_equal(new, lev):
                break
            lev = new
        rule_level = lev[lab]
        single = size[lab] == 1
        self.levels = []
        for ell in range(int(lev.max()) + 1 if ncomp else 0):
            at = rule_level[owner] == ell
            members = np.flatnonzero(rule_level == ell)
            bigs = []
            for c in np.unique(lab[members][~single[members]]):
                mem = np.flatnonzero(lab == c)
                bigs.append((mem, np.flatnonzero(at & (a == c) & (b == c))))
            self.levels.append((members, members[single[members]], np.flatnonzero(at & cross),
                                np.flatnonzero(at & (owner == kid) & single[owner]), bigs))


class _Part:
    """One cyclic component's local tables: its rules, stays, exit rules and exit-free rules, children (local), the
    no-choice cycle when it is one."""

    def __init__(self, sk: Skeleton, k: int):
        comp = sk.comps[k]
        self.k = k
        self.rules = np.array(comp.rules, dtype=np.int64)
        n = len(self.rules)
        self.n = n
        prods = [p for R in comp.rules for p in sk.rule_prods[R]]
        self.prods = np.array(prods, dtype=np.int64)
        self.rule_of = sk.local[sk.prod_rule[self.prods]]
        rows, cols, vals = [], [], []
        for i, p in enumerate(prods):
            for pos in sk.inside[p]:
                rows.append(i)
                cols.append(sk.local[sk.children[p][pos]])
                vals.append(1.0)
        self.inside_csr = sp.csr_matrix((vals, (rows, cols)), shape=(len(prods), n))
        self.inside_csr.sum_duplicates()
        self.stays = np.array([p for p in prods if sk.stay[p]], dtype=np.int64)
        self.stay_rule = sk.local[sk.prod_rule[self.stays]]
        self.stay_kids = [np.array([sk.local[sk.children[p][pos]] for pos in sk.inside[p]], dtype=np.int64)
                          for p in self.stays]
        self.stay_k = np.array([len(c) for c in self.stay_kids], dtype=np.int64)
        flat = [c for kids in self.stay_kids for c in kids]
        self.flat_kids = np.array(flat, dtype=np.int64)
        self.flat_owner = np.repeat(np.arange(len(self.stays)), self.stay_k)
        self.seg = np.concatenate([[0], np.cumsum(self.stay_k)[:-1]]).astype(np.int64)
        self.max_rule_prods = max(len(sk.rule_prods[R]) for R in comp.rules)
        # exit rules and exit-free rules
        self.is_exit_rule = sk.is_exit_rule[self.rules]
        self.ef = np.flatnonzero(~self.is_exit_rule)
        self.m = len(self.ef)
        self.ef_pos = np.full(n, -1, dtype=np.int64)
        self.ef_pos[self.ef] = np.arange(self.m)
        self.stay_at_exit_rule = self.is_exit_rule[self.stay_rule]
        self.exit_groups = self._grouped(self.stay_at_exit_rule)
        self.ef_groups = self._grouped(~self.stay_at_exit_rule)
        self.exit_flat = np.repeat(self.stay_at_exit_rule, self.stay_k)
        if self.m:
            self._exit_free(sk)
        # the no-choice cycle: every rule one stay, that stay one in-component child
        per_rule = np.bincount(self.stay_rule, minlength=n)
        self.no_choice = bool(np.all(per_rule == 1) and np.all(self.stay_k == 1))
        if self.no_choice:
            nxt = np.empty(n, dtype=np.int64)
            stay_of = np.empty(n, dtype=np.int64)
            for i, p in enumerate(self.stays):
                nxt[self.stay_rule[i]] = self.stay_kids[i][0]
                stay_of[self.stay_rule[i]] = i
            order = [0]
            while len(order) < n:
                order.append(int(nxt[order[-1]]))
            self.cycle = np.array(order, dtype=np.int64)  # local rules round the cycle
            self.cycle_pos = np.empty(n, dtype=np.int64)
            self.cycle_pos[self.cycle] = np.arange(n)
            self.cycle_stay = stay_of[self.cycle]  # index into `stays` per cycle position
            g = self.is_exit_rule[self.cycle]
            gpos = np.flatnonzero(g)
            if not len(gpos):
                raise SolveFailed("a no-choice cycle without an exit rule is not productive")
            self.g = len(gpos)  # g_C: the exit rules on the cycle
            self.exit_at = gpos  # cycle positions of the exit rules
            self.seg_start = (np.roll(gpos, 1) + 1) % n  # the first position of each exit rule's segment
            nxt_exit = np.searchsorted(gpos, np.arange(n))
            self.seg_of = np.where(nxt_exit == len(gpos), 0, nxt_exit)  # per cycle position: the exit rule it reaches
            self.seg_len = (gpos - self.seg_start) % n + 1

    def _grouped(self, sel: np.ndarray) -> dict:
        out = {}
        for kk in sorted(set(self.stay_k[sel].tolist())):
            idx = np.flatnonzero(sel & (self.stay_k == kk))
            out[kk] = (idx, np.array([self.stay_kids[i] for i in idx], dtype=np.int64).reshape(len(idx), kk))
        return out

    def _exit_free(self, sk: Skeleton) -> None:
        """The exit-free rules' tables: one TERM per (exit-free stay, in-component child that is exit-free) — the
        child that may carry the count on at the same count — the plan of their parts, and the check that the
        continuation walk reaches an exit rule."""
        owners, kids, ess, offset = [], [], [], 0
        self.ef_mask, self.ef_offset = {}, {}
        es_owner = []
        for kk, (idx, kid) in self.ef_groups.items():
            mask = self.ef_pos[kid] >= 0
            self.ef_mask[kk], self.ef_offset[kk] = mask, offset
            g_, c_ = np.nonzero(mask)
            owners.append(self.ef_pos[self.stay_rule[idx[g_]]])
            kids.append(self.ef_pos[kid[g_, c_]])
            ess.append(offset + g_)
            es_owner.append(self.ef_pos[self.stay_rule[idx]])
            offset += len(idx)
        cat = lambda xs: np.concatenate(xs).astype(np.int64) if xs else np.zeros(0, dtype=np.int64)  # noqa: E731
        self.term_owner, self.term_kid, self.term_es = cat(owners), cat(kids), cat(ess)
        self.es_owner = cat(es_owner)  # per exit-free stay (group order): its rule's exit-free index
        self.n_es = offset
        self.plan = _Plan(self.m, self.term_owner, self.term_kid)
        # the continuation walk T (P(p)/k per reference); a vector v > 0 with T v ≤ v − 1/2 shows ρ(T) < 1
        P = np.exp(sk.logP[self.stays])
        T = np.zeros((self.m, self.m))
        for kk, (idx, kid) in self.ef_groups.items():
            mask = self.ef_mask[kk]
            g_, c_ = np.nonzero(mask)
            np.add.at(T, (self.ef_pos[self.stay_rule[idx[g_]]], self.ef_pos[kid[g_, c_]]), P[idx[g_]] / kk)
        eye = np.eye(self.m)
        try:
            v = np.linalg.solve(eye - T, np.ones(self.m))
        except np.linalg.LinAlgError:
            v = np.full(self.m, -1.0)
        pad = 1.0 + 8 * U * (self.m + 4)
        if not (np.all(np.isfinite(v)) and np.all(v >= 1.0 - 1e-9)
                and np.all((T @ v) * pad <= v - 0.5)):
            raise SolveFailed("the exit-free rules of a component carry the count round a cycle that never reaches an "
                              "exit rule (not productive)")
        self.T = T
        self.T_lu = sla.lu_factor(eye - T)


# -- rounding pads and the exit-free systems ----------------------------------------------------------------------


def _pad(v: np.ndarray, terms: float) -> np.ndarray:
    """An a-priori bound on the rounding of a log-sum of `terms` terms near `v`."""
    with np.errstate(invalid="ignore"):
        return np.where(np.isfinite(v), 16.0 * U * (terms + 8.0) * (1.0 + np.abs(v)), 0.0)


def _outward(v: np.ndarray, terms: float) -> np.ndarray:
    """`v` (leading axis lower / value / upper) moved outward by its rounding pad."""
    shape = (3,) + (1,) * (v.ndim - 1)
    return v + SIGN.reshape(shape) * _pad(v, terms)


def _solve_sum(part: _Part, coef: np.ndarray, b: np.ndarray, terms: float) -> np.ndarray:
    """The least solution of `y_R = Σ_t a_t y_{kid(t)} + b_R` on the exit-free rules (`ln`, leading axis lower /
    value / upper; `coef` per term, `b` per exit-free rule), part by part in the plan's order, moved outward."""
    plan = part.plan
    y = np.full((3, part.m), -np.inf)
    beff = b.copy()
    for members, singles, ext, selft, bigs in plan.levels:
        if len(ext):
            _lse_at(beff, plan.owner[ext], coef[:, ext] + y[:, plan.kid[ext]])
        if len(singles):
            a = np.full((3, part.m), -np.inf)
            if len(selft):
                _lse_at(a, plan.owner[selft], coef[:, selft])
            a = a[:, singles]
            if np.any(a >= 0):
                raise SolveFailed("an exit-free rule's own coefficient at a count is not below one")
            with np.errstate(divide="ignore"):
                y[:, singles] = beff[:, singles] - np.log1p(-np.exp(a))
        for mem, internal in bigs:
            y[:, mem] = _dense_sum(part, mem, internal, coef, beff[:, mem])
        y[:, members] = _outward(y[:, members], part.max_rule_prods * 4 + 8)
    return y


def _dense_sum(part: _Part, mem: np.ndarray, internal: np.ndarray, coef: np.ndarray, b: np.ndarray) -> np.ndarray:
    """One strongly connected exit-free part: `(I − A) y = b` per channel, the upper end a checked supersolution
    (the least solution lies below it), the lower end a checked subsolution (below the unique solution: the part's
    coefficients are at most the continuation walk's, of spectral radius below one)."""
    plan = part.plan
    ms = len(mem)
    where = np.full(part.m, -1, dtype=np.int64)
    where[mem] = np.arange(ms)
    rows, cols = where[plan.owner[internal]], where[plan.kid[internal]]
    out = np.full((3, ms), -np.inf)
    eye = np.eye(ms)
    slack = 4 * U * (ms + 4)
    for ch in range(3):
        top = float(np.max(b[ch]))
        if not np.isfinite(top):
            continue  # b = 0: the least solution is 0
        with np.errstate(under="ignore"):
            bt = np.exp(b[ch] - top)
            A = np.zeros((ms, ms))
            np.add.at(A, (rows, cols), np.exp(coef[ch, internal]))
        if ch == 2:
            bt = np.where(np.isfinite(b[ch]), np.maximum(bt, 1e-300), 0.0)
        try:
            lu = sla.lu_factor(eye - A)
        except (np.linalg.LinAlgError, ValueError) as err:
            raise SolveFailed(f"an exit-free part's system is singular: {err}") from err
        x = np.maximum(sla.lu_solve(lu, bt), 0.0)
        if ch == 1:
            sol = x
        else:  # x ∓ η (I − A)⁻¹ x: the residual is ±η x, room for the rounding of the check
            v = np.maximum(sla.lu_solve(lu, x), x)
            sol = None
            for eta in (1e-12, 1e-9, 1e-6, 1e-3):
                if ch == 2:
                    cand = x + eta * v
                    ok = np.all((A @ cand + bt) * (1.0 + slack) <= cand)
                else:
                    cand = np.maximum(x - eta * v, 0.0)
                    ok = np.all(cand <= (A @ cand + bt) * (1.0 - slack))
                if ok:
                    sol = cand
                    break
            if sol is None:
                raise SolveFailed("no super- or subsolution checks on an exit-free part's system")
        with np.errstate(divide="ignore"):
            out[ch] = np.log(sol) + top
    return out


def _out_sums(sk: Skeleton, part: _Part, value: Callable[[int], Any], zero: Any = 0.0) -> np.ndarray:
    """Per production of the component, the sum of `value(S)` over its out-of-component children `S` (`zero` where
    it has none): a pair reading's `(3,)` values, one law's floats."""
    vals = []
    for p in part.prods:
        s = None
        for pos, S in enumerate(sk.children[p]):
            if pos in sk.inside[p]:
                continue
            v = value(S)
            s = v if s is None else s + v
        vals.append(zero if s is None else s)
    return np.array(vals)


def _scatter_lse(acc: np.ndarray, val: np.ndarray, rule: np.ndarray) -> np.ndarray:
    """`acc[:, R] ⊕= val[:, g]` (log-sum-exp) for the productions `g` of each rule `R = rule[g]`."""
    for g, R in enumerate(rule):
        acc[:, R] = np.logaddexp(acc[:, R], val[:, g])
    return acc


# -- the closed forms of a no-choice cycle ------------------------------------------------------------------------
#
# Round the cycle the count falls only at the exit rules. Each exit rule's SEGMENT is the exit-free positions before
# it and the exit rule itself; a walk from position i with count r > 0 runs the rest of i's segment and r − 1 whole segments, then
# continues at the caller's law from the first position after the r-th exit rule. So every quantity is the per-position
# closed form on the cycle of g_C segments, moved by the part of the first segment before i ("shift"), the count-zero
# term read directly at i.


def _prefix(x: np.ndarray) -> np.ndarray:
    """`P[i, s] = Σ_{t<s} x[(i + t) mod n]` for `s = 0 … n` (`x` round the cycle)."""
    n = len(x)
    xx = np.concatenate([x, x])
    c = np.concatenate([[0.0], np.cumsum(xx)])
    i = np.arange(n)[:, None]
    s = np.arange(n + 1)[None, :]
    return c[i + s] - c[i]


def _segments(part: _Part, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`x` by cycle position → (per segment the sum of `x` over it, per position the sum over its segment's positions
    before it)."""
    P = _prefix(x)
    seg = P[part.seg_start, part.seg_len]
    i = np.arange(part.n)
    st = part.seg_start[part.seg_of]
    before = P[st, (i - st) % part.n]
    return seg, before


def _geom(x: float, a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """`ln Σ_{q=a}^{b} e^{q x}` (`-inf` where `b < a`); `x` near zero of either sign (a padded upper end may pass 0)."""
    cnt = (b - a + 1).astype(float)
    ok = cnt > 0
    c = np.where(ok, cnt, 1.0)
    with np.errstate(divide="ignore"):
        if x == 0.0:
            inner = np.log(c)
        elif x < 0:
            inner = np.log(-np.expm1(c * x)) - math.log(-math.expm1(x))
        else:  # Σ_{t<c} e^{t x} = e^{(c−1) x} (1 − e^{−c x}) / (1 − e^{−x})
            inner = (c - 1) * x + np.log(-np.expm1(-c * x)) - math.log(-math.expm1(-x))
    return np.where(ok, a.astype(float) * x + inner, -np.inf)


def _residue_bounds(lo, hi, s, n):
    """The `q` with `lo ≤ q n + s ≤ hi`: `[⌈(lo − s)/n⌉, ⌊(hi − s)/n⌋]`."""
    return -((s - lo) // n), (hi - s) // n
