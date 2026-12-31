"""One forced law's towers: the expected nodes per draw (V.D23) and the bound `W` of the head walk (V.D22), with the
closed-form pending-entry bound of a no-choice component (`forced.py` is the facade; its docstring holds the
mathematics, "**The law on derivations**", `expected_size`, `heaviest_log_mass`).
"""

from __future__ import annotations

import math
from typing import TYPE_CHECKING, Any

import numpy as np
import scipy.linalg as sla

from ...errors import SolveFailed
from . import forced_skeleton
from .forced_skeleton import GRID_STATES, Skeleton, _geom, _out_sums, _pad, _Part, _prefix, _residue_bounds, _segments, logsumexp

if TYPE_CHECKING:  # annotations only: the law reads this module
    from .forced_law import ForcedLaw

FIXED_SWEEPS = 5000  # the most sweeps of a max-sum fixed point on one exit-free part at one count


def _size_values(sk: Skeleton, A: ForcedLaw) -> dict:
    """Per component, the expected sizes its parents read: an acyclic rule's `(unlabelled, labelled)`, a cyclic
    component's entry sizes per rule."""
    out: dict[int, np.ndarray] = {}
    for k in range(len(sk.comps)):
        key = ("size", k, int(A.sig[k]))
        got = sk.size_cache.get(key)
        if got is None:
            pos = sk.cyc_pos[k]
            got = _size_acyclic(sk, k, out) if pos < 0 else _size_cyclic(sk, k, int(pos), A, out)
            sk.size_cache[key] = got
        out[k] = got
    return out


def _size_child(sk: Skeleton, S: int, out: dict, labelled: bool = False) -> float:
    v = out[sk.comp_of[S]]
    if sk.cyc[S] >= 0:
        return float(v[sk.local[S]])
    return float(v[1] if labelled else v[0])


def _size_acyclic(sk: Skeleton, k: int, out: dict) -> np.ndarray:
    R = sk.comps[k].rules[0]
    z0 = z1 = 0.0
    P = np.exp(sk.logP)
    Plr = np.exp(sk.logPlr)
    for p in sk.rule_prods[R]:
        zs = [_size_child(sk, S, out) for S in sk.children[p]]
        z0 += P[p] * sum(zs)
        if sk.lr[p]:
            J = sk.reaching_kids[p]
            lab = sum(_size_child(sk, sk.children[p][c], out, True) - zs[c] for c in J) / len(J)
            z1 += Plr[p] * (sum(zs) + lab)
    res = np.array([1.0 + z0, 1.0 + z1])
    if not sk.lr[sk.rule_prods[R]].any():
        res[1] = res[0]
    return res


def _size_cyclic(sk: Skeleton, k: int, pos: int, A: ForcedLaw, out: dict) -> np.ndarray:
    part = sk.parts[pos]
    oz = _out_sums(sk, part, lambda S: _size_child(sk, S, out))
    P = np.exp(sk.logP[part.prods])
    n = part.n
    M = np.zeros((n, n))
    rows = part.inside_csr.tocoo()
    np.add.at(M, (part.rule_of[rows.row], rows.col), P[rows.row] * rows.data)
    b = 1.0 + np.bincount(part.rule_of, P * oz, minlength=n)
    z0 = np.linalg.solve(np.eye(n) - M, b)
    if np.any(~np.isfinite(z0)) or np.any(z0 < 1 - 1e-9):
        raise SolveFailed("the caller's law on a component has no finite expected size")
    L, w = A.range_of(pos)
    if (L, w) == (0, 1):
        return z0
    oz_of = dict(zip(part.prods.tolist(), oz))
    if part.no_choice and forced_skeleton.CLOSED_FORMS:
        stays = part.stays[part.cycle_stay]
        d = 1.0 + np.array([oz_of[int(p)] for p in stays])
        dseg, before = _segments(part, d)
        D = _prefix(dseg)
        G = part.g
        zc = z0[part.cycle][part.seg_start]  # the caller's size at the start of each segment
        res = np.empty(n)
        s = np.arange(G)
        for i in range(n):
            g0 = int(part.seg_of[i])
            lo = max(L, 1)
            qa, qb = _residue_bounds(lo, L + w - 1, s, G)
            cnt = np.maximum(qb - qa + 1, 0).astype(float)
            sum_q = np.where(cnt > 0, (qa + qb).astype(float) * cnt / 2.0, 0.0)
            tot = D[0, G] * sum_q + cnt * (D[g0, s] + zc[(g0 + s) % G] - before[i])
            res[part.cycle[i]] = (tot.sum() + (z0[part.cycle[i]] if L == 0 else 0.0)) / w
        return res
    top = L + w - 1
    if n * (top + 1) > GRID_STATES:
        raise SolveFailed(f"the size tower of a component of {n} rules at count {top} passes {GRID_STATES} states")
    Z = np.empty((n, top + 1))
    Z[:, 0] = z0
    Pf = np.exp(sk.logPf[part.stays])
    Pc = np.exp(sk.logP[part.stays])
    ozs = np.array([oz_of[int(p)] for p in part.stays])
    kk = part.stay_k.astype(float)
    k_f = kk[part.flat_owner]
    exit_rows = part.stay_at_exit_rule
    run = z0.copy()  # Σ_{u<r} Z[:, u]
    exit_rules = np.flatnonzero(part.is_exit_rule)
    for r in range(1, top + 1):
        fresh = run[part.flat_kids] / r
        cont = Z[part.flat_kids, r - 1]
        per_child = cont / k_f + (k_f - 1) / k_f * fresh
        per_prod = np.bincount(part.flat_owner, per_child, minlength=len(part.stays)) + ozs
        col = 1.0 + np.bincount(part.stay_rule[exit_rows], (Pf * per_prod)[exit_rows], minlength=n)
        Z[exit_rules, r] = col[exit_rules]
        if part.m:  # the exit-free rules pass the count: Z = T Z + b at this count
            known = np.where(part.is_exit_rule[part.flat_kids], Z[part.flat_kids, r], 0.0)
            per_child = known / k_f + (k_f - 1) / k_f * fresh
            per_prod = np.bincount(part.flat_owner, per_child, minlength=len(part.stays)) + ozs
            ef_rows = ~exit_rows
            bvec = 1.0 + np.bincount(part.stay_rule[ef_rows], (Pc * per_prod)[ef_rows], minlength=n)
            Z[part.ef, r] = sla.lu_solve(part.T_lu, bvec[part.ef])
        run += Z[:, r]
    return Z[:, L:L + w].mean(axis=1)


def _no_choice_entry(sk: Skeleton, part: _Part, ow_of: dict, w: int) -> np.ndarray:
    """`ln` of an upper bound on the mass of ANY derivation through a no-choice component entered at each of its rules
    (V.D22's pending-entry bound), per local rule. A derivation through the cycle is its path from the entry `i` to the
    exit rule `j` where it exits, `g` exit rules passed before; its mass is `(1/w) Σ_r P(path | r)` times its outside
    subtrees, where `r` forced stays take the first `r` passed exit rules at probability one and the caller's stays
    the rest. So `Σ_r P(path | r) ≤ H_j = Σ_{d ≥ 0} Π(the stays of the d exit rules before j)` (geometric round the
    cycle, the exit rules' stays multiplying to `ρ < 1`), at most `w` terms of at most one, and the outside factors
    along the path are largest at the first arrival at `j` (a further round multiplies by factors at most one). Hence
    `max_j A(i, j) · min(1, H_j / w)`, `A` the best outside masses along the first path from `i` to `j` and the best
    exit at `j`: about `g_C / W_C` times the caller's masses outside the component (V.39(c)). Rounded up."""
    n = part.n
    stays = part.stays[part.cycle_stay]
    is_exit_rule = part.is_exit_rule[part.cycle]
    rule = part.rules[part.cycle]
    step = np.array([ow_of[int(p)] for p in stays]) + np.where(is_exit_rule, 0.0, sk.logP[stays])  # moving past a position
    best_exit = np.full(n, -np.inf)
    for k in np.flatnonzero(is_exit_rule):
        best_exit[k] = max(sk.logP[e] + ow_of[int(e)] for e in sk.rule_prods[int(rule[k])] if not sk.stay[e])
    gpos = part.exit_at
    G = len(gpos)
    lstay = sk.logP[stays][gpos]  # the caller's stay at each exit rule, in cycle order
    rho = float(np.sum(lstay))
    if not rho < 0:
        raise SolveFailed("a no-choice cycle whose exit rules never exit is not productive")
    logH = np.empty(G)
    for a in range(G):  # backward partial products of the stays of the exit rules before exit rule a
        back = np.concatenate([[0.0], np.cumsum(lstay[(a - 1 - np.arange(G - 1)) % G])])
        logH[a] = float(logsumexp(back)) - math.log(-math.expm1(rho))
    frac = np.minimum(0.0, logH - math.log(w))
    P = _prefix(step)
    out = np.empty(n)
    for i in range(n):
        dist = (gpos - i) % n  # positions from i to each exit rule's first arrival
        v = P[i, dist] + best_exit[gpos] + frac
        out[part.cycle[i]] = float(np.max(v))
    up = max(0.0, float(np.max(step))) * n  # a further round can only raise by rounding
    return out + up + _pad(out, 4 * n + 16)


class _CycleBound:
    """`ln W` on a no-choice cycle in closed form: from position `i` at count `r > 0`, the rest of `i`'s segment,
    `r − 1` whole segments, then the caller's best from the first position after the `r`-th exit rule (rounded up)."""

    def __init__(self, part: _Part, om: np.ndarray, w0: np.ndarray, L: int, w: int, pending: np.ndarray | None = None):
        self.part, self.n, self.G = part, part.n, part.g
        self.pending = pending
        seg, self.before = _segments(part, om)
        self.OM = _prefix(seg)
        self.c = float(self.OM[0, self.G])
        self.up = max(0.0, float(np.max(om)))  # a segment value may round above zero
        self.w0 = w0[part.cycle]  # by cycle position
        self.w0s = self.w0[part.seg_start]  # at the start of each segment
        self.L, self.w = L, w
        G = self.G
        s = np.arange(G)
        self.entry = np.empty(self.n)
        qa, qb = _residue_bounds(max(L, 1), L + w - 1, s, G)
        for i in range(self.n):
            g0 = int(part.seg_of[i])
            v = float(logsumexp(_geom(self.c, qa, qb) + self.OM[g0, s] + self.w0s[(g0 + s) % G])) - self.before[i]
            if L == 0:
                v = float(np.logaddexp(v, self.w0[i]))
            v -= math.log(w)
            self.entry[part.cycle[i]] = v + float(_pad(np.array(v), 8 * self.n + 64))
        if pending is not None:
            self.entry = np.minimum(self.entry, pending)

    def _run(self, g0: int, r: np.ndarray) -> np.ndarray:
        """The sum of the segment values over `r` segments from `g0` (`r` may pass `G`)."""
        q, rr = np.divmod(r, self.G)
        return q * self.c + self.OM[g0, rr]

    def vector(self, local: int, length: int) -> tuple[np.ndarray, float]:
        i = int(self.part.cycle_pos[local])
        g0 = int(self.part.seg_of[i])
        r = np.arange(length)
        vec = self._run(g0, r) - self.before[i] + self.w0s[(g0 + r) % self.G]
        vec[0] = self.w0[i]
        vec = vec + _pad(vec, 8 * self.n + 64)
        top = self.L + self.w - 1
        if length > top:
            return vec, -np.inf
        # past the explicit counts: the segment values are at most `up` (zero but for rounding), so the run is at most
        # its value at `length` plus `up` per further segment
        tail = float(self._run(g0, np.array([max(length, 1)]))[0]) - self.before[i] + float(np.max(self.w0s)) \
            + self.up * self.n * (top - length + 1)
        return vec, tail + float(_pad(np.array(tail), 64))


class _GridBound:
    """`ln W` on a component's count tower (explicit at every count of its range)."""

    def __init__(self, W: np.ndarray, L: int, w: int, pending: np.ndarray | None = None):
        self.W = W
        self.entry = logsumexp(W[:, L:L + w], axis=1) - math.log(w)
        self.pending = pending
        if pending is not None:
            self.entry = np.minimum(self.entry, pending)

    def vector(self, local: int, length: int) -> tuple[np.ndarray, float]:
        row = self.W[local]
        tail = float(np.max(row[length:])) if length < len(row) else -np.inf
        return row[:length], tail


def _bound_values(sk: Skeleton, A: ForcedLaw) -> dict:
    """The bound `W` per component (bottom-up, cached): an acyclic rule's `(ln W unlabelled, ln W labelled)`, a cyclic
    component's `_GridBound` / `_CycleBound`."""
    out: dict[int, Any] = {}
    for k in range(len(sk.comps)):
        key = ("bound", k, int(A.sig[k]))
        val = sk.bound_cache.get(key)
        if val is None:
            pos = sk.cyc_pos[k]
            val = _bound_acyclic(sk, k, out) if pos < 0 else _bound_cyclic(sk, k, int(pos), A, out)
            sk.bound_cache[key] = val
        out[k] = val
    return out


def _bound_child(sk: Skeleton, S: int, out: dict, labelled: bool = False) -> float:
    v = out[sk.comp_of[S]]
    if sk.cyc[S] >= 0:
        return float(v.entry[sk.local[S]])
    return float(v[1] if labelled else v[0])


def _bound_acyclic(sk: Skeleton, k: int, out: dict):
    R = sk.comps[k].rules[0]
    u = lab = -np.inf
    for p in sk.rule_prods[R]:
        ws = [_bound_child(sk, S, out) for S in sk.children[p]]
        u = max(u, sk.logP[p] + sum(ws))
        if sk.lr[p]:
            J = sk.reaching_kids[p]
            rat = [_bound_child(sk, sk.children[p][c], out, True) - ws[c] for c in J]
            lab = max(lab, sk.logPlr[p] + sum(ws) + float(logsumexp(rat)) - math.log(len(J)))
    return (u, lab if np.isfinite(lab) else u)


def _bound_cyclic(sk: Skeleton, k: int, pos: int, A: ForcedLaw, out: dict):
    part = sk.parts[pos]
    ow = _out_sums(sk, part, lambda S: _bound_child(sk, S, out))
    lp = sk.logP[part.prods]
    n = part.n
    rows = part.inside_csr.tocsr()
    W0 = np.full(n, -np.inf)
    for _ in range(n + 2):  # max-plus sweeps to the fixed point (each cycle costs mass: no positive cycle)
        with np.errstate(invalid="ignore"):
            inner = rows @ np.where(np.isfinite(W0), W0, 0.0)
            reach = rows @ (~np.isfinite(W0)).astype(float) == 0
        cand = np.where(reach, lp + ow + inner, -np.inf)
        new = np.full(n, -np.inf)
        np.maximum.at(new, part.rule_of, cand)
        if np.array_equal(new, W0):
            break
        W0 = new
    L, w = A.range_of(pos)
    ow_of = dict(zip(part.prods.tolist(), ow))
    pending = _no_choice_entry(sk, part, ow_of, w) if part.no_choice else None
    if part.no_choice and forced_skeleton.CLOSED_FORMS:
        stays = part.stays[part.cycle_stay]
        is_exit_rule = part.is_exit_rule[part.cycle]
        om = np.array([ow_of[int(p)] for p in stays]) + np.where(is_exit_rule, sk.logPf[stays], sk.logP[stays])
        return _CycleBound(part, om, W0, L, w, pending)
    top = L + w - 1
    if n * (top + 1) > GRID_STATES:
        raise SolveFailed(f"the bound tower of a component of {n} rules at count {top} passes {GRID_STATES} states")
    W = np.full((n, top + 1), -np.inf)
    W[:, 0] = W0
    lpf = sk.logPf[part.stays]
    lpc = sk.logP[part.stays]
    ows = np.array([ow_of[int(p)] for p in part.stays])
    run = W0.copy()  # ln Σ_{u<r} W[:, u]
    kk = part.stay_k
    exit_rules = np.flatnonzero(part.is_exit_rule)
    exit_rows = part.stay_at_exit_rule
    for r in range(1, top + 1):
        F = run[part.flat_kids] - math.log(r)
        G = W[part.flat_kids, r - 1]
        with np.errstate(invalid="ignore"):
            d = G - F
        sF = np.add.reduceat(F, part.seg)
        lse = np.logaddexp.reduceat(d, part.seg)
        val = lpf + ows + sF + lse - np.log(kk)
        col = np.full(n, -np.inf)
        np.maximum.at(col, part.stay_rule[exit_rows], val[exit_rows])
        W[exit_rules, r] = col[exit_rules]
        if part.m:  # the exit-free rules pass the count: a max-sum fixed point at this count
            coefs, beta = [], np.full(part.n_es, -np.inf)
            for kq, (idx, kids) in part.ef_groups.items():
                mask = part.ef_mask[kq]
                Fk = run[kids] - math.log(r)  # (G, kq)
                base = lpc[idx] + ows[idx] + Fk.sum(axis=1) - math.log(kq)
                with np.errstate(invalid="ignore"):
                    unk = base[:, None] - Fk
                known = np.where(mask, -np.inf, unk + W[kids, r])
                off = part.ef_offset[kq]
                beta[off:off + len(idx)] = logsumexp(known, axis=1) if kq > 1 else known[:, 0]
                coefs.append(unk[mask])
            coef = np.concatenate(coefs) if coefs else np.zeros(0)
            W[part.ef, r] = _solve_max(part, coef, beta)
        run = np.logaddexp(run, W[:, r])
    return _GridBound(W, L, w, pending)


def _solve_max(part: _Part, coef: np.ndarray, beta: np.ndarray) -> np.ndarray:
    """A SUPERSOLUTION of `W_R = max_{p ∈ R} ln(Σ_{t ∈ p} e^{a_t + W_{kid(t)}} + e^{β_p})` on the exit-free rules
    (`coef` per term, `beta` per exit-free stay): closed form on a single rule, on a larger part the fixed point from
    below, raised and checked (`f(W̄) ≤ W̄` after rounding up), else the descent from `W ≡ 0` (every iterate a
    supersolution). Every supersolution bounds every derivation's mass, by induction on the derivation."""
    plan = part.plan
    W = np.full(part.m, -np.inf)
    acc = beta.copy()
    owner_es = part.es_owner
    for members, singles, ext, selft, bigs in plan.levels:
        if len(ext):
            np.logaddexp.at(acc, part.term_es[ext], coef[ext] + W[plan.kid[ext]])
        if len(singles):
            a = np.full(part.n_es, -np.inf)
            if len(selft):
                np.logaddexp.at(a, part.term_es[selft], coef[selft])
            on = np.isin(owner_es, singles)
            if np.any(a[on] >= 0):
                raise SolveFailed("an exit-free rule's own coefficient at a count is not below one")
            with np.errstate(divide="ignore"):
                val = acc[on] - np.log1p(-np.exp(a[on]))
            np.maximum.at(W, owner_es[on], val + _pad(val, 8))
        for mem, internal in bigs:
            W[mem] = _fixed_max(part, mem, internal, coef, acc)
    return W


def _fixed_max(part: _Part, mem: np.ndarray, internal: np.ndarray, coef: np.ndarray, acc: np.ndarray) -> np.ndarray:
    plan = part.plan
    on = np.flatnonzero(np.isin(part.es_owner, mem))
    owners = part.es_owner[on]
    where = np.full(part.n_es, -1, dtype=np.int64)
    where[on] = np.arange(len(on))
    t_es, t_kid = where[part.term_es[internal]], plan.kid[internal]
    base = acc[on]
    terms = 4 * part.max_rule_prods + 8

    def f(W: np.ndarray) -> np.ndarray:
        v = base.copy()
        np.logaddexp.at(v, t_es, coef[internal] + W[t_kid])
        out = np.full(part.m, -np.inf)
        np.maximum.at(out, owners, v)
        return out[mem]

    W = np.full(part.m, -np.inf)
    for _ in range(FIXED_SWEEPS):
        new = f(W)
        with np.errstate(invalid="ignore"):
            done = np.all((new == W[mem]) | (np.abs(new - W[mem]) <= 1e-15 * (1 + np.abs(new))))
        W[mem] = new
        if done:
            break
    for grow in (1e-12, 1e-9, 1e-6, 1e-3):
        cand = W.copy()
        cand[mem] = W[mem] + grow * (1 + np.abs(W[mem]))
        fv = f(cand)
        if np.all(fv + _pad(fv, terms) <= cand[mem]):
            return cand[mem]
    W = np.full(part.m, -np.inf)
    W[mem] = 0.0  # masses are at most one: W ≡ 1 is a supersolution; descend, each iterate rounded up
    for _ in range(FIXED_SWEEPS):
        fv = f(W)
        W[mem] = np.minimum(W[mem], fv + _pad(fv, terms))
    return W[mem]
