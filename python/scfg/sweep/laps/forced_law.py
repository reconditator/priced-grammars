"""The forced law `ForcedLaw` (V.D20): the labelled generator, the mass of one derivation as the sum over its
decorations, and the readers of the pair, size, bound, powered and constant readings (`forced.py` is the facade; its
docstring holds the mathematics).
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np

from ...derivation import Derivation, assemble, of_another_grammar
from ...errors import InvalidArgument, WrongType
from ...moves.frame import read_pricing
from ...moves.inputs import kind_of, real_number, true_or_false
from ...priced import PricedGrammar
from ...sample import generator, whole_number
from .collision import Mass, cross_collision
from .forced_constants import DensityBound, _density_bound, _forced_stay_factors, largest_exit_stay
from .forced_one_law import _bound_values, _size_values
from .forced_pairs import _pair_values
from .forced_powered import _Diverges, _powered_values
from .forced_skeleton import Ranges, U, _pad, logsumexp, skeleton

ENTRY = -1  # the label of a node of a cyclic component whose count is drawn when it is expanded
LEAF_LABELS = 64  # the counts held explicitly in a pending leaf's bound vector (the rest by its supremum)


class ForcedLaw:
    """`ForcedLaw(base, ranges=None, switch=False)`: the forced law `P^{L,W,sw}` of V.D20 on `base`'s skeleton (the
    ranges' `w` are the widths `W_C`, `switch` is `sw`).

    `ranges` is a `Ranges` (default the base setting); `switch` the reach-a-component label (inert when the start is in a
    cyclic component or no cyclic component is reachable). `ForcedLaw.base_law(base)` is the caller's law."""

    def __init__(self, base: PricedGrammar, ranges: Ranges | None = None, switch: bool = False):
        self.base = base = read_pricing(base)
        self.sk = skeleton(base)
        n = len(self.sk.cyclic)
        self.ranges = Ranges.base(n) if ranges is None else ranges
        if not isinstance(self.ranges, Ranges) or len(self.ranges) != n:
            raise InvalidArgument(f"ranges: one (L, w) per cyclic component ({n}) expected")
        self.switch = true_or_false(switch, "switch")
        self.labelled_start = bool(self.switch and self.sk.cyclic_reached and not self.sk.start_cyclic)
        sk = self.sk
        sig = np.empty(len(sk.comps), dtype=np.int64)
        below = np.empty(len(sk.comps), dtype=np.int64)
        for k in range(len(sk.comps)):
            below[k] = sk.intern(("b",) + tuple(int(sig[c]) for c in sk.child_comps[k]))
            pos = sk.cyc_pos[k]
            sig[k] = sk.intern((below[k],) if pos < 0 else (below[k], self.ranges.L[pos], self.ranges.w[pos]))
        self.sig, self.sig_below = sig, below
        self._bounds: dict | None = None

    @classmethod
    def base_law(cls, base: PricedGrammar) -> "ForcedLaw":
        """`L ≡ 0`, `w ≡ 1`, switch off: draws and measures exactly as `base` (V.37(e))."""
        return cls(base)

    def with_setting(self, ranges: Ranges, switch: bool) -> "ForcedLaw":
        """The forced law of another setting on the same base."""
        return ForcedLaw(self.base, ranges, switch)

    @property
    def is_base(self) -> bool:
        """Whether this is the caller's law: base ranges and no label at the start."""
        return self.ranges.is_base and not self.labelled_start

    @property
    def setting(self) -> tuple:
        """`(L, w, switch)`: equal settings give equal laws."""
        return self.ranges.L, self.ranges.w, self.labelled_start

    def range_of(self, pos: int) -> tuple[int, int]:
        """The range `(L, w)` of the cyclic component at a position."""
        return self.ranges.L[pos], self.ranges.w[pos]

    def __repr__(self) -> str:
        sk = self.sk
        parts = [f"{'|'.join(sk.grammar.rules[R] for R in sk.comps[k].rules)}: {self.ranges.L[i]}+{self.ranges.w[i]}"
                 for i, k in enumerate(sk.cyclic) if (self.ranges.L[i], self.ranges.w[i]) != (0, 1)]
        return f"<ForcedLaw {', '.join(parts) or 'base ranges'}{', switch on' if self.labelled_start else ''}>"

    # -- the generator ----------------------------------------------------------------------------------------

    def draw(self, rng: np.random.Generator, labels: list | None = None) -> Derivation:
        """One derivation: the labelled stack draw of V.D20 (production choices in preorder, then `assemble`).
        With a list `labels`, each node's label is appended in preorder (a cyclic node's remaining count, the drawn
        count at an entry; an acyclic node's bit). The labels are read by no one but the caller."""
        sk = self.sk
        L, w = self.ranges.L, self.ranges.w
        cyc, children, inside, is_exit_rule = sk.cyc, sk.children, sk.inside, sk.is_exit_rule
        seq: list[int] = []
        s = sk.start
        stack = [(s, ENTRY if cyc[s] >= 0 else (1 if self.labelled_start else 0))]
        while stack:
            R, lab = stack.pop()
            k = cyc[R]
            if k >= 0:
                if lab == ENTRY:
                    lab = L[k] + (int(rng.integers(w[k])) if w[k] > 1 else 0)
                prods, cum = sk.forced_rows[R] if lab > 0 and is_exit_rule[R] else sk.rows[R]
            else:
                prods, cum = sk.lr_rows[R] if lab == 1 else sk.rows[R]
            i = int(np.searchsorted(cum, rng.random(), side="right"))
            p = int(prods[min(i, len(prods) - 1)])
            seq.append(p)
            if labels is not None:
                labels.append(lab)
            kids = children[p]
            if not kids:
                continue
            given = [ENTRY if cyc[S] >= 0 else 0 for S in kids]  # entries below, the caller's rows on acyclic rules
            if k >= 0:
                ins = inside[p]
                if lab > 0:  # a forced stay at an exit rule lowers the count; an exit-free rule passes it
                    carry = lab - 1 if is_exit_rule[R] else lab
                    cont = ins[int(rng.integers(len(ins)))] if len(ins) > 1 else ins[0]
                    for pos in ins:
                        given[pos] = carry if pos == cont else (int(rng.integers(lab)) if lab > 1 else 0)
                else:
                    for pos in ins:
                        given[pos] = 0
            elif lab == 1:
                J = sk.reaching_kids[p]
                j = J[int(rng.integers(len(J)))] if len(J) > 1 else J[0]
                if cyc[kids[j]] < 0:
                    given[j] = 1
            stack.extend(zip(reversed(kids), reversed(given)))
        return assemble(sk.grammar.productions, seq, sk.ref_count)

    def sample(self, n: int, seed: Any = None) -> tuple[Derivation, ...]:
        """`n` draws from one generator (`seed` a non-negative int, None or a Generator; `sample.generator`)."""
        rng = generator(seed)
        return tuple(self.draw(rng) for _ in range(whole_number(n, "n")))

    # -- the mass of one derivation (the sum over its decorations) ---------------------------------------------

    def entry_value(self, pos: int, vec: np.ndarray, tail: float = -np.inf) -> float:
        """`ln (1/w) Σ_{r ∈ [L, L+w)} e^{v(r)}` with `v` explicit below `len(vec)` and at most `tail` above."""
        L, w = self.ranges.L[pos], self.ranges.w[pos]
        n = len(vec)
        hi = min(L + w, n)
        part = logsumexp(vec[L:hi]) if hi > L else -np.inf
        extra = L + w - max(L, n)
        if extra > 0 and tail > -np.inf:
            part = np.logaddexp(part, math.log(extra) + tail)
        return float(part - math.log(w))

    def node_value(self, R: int, p: int, kids: list, cap: int | None = None):
        """The value of a node expanded by `p` from its children's values: a cyclic node's `(vector over counts,
        tail)` (`ln` of the subtree's mass at each count, explicit below the vector's length, at most `tail`
        above), an acyclic node's `(ln unlabelled, ln labelled)`. `cap` truncates a vector at that many counts."""
        sk = self.sk
        k = sk.cyc[R]
        ch = sk.children[p]
        if k >= 0:
            out = 0.0
            ins_v, ins_t = [], []
            for S, val in zip(ch, kids):
                if sk.cyc[S] == k and sk.comp_of[S] == sk.comp_of[R]:
                    ins_v.append(val[0])
                    ins_t.append(val[1])
                elif sk.cyc[S] >= 0:
                    out += self._entry(S, val)
                else:
                    out += val[0]
            v0 = sk.logP[p] + out + sum(v[0] for v in ins_v)
            if not sk.stay[p]:
                return np.array([v0]), -np.inf
            shift = 1 if sk.is_exit_rule[R] else 0  # a forced stay lowers the count; an exit-free rule passes it on
            coef = (sk.logPf[p] if shift else sk.logP[p]) + out
            natural = shift + max(len(v) for v in ins_v)
            h = natural if cap is None else min(natural, cap)
            vec = np.empty(h)
            vec[0] = v0
            if h > 1:
                vec[1:] = coef + _turn(ins_v, ins_t, h, shift)
            tail = -np.inf
            if (cap is None or h < cap) and (h < natural or any(t > -np.inf for t in ins_t)):
                sup = [max(float(np.max(v)), t) for v, t in zip(ins_v, ins_t)]
                tot = sum(sup)
                best = max((max(float(np.max(v[h - shift:])) if h - shift < len(v) else -np.inf, t) - s)
                           for v, t, s in zip(ins_v, ins_t, sup))
                tail = coef + tot + best
            return vec, tail
        scalars = [self._entry(S, val) if sk.cyc[S] >= 0 else val[0]
                   for S, val in zip(ch, kids)]
        u = sk.logP[p] + sum(scalars)
        if not sk.lr[p]:
            return u, -np.inf
        terms = []  # the bit handed to the component-reaching child j, every other child unlabelled
        for j in sk.reaching_kids[p]:
            S, val = ch[j], kids[j]
            lab_j = scalars[j] if sk.cyc[S] >= 0 else val[1]  # an entry consumes the bit
            terms.append(lab_j + sum(x for i, x in enumerate(scalars) if i != j))
        return u, sk.logPlr[p] + float(logsumexp(terms)) - math.log(len(terms))

    def _entry(self, S: int, val) -> float:
        """An entry into `S`'s component from its value; a pending entry into a no-choice component (a leaf carrying
        a third element) is at most that component's closed-form largest derivation mass (V.D22)."""
        v = self.entry_value(int(self.sk.cyc[S]), val[0], val[1])
        if len(val) > 2 and val[2] is not None:
            v = min(v, float(val[2]))
        return v

    def root_value(self, val) -> float:
        """`ln` of the mass at the start from the start node's value."""
        sk = self.sk
        if sk.start_cyclic:
            return self._entry(sk.start, val)
        return float(val[1] if self.labelled_start else val[0])

    def log_mass(self, derivation: Derivation) -> float:
        """`ln P^{L,W,sw}(τ)`: the sum over the decorations of `τ`, exact up to rounding (`-inf` off the support,
        finite on it: V.47, `PricedGrammars.Book.ChapterV.forcedLaw_pos_iff_mem_forcedSupport`), a float. A derivation of
        another grammar is refused."""
        return self._root(derivation)[0]

    def log_mass_bracket(self, derivation: Derivation) -> tuple[float, float, float]:
        """`(lower, value, upper)` of `ln P^{L,W,sw}(τ)`, outward: the float value moved by the a-priori rounding pad
        of every node's log-sums (the standard model, as the towers' pads), summed over the nodes — each node's value
        is 1-Lipschitz in its children's (sums of logs, log-sum-exp), so the errors add along the tree."""
        val, err = self._root(derivation)
        if not np.isfinite(val):
            return val, val, val
        return val - err, val, val + err

    def log_masses(self, derivations) -> np.ndarray:
        """`log_mass` of each derivation (node values shared through the skeleton's cache)."""
        out = np.array([self.log_mass(d) for d in derivations], dtype=float)
        self.sk.trim()
        return out

    def log_masses_bracket(self, derivations) -> tuple[np.ndarray, np.ndarray]:
        """`(lower, upper)` arrays of `log_mass_bracket` per derivation."""
        got = [self.log_mass_bracket(d) for d in derivations]
        self.sk.trim()
        lo = np.array([g[0] for g in got], dtype=float)
        hi = np.array([g[2] for g in got], dtype=float)
        return lo, hi

    def mass(self, derivation: Derivation) -> float:
        """The probability of a derivation, `e^{log_mass}`."""
        return float(math.exp(self.log_mass(derivation)))

    def _root(self, derivation: Derivation) -> tuple[float, float]:
        if not isinstance(derivation, Derivation):
            raise WrongType(f"the law's mass is read at a Derivation, got {kind_of(derivation)}")
        if derivation.rule != self.sk.grammar.start:
            raise InvalidArgument(f"a derivation from the start {self.sk.grammar.start!r} is read, "
                                  f"not one from {derivation.rule!r}")
        val, err = self._values(derivation)
        root = self.root_value(val)
        if self.sk.start_cyclic:
            err += float(_pad(np.array(root), len(val[0]) + 8))
        return root, err

    def _node_pad(self, R: int, p: int, kids: list, val) -> float:
        """The a-priori rounding pad of one node's value from its children's (`node_value`): `16·u·(terms + 8)·(1 +
        magnitude)`, the terms every log-sum at the node reads, the magnitude the largest finite log it adds."""
        sk = self.sk
        ch = sk.children[p]
        terms = 8 + len(ch)
        mag = 1.0 + sk.coef_mag[p]
        for S, v in zip(ch, kids):
            if sk.cyc[S] >= 0:
                vec = np.asarray(v[0], dtype=float)
                fin = vec[np.isfinite(vec)]
                terms += len(vec)
                pos = int(sk.cyc[S])
                mag += (float(np.max(np.abs(fin))) if len(fin) else 0.0) + math.log(1.0 + self.ranges.top(pos) + 1)
            else:
                for x in v[:2]:
                    if np.isfinite(x):
                        mag += abs(float(x))
        own = np.atleast_1d(np.asarray(val[0] if sk.cyc[R] >= 0 else val[:2], dtype=float))
        fin = own[np.isfinite(own)]
        terms += 2 * len(own)
        mag += (float(np.max(np.abs(fin))) if len(fin) else 0.0) + math.log(1.0 + len(own))
        return 16.0 * U * (terms + 8.0) * mag

    def _values(self, root: Derivation):
        """Every node's value bottom-up (iteratively), cached per (node, ranges below its component), with the
        summed rounding pads of its subtree."""
        sk = self.sk
        cache = sk.vector_cache
        pos_of, productions = sk.position, sk.grammar.productions
        done: dict[int, Any] = {}
        errs: dict[int, float] = {}
        stack: list[tuple[Derivation, bool]] = [(root, False)]
        while stack:
            node, ready = stack.pop()
            p = pos_of.get(node.production.key)
            if p is None or not (productions[p] is node.production or productions[p].body == node.production.body):
                raise InvalidArgument(of_another_grammar(sk.grammar, node.production))
            R = int(sk.prod_rule[p])
            key = (id(node), int(self.sig_below[sk.comp_of[R]]))
            hit = cache.get(key)
            if hit is not None and hit[0] is node:
                done[id(node)], errs[id(node)] = hit[1], hit[2]
                continue
            if not ready:
                stack.append((node, True))
                stack.extend((c, False) for c in node.children)
                continue
            kids = [done[id(c)] for c in node.children]
            val = self.node_value(R, p, kids)
            err = sum(errs[id(c)] for c in node.children) + self._node_pad(R, p, kids, val)
            cache[key] = (node, val, err)
            done[id(node)], errs[id(node)] = val, err
        return done[id(root)], errs[id(root)]

    # -- the systems: pair skeleton, sizes, bound ----------------------------------------------------------------

    def collision(self, other: "ForcedLaw") -> Mass:
        """`⟨self, other⟩ = Σ_τ self(τ) other(τ)` (II.D22/V.D22) with its bracket; `collision(self)` is the collision probability."""
        if not isinstance(other, ForcedLaw) or other.sk is not self.sk:
            raise InvalidArgument("the cross collision mass reads two forced laws of one base")
        if self.is_base and other.is_base:
            return cross_collision(self.base, self.base)
        sk = self.sk
        values = _pair_values(sk, self, other)
        s = sk.start
        if sk.start_cyclic:
            y = values[sk.comp_of[s]][:, sk.local[s]]
        else:
            y = values[sk.comp_of[s]][:, int(self.labelled_start), int(other.labelled_start)]
        with np.errstate(over="ignore", under="ignore"):
            lo, val, hi = np.exp(y)
        return Mass(float(val), float(min(lo, val)), float(max(hi, val)))

    def expected_size(self) -> float:
        """The expected nodes per draw (V.D23): the size system on the count tower."""
        sk = self.sk
        values = _size_values(sk, self)
        s = sk.start
        if sk.start_cyclic:
            return float(values[sk.comp_of[s]][sk.local[s]])
        return float(values[sk.comp_of[s]][int(self.labelled_start)])

    def heaviest_log_mass(self, labels: int | None = None) -> np.ndarray:
        """`ln W(R, ℓ)` per rule (rows) and label (columns): a count `r` on a cyclic rule (`-inf` past its range),
        unlabelled / labelled (columns 0, 1) on an acyclic rule. `labels` columns (default: the largest count + 1,
        at most `LEAF_LABELS`, at least 2)."""
        sk = self.sk
        tops = [self.ranges.top(i) for i in range(len(sk.cyclic))]
        width = labels if labels is not None else max(2, min(LEAF_LABELS, 1 + max(tops, default=0)))
        out = np.full((sk.n_rules, width), -np.inf)
        for R in range(sk.n_rules):
            got = self.leaf(R, width)
            vec = np.asarray(got[0], dtype=float) if sk.cyc[R] >= 0 else np.asarray(got, dtype=float)
            out[R, :min(width, len(vec))] = vec[:width]
        return out

    def start_bound(self) -> float:
        """`ln W` at the start (the heaviest mass any derivation can have, an upper bound)."""
        return self.root_value(self.leaf(self.sk.start))

    def leaf(self, R: int, labels: int = LEAF_LABELS):
        """A pending rule's bound: `(vector, tail)` on a cyclic rule (explicit below `labels` counts or the range,
        the supremum above), `(ln W unlabelled, ln W labelled)` on an acyclic rule."""
        sk = self.sk
        if self._bounds is None:
            self._bounds = _bound_values(sk, self)
        b = self._bounds[sk.comp_of[R]]
        pos = sk.cyc[R]
        if pos < 0:
            return float(b[0]), float(b[1])
        local = int(sk.local[R])
        vec, tail = b.vector(local, min(labels, self.ranges.top(pos) + 1))
        pending = getattr(b, "pending", None)
        return vec, tail, (None if pending is None else float(pending[local]))

    # -- V.39(a), V.39(a)′, V.40′, V.43(d), V.43(e)′: the constants and readers of the claims ----------------------------------

    def forced_stay_factors(self) -> dict:
        """V.39(a)'s and V.39(a)′'s constants per cyclic component (keyed by its rules' names), at the caller's law: `c_C`, `f_C`,
        `g_C`, `f_round` (`ForcedStayFactors`). They read the caller's rows alone, not the setting."""
        sk = self.sk
        names = sk.grammar.rules
        return {tuple(names[R] for R in sk.comps[k].rules): _forced_stay_factors(sk, i) for i, k in enumerate(sk.cyclic)}

    def atom_bound(self) -> float | None:
        """V.40′'s atom bound `B / W`, `B = 1 / (1 − ρ)` (Lean
        `PricedGrammars.Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le_width`: a proper subcritical base, `ρ < 1`
        bounding every single stay at every exit rule, `W` at most every cyclic component's width, the switch on, a
        cyclic component reachable from the start): every derivation's forced mass is at most `1 / ((1 − ρ) W)`,
        `ρ = largest_exit_stay(base)` the largest caller's probability of a single stay at an exit rule, `W` the least
        width of every cyclic component. Returned with the switch on at an acyclic start, and at a cyclic start
        whatever the switch: there the Lean's forced law does not read the switch (its start law,
        `PricedGrammars.Laps.DecoratedSkeleton.startLaw`, reads it only at an acyclic start), so this law is the
        switch-on law the theorem bounds — a step by that definition, not a shipped lemma. `None` where the
        hypotheses fail (switch off at an acyclic start, or no reachable cyclic component). A float reading of the
        bound (`ρ` from the caller's float rows)."""
        sk = self.sk
        if not sk.cyclic_reached or not (self.labelled_start or sk.start_cyclic):
            return None
        rho = largest_exit_stay(self.base)
        W = min(self.ranges.w)
        return 1.0 / ((1.0 - rho) * W)

    def powered_sum(self, beta: float) -> Mass:
        """`Ỹ_β` (V.43(d)): the powered sum of order `β` of the DECORATED law from the decorated start, mixed over the
        start labels with their entry weights, `Σ_v w_v^β Y_β(⟨s, v⟩)` — every decorated production and label
        transition at its probability raised to `β` — solved on the count tower as the collision is: per component
        bottom-up, the level `ℓ = 0` the caller's powered system with each lower entry replaced by its value (a
        cyclic least solution, certified by `systems`), an exit rule at `ℓ > 0` reading lower counts, the exit-free rules
        a linear system at each count; brackets by outward rounding. `+inf` (value and upper end; lower end 1)
        where a level's system is not subcritical at `β` (the decorated powered sum diverges; the ceiling is then
        vacuous). `β ∈ (0, 1]`; at `β = 1` it is one (a proper law)."""
        beta = real_number(beta, "beta")
        if not 0 < beta <= 1:
            raise InvalidArgument("the powered sum of V.43(d) is read at an order β in (0, 1]")
        sk = self.sk
        try:
            values = _powered_values(sk, self, beta)
        except _Diverges:
            return Mass(math.inf, 1.0, math.inf)
        s = sk.start
        if sk.start_cyclic:
            y = values[sk.comp_of[s]][:, sk.local[s]]
        else:
            y = values[sk.comp_of[s]][:, int(self.labelled_start)]
        with np.errstate(over="ignore"):
            lo, val, hi = (float(x) for x in np.exp(y))
        lo = max(lo, 1.0)  # Ỹ_β ≥ 1 at β ≤ 1: one decorated derivation's term at least its mass, the masses sum to one
        val = max(val, lo)
        return Mass(val, lo, max(hi, val))

    def horizon_ceiling(self, beta: float, x: float) -> float:
        """V.43(d)'s finite-horizon ceiling at the horizon `x > 1`: `ζ ≤ β + ln Ỹ_β / ln x`, read at the upper end
        of `powered_sum(beta)` (`+inf` where it diverges)."""
        beta, x = real_number(beta, "beta"), real_number(x, "the horizon x", finite=False)
        if not x > 1:
            raise InvalidArgument("the finite-horizon ceiling is read at a horizon x > 1")
        up = self.powered_sum(beta).upper
        return math.inf if not math.isfinite(up) else beta + math.log(up) / math.log(x)

    def density_bound(self) -> DensityBound:
        """V.43(e)′'s constant `D̄ = Σ_C K · R_C · ln(1/π_C) + S_sw` at this setting, with its pieces
        (`DensityBound`): `K` the most entries any derivation from the start makes into a forced component (a
        component whose range is not `(0, 1)`), `R_C` the most forced stays a forced prefix in `C` carries (a max-plus
        reading on the count tower), `π_C` the least mass an exit rule's caller's row puts on its stays, `S_sw` the switch
        term. `K` or an `R_C` is `inf` where no bound exists (the hypotheses of V.43(e)′ fail: unbounded entries, or
        a fresh reference on a pass loop at a largest count of at least 2); then `D̄` is `inf`. Float readings."""
        return _density_bound(self)


# -- one forced node's children combined -----------------------------------------------------------------------


def _turn(vs: list[np.ndarray], tails: list[float], h: int, shift: int = 1) -> np.ndarray:
    """`ln (1/k) Σ_{c*} v_{c*}(r − shift) Π_{c≠c*} F_c(r)` for `r = 1 … h−1`, `F_c(r) = (1/r) Σ_{u<r} v_c(u)` (each
    child explicit below its size, at most its tail above): `shift = 1` at a forced stay, `0` where the count passes."""
    r = np.arange(1, h)
    at = r - shift
    k = len(vs)
    if k == 1:
        v, t = vs[0], tails[0]
        return np.where(at < len(v), v[np.minimum(at, len(v) - 1)], t)
    F = np.empty((k, h - 1))
    G = np.empty((k, h - 1))
    logr = np.log(r)
    for i, (v, t) in enumerate(zip(vs, tails)):
        cs = np.logaddexp.accumulate(v)
        s = cs[np.minimum(r, len(v)) - 1]
        extra = r - len(v)
        if t > -np.inf and np.any(extra > 0):
            with np.errstate(divide="ignore"):
                s = np.where(extra > 0, np.logaddexp(s, np.log(np.maximum(extra, 1)) + t), s)
        F[i] = s - logr
        G[i] = np.where(at < len(v), v[np.minimum(at, len(v) - 1)], t)
    terms = np.empty((k, h - 1))
    for c in range(k):  # the continuation c, every other child fresh (no division: a zero child stays zero)
        terms[c] = G[c] + F[np.arange(k) != c].sum(axis=0)
    return logsumexp(terms, axis=0) - math.log(k)
