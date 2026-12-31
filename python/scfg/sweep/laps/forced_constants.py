"""The constants of the forced law's claims, float readings of the caller's rows: V.39(a)'s and V.39(a)′'s forced-stay
and round factors (`ForcedStayFactors`), V.40′'s `ρ` (`largest_exit_stay`) and V.43(e)′'s density constant
(`DensityBound`) (`forced.py` is the facade; its docstring holds the mathematics and the Lean names).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import TYPE_CHECKING

import numpy as np

from ...errors import InvalidArgument, SolveFailed
from ...priced import PricedGrammar
from .forced_skeleton import Skeleton, skeleton

if TYPE_CHECKING:  # annotations only: the law reads this module
    from .forced_law import ForcedLaw


# -- V.39(a), V.39(a)′: the forced-stay factor, the round factor -------------------------------------------------------------


@dataclass(frozen=True)
class ForcedStayFactors:
    """V.39(a)'s and V.39(a)′'s constants of one cyclic component at the caller's law (float readings): `c` the largest mass `c_C`
    of a caller's subtree rooted at a rule of the component; `f` the forced-stay factor `f_C` (the largest segment
    mass: a forced stay at an exit rule — the stay row, the caller's row restricted to the stays —, the caller's walk from its continuation
    through exit-free rules down to the next exit rule, `c_C` per side reference); `g` the exit rules `g_C`; `f_round` the
    round factor (the largest product of `g_C` chained segment masses, each segment at the exit rule the previous one
    arrives at; `≤ min(1, f_C^{g_C})`). The Lean objects: `PricedGrammars.Laps.largestSubtreeMass`,
    `PricedGrammars.Laps.forcedStayFactor`, `PricedGrammars.Laps.exitRuleCount`,
    `PricedGrammars.Laps.roundFactor`."""

    rules: tuple[str, ...]
    c: float
    f: float
    g: int
    f_round: float

    def round_bound(self, m: int) -> float:
        """`c_C · f_round^{⌊m/g_C⌋}`: every derivation entering the component, at minimum `m`, any width and
        either position of the switch, has at most this forced mass where no other cyclic component reachable from it is forced (V.39(a)′, the book's theorem `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_rounds`)."""
        return self.c * self.f_round ** (int(m) // self.g) if self.g else self.c

    def forced_stay_bound(self, m: int) -> float:
        """`(c_C / f_round) · (f_round^{1/g_C})^m` (V.39(a)′, the per-forced-stay rate, the book's theorem `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_perForcedStay`); needs
        `f_round > 0`."""
        if not self.f_round > 0:
            raise InvalidArgument("the per-forced-stay rate reads a positive round factor")
        return self.c / self.f_round * (self.f_round ** (1.0 / self.g if self.g else 0.0)) ** int(m)

    def geometric_bound(self, m: int) -> float:
        """`c_C · f_C^m` (V.39(a), the book's theorem `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_spine`)."""
        return self.c * self.f ** int(m)


def largest_exit_stay(base: PricedGrammar) -> float:
    """`ρ`: the largest caller's probability `P(p | R)` of a single stay `p` at an exit rule `R` (V.40′), below one on
    a strictly positive law (an exit rule has an exit of positive probability); `0` without an exit rule."""
    sk = skeleton(base)
    P = np.exp(sk.logP)
    rho = 0.0
    for R in np.flatnonzero(sk.is_exit_rule):
        rho = max(rho, max(float(P[p]) for p in sk.rule_prods[R] if sk.stay[p]))
    return rho


def _best_log_masses(sk: Skeleton) -> np.ndarray:
    """`ln` of the caller's heaviest derivation mass from each rule: max-plus sweeps to the fixed point."""
    best = np.full(sk.n_rules, -np.inf)
    for _ in range(sk.n_rules + 2):
        new = np.full(sk.n_rules, -np.inf)
        for R in range(sk.n_rules):
            for p in sk.rule_prods[R]:
                new[R] = max(new[R], float(sk.logP[p]) + sum(best[S] for S in sk.children[p]))
        if np.array_equal(new, best):
            return best
        best = new
    raise SolveFailed("the heaviest derivation masses did not settle")


def _forced_stay_factors(sk: Skeleton, pos: int) -> ForcedStayFactors:
    part = sk.parts[pos]
    names = tuple(sk.grammar.rules[R] for R in part.rules)
    best = _best_log_masses(sk)
    logc = float(np.max(best[part.rules]))
    exit_rules = np.flatnonzero(part.is_exit_rule)
    G = len(exit_rules)
    gidx = np.full(part.n, -1, dtype=np.int64)
    gidx[exit_rules] = np.arange(G)
    local = sk.local

    def conts(p: int) -> tuple[list[int], int]:
        kids = [int(local[sk.children[p][i]]) for i in sk.inside[p]]
        return sorted(set(kids)), len(kids)

    # Wk[i, a]: ln of the largest walk mass from local rule i arriving at exit rule a
    Wk = np.full((part.n, max(G, 1)), -np.inf)
    for i in exit_rules:
        Wk[i, gidx[i]] = 0.0
    ef = np.flatnonzero(~part.is_exit_rule)
    for _ in range(part.n + 2):
        new = Wk.copy()
        for i in ef:
            R = int(part.rules[i])
            row = np.full(Wk.shape[1], -np.inf)
            for p in sk.rule_prods[R]:
                ks, k = conts(p)
                base = float(sk.logP[p]) + (k - 1) * logc
                row = np.maximum(row, base + np.max(Wk[ks], axis=0))
            new[i] = row
        if np.array_equal(new, Wk):
            break
        Wk = new
    else:
        raise SolveFailed("the exit-rule walks of a component did not settle (an exit-free cycle at probability one)")
    M = np.full((max(G, 1), max(G, 1)), -np.inf)  # M[a, b]: ln of the largest segment mass from exit rule a arriving at b
    for i in exit_rules:
        R = int(part.rules[i])
        for p in sk.rule_prods[R]:
            if not sk.stay[p]:
                continue
            ks, k = conts(p)
            M[gidx[i]] = np.maximum(M[gidx[i]], float(sk.logPf[p]) + (k - 1) * logc + np.max(Wk[ks], axis=0))
    f = float(np.exp(np.max(M))) if G else 0.0
    X = M.copy()
    for _ in range(G - 1):  # max-plus powers: the chains of G segments
        X = np.max(X[:, :, None] + M[None, :, :], axis=1)
    f_round = float(np.exp(np.max(X))) if G else 0.0
    return ForcedStayFactors(names, float(math.exp(logc)), min(f, 1.0), int(G), min(f_round, 1.0))


# -- V.43(e)′: the density constant -----------------------------------------------------------------------------------


@dataclass(frozen=True)
class DensityBound:
    """V.43(e)′'s constant at one setting (float readings): `K` the most entries any derivation from the start makes
    into a forced component (`inf`: unbounded), `forced_stays` per cyclic component (by its rules' names) the bound
    `R_C` on the forced stays of one forced prefix (`0` on an unforced component, `inf` where unbounded), `stays` per
    component `π_C`, `switch_term` `S_sw`, and `value` `D̄ = Σ_C K · R_C · ln(1/π_C) + S_sw` (`inf` where a
    hypothesis fails). The Lean objects: `PricedGrammars.Laps.forcedStayDensityExponent`,
    `PricedGrammars.Laps.leastExitRuleStayMass`, `PricedGrammars.Laps.switchTerm`."""

    K: float
    forced_stays: dict
    stays: dict
    switch_term: float
    value: float


def _entries(sk: Skeleton, k: int) -> float:
    """The most entries into the cyclic component `k` (condensation index) over the derivations from the start."""
    comp = set(sk.comps[k].rules)
    E = np.zeros(sk.n_rules)
    for _ in range(sk.n_rules + 2):
        new = np.zeros(sk.n_rules)
        for R in range(sk.n_rules):
            if R in comp:
                continue
            new[R] = max(sum(1.0 if S in comp else E[S] for S in sk.children[p]) for p in sk.rule_prods[R])
        if np.array_equal(new, E):
            break
        E = new
    else:
        return math.inf
    return 1.0 if sk.start in comp else float(E[sk.start])


def _forced_stay_bound(sk: Skeleton, pos: int, top: int) -> float:
    """`R_C`: the most forced stays of one forced prefix in the component, its count drawn at most `top`: `M(R, ℓ)` with
    `M(·, 0) = 0`, an exit rule `1 + max_p Σ_c M(c, ℓ − 1)`, an exit-free rule `max_p max_c [M(c, ℓ) + Σ_{c′≠c} M(c′,
    ℓ − 1)]` (a fresh count is at most `ℓ − 1`, `M` nondecreasing in `ℓ`), a max-plus fixed point per count —
    unbounded (`inf`) when an exit-free cycle gains (a fresh reference on a pass loop)."""
    part = sk.parts[pos]
    local = sk.local
    prev = np.zeros(part.n)
    for _ in range(top):
        cur = np.zeros(part.n)
        for i in np.flatnonzero(part.is_exit_rule):
            R = int(part.rules[i])
            cur[i] = 1.0 + max(sum(prev[local[sk.children[p][c]]] for c in sk.inside[p])
                               for p in sk.rule_prods[R] if sk.stay[p])
        ef = np.flatnonzero(~part.is_exit_rule)
        for _ in range(part.n + 2):
            new = cur.copy()
            for i in ef:
                R = int(part.rules[i])
                best = 0.0
                for p in sk.rule_prods[R]:
                    ks = [int(local[sk.children[p][c]]) for c in sk.inside[p]]
                    tot = sum(prev[x] for x in ks)
                    best = max(best, max(cur[x] + tot - prev[x] for x in ks))
                new[i] = best
            if np.array_equal(new, cur):
                break
            cur = new
        else:
            return math.inf
        if np.array_equal(cur, prev):
            break
        prev = cur
    return float(np.max(prev)) if part.n else 0.0


def _density_bound(law: ForcedLaw) -> DensityBound:
    sk = law.sk
    names = sk.grammar.rules
    P = np.exp(sk.logP)
    forced_stays, stays = {}, {}
    forced = [i for i in range(len(sk.cyclic)) if law.range_of(i) != (0, 1)]
    K = max((_entries(sk, sk.cyclic[i]) for i in forced), default=0.0)
    total = 0.0
    for i, k in enumerate(sk.cyclic):
        key = tuple(names[R] for R in sk.comps[k].rules)
        part = sk.parts[i]
        pis = [float(sum(P[p] for p in sk.rule_prods[int(R)] if sk.stay[p])) for R in part.rules[part.is_exit_rule]]
        stays[key] = min(pis) if pis else 0.0
        forced_stays[key] = _forced_stay_bound(sk, i, law.ranges.top(i)) if i in forced else 0.0
        if forced_stays[key]:
            total += K * forced_stays[key] * math.log(1.0 / stays[key])
    sw = 0.0
    if law.labelled_start:
        for R in range(sk.n_rules):
            if sk.reach_rule[R] and sk.cyc[R] < 0 and sk.reaches_cyclic[R]:
                sw += math.log(1.0 / float(sum(P[p] for p in sk.rule_prods[R] if sk.lr[p])))
    return DensityBound(K, forced_stays, stays, sw, total + sw)
