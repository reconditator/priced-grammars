"""The cross collision mass (II.D22/V.D22) and the lap sweep's repeat measure (V.D22), as certified brackets.

For two laws `μ, μ′` priced on one skeleton, `⟨μ, μ′⟩ = Σ_τ μ(τ) μ′(τ)` is the least solution at the
start of the tree total at the coefficient `μ(p|R) μ′(p|R)`:

    Y(R) = Σ_p μ(p|R) μ′(p|R) Π_S Y(S)^{c_p(S)},

`Σ_p μ(p|R) μ′(p|R) ≤ 1` (Cauchy–Schwarz), so the least solution is at most one; `⟨μ, μ⟩` is the
collision probability `Y_2`. It is solved in logs by `systems.certified_least_solution`, which brackets
`ln Y` with a checked supersolution above and a checked subsolution below.

The repeat measure of stage `j` ending at `N`, with history `(μ_i, n_i)_{i<j}` and candidate `Q` with
`n_j` draws, is the collision measure of V.D13(c):

    ℛ(N; Q) = N⁻¹ [Σ_i C(n_i,2)⟨μ_i,μ_i⟩ + Σ_{i<i′} n_i n_{i′}⟨μ_i,μ_{i′}⟩ + Σ_i n_i n_j⟨μ_i,Q⟩ + C(n_j,2)⟨Q,Q⟩],

the expected number of coinciding pairs among the run's `N` draws per draw, never below the
expected repeat fraction (G67). Read as `[ℛ̲, ℛ̄]` from the brackets of its masses; the history's
part is computed once per stage.

The measure reads its laws through `pair_mass`: two pricings by `cross_collision`, two forced laws
(`forced.py`) by the pair skeleton of II.D22/V.D22, whose masses are sums over the labels' decorations: V.48
states that the cross collision mass of two forced laws is the tree total on the pair skeleton at the product of
the two decorated rows, weighted by the two start laws, and that its row sums are at most one
(`PricedGrammars.Book.ChapterV.crossCollisionMass_forcedLaw`, `PricedGrammars.Book.ChapterV.sum_pairCoeff_rows_le_one`).

## Implements
II.D22 and V.D22 (the cross system; II.45's value), V.D22 (the collision part of the measure,
certified readings of V.D13(d)); V.48 (the pair system of two forced laws and its row sums).

## Scope
The two laws must share one skeleton (the same `Grammar` object, or equal productions); the mask
case of `two_pricings` is not read. The exact repeat fraction is not read (no size tables). The weights `C(n_i, 2)` and `n_i n_{i′}` are
exact integers, bracketed as doubles; every product and sum of a bracket's ends is rounded outward (`nextafter`).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import numpy as np

from ...draw import pricing_rows
from ...errors import InvalidArgument
from ...moves.frame import read_pricing
from ...priced import PricedGrammar, priced_of
from ...systems import certified_least_solution


@dataclass(frozen=True)
class Mass:
    """`⟨μ, μ′⟩` at the start: `value` (the float solve) inside the certified `[lower, upper]`."""

    value: float
    lower: float
    upper: float


def log_product(p: PricedGrammar, q: PricedGrammar) -> np.ndarray:
    """`ln μ(p|R) + ln μ′(p|R)` per production, both laws on one skeleton."""
    p, q = read_pricing(p), read_pricing(q)
    if p.grammar is not q.grammar and p.grammar.productions != q.grammar.productions:
        raise InvalidArgument("the cross collision mass reads two pricings of one skeleton")
    return pricing_rows(p).log + pricing_rows(q).log


def cross_collision(p: PricedGrammar, q: PricedGrammar) -> Mass:
    """`⟨p, q⟩ = Σ_τ p(τ) q(τ)` from the start (II.D22/V.D22), with its certified bracket."""
    p, q = read_pricing(p), read_pricing(q)
    g = p.grammar
    s = g.start_index
    sol = certified_least_solution(g, log_product(p, q), targets=[s])
    with np.errstate(over="ignore"):
        return Mass(float(np.exp(sol.log[s])), float(np.exp(sol.lower[s])), float(np.exp(sol.upper[s])))


def pair_mass(p, q) -> Mass:
    """`⟨p, q⟩` for two laws of one skeleton: two pricings by `cross_collision`, two forced laws by their pair
    skeleton (`ForcedLaw.collision`; V.48, `PricedGrammars.Book.ChapterV.crossCollisionMass_forcedLaw`)."""
    p, q = priced_of(p), priced_of(q)
    if isinstance(p, PricedGrammar) and isinstance(q, PricedGrammar):
        return cross_collision(p, q)
    if isinstance(p, PricedGrammar) or isinstance(q, PricedGrammar):
        raise InvalidArgument("the cross collision mass reads two pricings or two forced laws, not one of each")
    return p.collision(q)


@dataclass(frozen=True)
class Reading:
    """`ℛ(N; Q)` (V.D22): the float value inside the certified `[lower, upper]`; `upper ≤ δ` meets the
    budget. `self_mass` and `cross` are the candidate's masses `⟨Q,Q⟩` and `⟨μ_i,Q⟩`.

    The head-exact measure (`head.py`) fills the rest: `head_size` derivations counted exactly, of total
    mass `head_mass` under `Q`, the head complete or not, and the collision reading it replaces at the
    same law (`collision_lower ≤ collision_value ≤ collision_upper`). A collision reading leaves them at
    their defaults."""

    value: float
    lower: float
    upper: float
    self_mass: Mass
    cross: tuple[Mass, ...]
    head_mass: float = 0.0
    head_size: int = 0
    head_complete: bool = True
    collision_value: float = math.nan
    collision_lower: float = math.nan
    collision_upper: float = math.nan


class CollisionMeasure:
    """The repeat measure of one stage (V.D22): `N`, `n_j` and the history `((μ_i, n_i))_{i<j}` (pricings, or forced
    laws of one base)."""

    def __init__(self, N: int, own: int, history: tuple[tuple[Any, int], ...]):
        if own < 1 or own + sum(n for _, n in history) > N:
            raise InvalidArgument("a stage's measure needs N at least the draws of the history and the stage")
        self.N, self.own, self.history = int(N), int(own), tuple(history)
        lo = hi = val = 0.0
        for i, (mu, n) in enumerate(self.history):
            for k, (nu, m) in enumerate(self.history[i:]):
                w = n * (n - 1) // 2 if k == 0 else n * m
                if w:
                    mass = pair_mass(mu, nu)
                    val += w * mass.value
                    w_lo, w_hi = _ends(w)
                    lo, hi = _down(lo + _down(w_lo * mass.lower)), _up(hi + _up(w_hi * mass.upper))
        self._fixed = (val, lo, hi)

    @property
    def fixed_upper(self) -> float:
        """The certified upper end (outward) of the history-only part
        `N⁻¹[Σ_{i<j} C(n_i,2)⟨μ_i,μ_i⟩ + Σ_{i<i′<j} n_i n_{i′}⟨μ_i,μ_{i′}⟩]` (the same at every candidate of the stage)."""
        return _up(self._fixed[2] / self.N)

    @property
    def weights(self) -> tuple[float, tuple[float, ...]]:
        """The coefficients of `⟨Q,Q⟩` and of each `⟨μ_i,Q⟩` in `N·ℛ`."""
        nj = self.own
        return nj * (nj - 1) / 2, tuple(n * nj for _, n in self.history)

    def reading(self, q: Any) -> Reading:
        """`ℛ(N; Q)` with its certified bracket."""
        nj = self.own
        w_self, w_cross = nj * (nj - 1) // 2, tuple(n * nj for _, n in self.history)  # exact integers
        own = pair_mass(q, q) if w_self else Mass(0.0, 0.0, 0.0)
        cross = tuple(pair_mass(mu, q) for mu, _ in self.history)
        val, lo, hi = self._fixed
        for w, m in ((w_self, own),) + tuple(zip(w_cross, cross)):
            if w:
                val += w * m.value
                w_lo, w_hi = _ends(w)
                lo, hi = _down(lo + _down(w_lo * m.lower)), _up(hi + _up(w_hi * m.upper))
        return Reading(val / self.N, max(_down(lo / self.N), 0.0), _up(hi / self.N), own, cross)


def _ends(w: int) -> tuple[float, float]:
    """An integer weight as a float bracket (exact below `2⁵³`)."""
    x = float(w)
    if int(x) == w:
        return x, x
    return (x, _up(x)) if int(x) < w else (_down(x), x)


def _up(x: float) -> float:
    return math.nextafter(x, math.inf)


def _down(x: float) -> float:
    return math.nextafter(x, -math.inf)
