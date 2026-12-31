"""The powered system, Rényi diversities of the law, collisions, and the powered matrix.

The powered sums `Y_k(R) = Σ_{τ∈Der(R)} P(τ)^k` (the Rényi sums of the derivation law) are the least
solution of (II.11(a), II.13)

    Y_k(R) = Σ_p P(p|R)^k Π_S Y_k(S)^{c_p(S)},     P(p|R)^k = (m_p Γ̄(R) / (n_R Γ̄(p)))^k,

finite in `(0, 1]` at every order `k ≥ 1` (no divergence there, II.11(b)) and possibly infinite below. From them:
- the Rényi diversity `eff_k(s) = Y_k(s)^{1/(1−k)}`, with `eff_1 = exp H(s)` and
  `eff_∞(s) = 1/max_τ P(τ)` (II.D7);
- the collision probability `Y_2(s)` (`collision_probability`): among `N` independent draws the expected number of unordered
  coinciding pairs is exactly `C(N, 2) · Y_2(s)` (II.13(a), G14), with variance
  `C(N,2)(Y_2 − Y_2²) + N(N−1)(N−2)(Y_3 − Y_2²)` (II.13(b)).

The cross collision mass of two laws on one skeleton, `⟨μ, μ′⟩ = Σ_τ μ(τ) μ′(τ)` (II.D22), is the least
solution at the start of the cross collision system `Y(R) = Σ_p μ(p|R) μ′(p|R) Π_S Y(S)^{c_p(S)}`, in `[0, 1]`
(II.45): the powered system at the product of two rows, `⟨μ, μ⟩ = Y_2`. A formula reading two laws; no
row of either is edited.

The powered matrix is `M_β(R, S) = Σ_p P(p|R)^β c_p(S) = (Γ̄(R)/n_R)^β Σ_p (m_p/Γ̄(p))^β c_p(S)`
(II.D7), with `M_1 = M`.

## Implements
G13 (II.11: the powered system exists at every order `≥ 1`),
G14 (II.13(a), (b); II.45 the cross collision system, `cross_collision`); II.D7 (the powered system of order `k`, order two the collision probability), II.D22, II.12(b), II.56(a), (b). The powered system is the general tree total at the coefficient `P(p|R)^k` (Lean
`PricedGrammars.TreeSystem.poweredSum_eq_treeTotal`, every real `k`; step and iterates
`PricedGrammars.TreeSystem.poweredStep_eq_treeStep`,
`PricedGrammars.TreeSystem.poweredIter_eq_iterate_treeStep`), hence the least solution
(`PricedGrammars.TreeSystem.treeStep_treeTotal`, `PricedGrammars.TreeSystem.treeTotal_eq_iSup_iterate`);
the cross collision system is the tree total at the coefficient `μ(p|R) μ′(p|R)`, its least solution at most
one and its value the cross collision mass (II.45, `PricedGrammars.Book.ChapterII.crossCollisionSum_least_le_one`, `PricedGrammars.Book.ChapterII.crossCollisionMass_derivationMeasure`, `PricedGrammars.Book.ChapterII.realRadius_treeJacobian_crossCollisionSum_lt_one`:
`PricedGrammars.CrossCollision.isLeast_crossCollisionSum`,
`PricedGrammars.CrossCollision.crossCollisionSum_le_one`,
`PricedGrammars.CrossCollision.crossCollisionMass_derivationMeasure`, the tangent's radius below one
`PricedGrammars.CrossCollision.realRadius_treeJacobian_crossCollisionSum_lt_one`);
the collision probability is the powered sum of order two (`PricedGrammars.Skeleton.collisionProbability_eq`),
so a tree total by the bridge at `k = 2`; the powered matrix is the
system's Jacobian at `Y = 1` (`PricedGrammars.TreeSystem.treeJacobian_one_rpow`).

## Scope
Least solutions in floating point (see `systems.log_least_solution`), every finite/infinite verdict
certified under outward rounding (`polycert`): at an order where the system is critical the solve raises `Undecided`
rather than guess. `eff_k` is returned as `inf` where `Y_k` is infinite
(below the critical order, `k < 1` only). A cut pricing's cut law is not built here.
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np

from ..certify import down, up
from ..counting.sums import longest_per_rule
from ..errors import InvalidArgument, Undecided
from ..grammar import NamedArray
from ..systems import certified_least_solution, cheapest, log_least_solution, mean_matrix
from . import common
from .entropy import entropy


def powered_matrix(priced: Any, beta: float) -> np.ndarray:
    """`M_β(R, S) = (Γ̄(R)/n_R)^β Σ_p (m_p/Γ̄(p))^β c_p(S)` (II.D7), rows and columns in rule order.

    The mean matrix with every pricing output raised to the power `β`; `M_1 = M`. Lean:
    `PricedGrammars.TreeSystem.treeJacobian_one_rpow` (the Jacobian of the powered system at `Y = 1`).
    """
    g = priced.grammar
    return mean_matrix(g, np.exp(common.real(beta, "beta") * common.log_output(priced)))


def powered_sums(priced: Any, k: float) -> NamedArray:
    """`Y_k(R) = Σ_{τ∈Der(R)} P(τ)^k`, the least solution of the powered system (II.11(a)).

    The sum of the `k`-th powers of the derivation probabilities; `inf` where it diverges (at `k ≤ 0`, at every rule
    with infinitely many derivations: `Y_0` is their number). The result keeps
    its logarithms: a finite sum past the largest double reads `inf` in the map and finite in `.log`. Lean:
    `PricedGrammars.TreeSystem.poweredSum_eq_treeTotal` (the least solution by
    `PricedGrammars.TreeSystem.treeTotal_eq_iSup_iterate`); at most one at `k ≥ 1`,
    `PricedGrammars.BatchCollision.poweredSum_le_one_of_one_le`.
    """
    k = common.real(k, "k")
    return priced.grammar.log_rule_map(_log_powered_sums(priced, k))


def _log_powered_sums(priced: Any, k: float) -> np.ndarray:
    """`ln Y_k` at every rule. At `k ≤ 0` every term is at least one, so the sum counts at least the derivations: it
    is `inf` exactly at the rules that reach a cycle, which the skeleton says, and a finite sum at the others."""
    g = priced.grammar
    log_coef = k * common.log_output(priced)
    if k > 0:
        return log_least_solution(g, log_coef)
    finite = np.flatnonzero(np.isfinite(longest_per_rule(g)))
    out = np.full(len(g.rules), np.inf)
    if len(finite):
        out[finite] = log_least_solution(g, log_coef, targets=finite)[finite]
    return out


def renyi_diversity(priced: Any, k: float, start: str | None = None) -> float:
    """`eff_k(s) = Y_k(s)^{1/(1−k)}` for `k ≥ 0` (II.D7); `eff_1 = exp H(s)`, `eff_∞ = 1/max_τ P(τ)`.

    The number of equally likely derivations that would give the same `k`-th power sum; `inf` where that sum
    diverges. Refused (`Unrepresentable`) when it is finite and past the largest double: `log_renyi_diversity`
    reads its logarithm.
    """
    log_value = log_renyi_diversity(priced, k, start)
    if log_value == math.inf:
        return math.inf
    return common.exponential(log_value, f"the Rényi diversity of order {k!r}",
                              f"log_renyi_diversity(priced, {k!r}, start)")


def log_renyi_diversity(priced: Any, k: float, start: str | None = None) -> float:
    """`ln eff_k(s) = ln Y_k(s)/(1 − k)` for `k ≥ 0` (II.D7), in nats: `H(s)` at `k = 1` (`entropy`),
    `−ln max_τ P(τ)` at `k = ∞`; `inf` where `Y_k(s)` diverges.

    `ln Y_k` is the cumulant generating function of the code length at `1 − k` (II.12(b)); near `k = 1` the
    quotient is read in the form that keeps its digits (`common.tilted_mean`), so it runs into `H(s)`."""
    k = common.number(k, "k")
    if not k >= 0:
        raise InvalidArgument(f"Renyi diversities are read at k >= 0, got {k!r}")
    g = priced.grammar
    s = common.start_index(g, start)
    if k == 1:
        return entropy(priced, start)
    log_P = common.log_output(priced)
    if math.isinf(k):
        return float(cheapest(g, 0.0 - log_P)[s])
    log_Y = _log_powered_sums(priced, k)
    if math.isinf(log_Y[s]):
        return math.inf
    return common.tilted_mean(g, log_P, -log_P, 1.0 - k, log_Y, s) + 0.0  # no minus zero


def collision_probability(priced: Any, start: str | None = None) -> float:
    """`Y_2(s) = Σ_τ P(τ)²` (II.D7): the chance that two independent draws from `start` coincide.

    Lean: `PricedGrammars.Skeleton.collisionProbability_eq` (`Y_2 = Y_k` at `k = 2`), read here
    as the powered system at order two (`PricedGrammars.TreeSystem.poweredSum_eq_treeTotal`)."""
    g = priced.grammar
    return float(powered_sums(priced, 2).array[common.start_index(g, start)])


def cross_collision(p: Any, q: Any, start: str | None = None) -> float:
    """`⟨μ, μ′⟩ = Σ_τ μ(τ) μ′(τ)` (II.D22, II.45): the chance that a draw from `p` and an independent draw
    from `q`, both from `start`, are the same derivation.

    The least solution at `start` of the cross collision system `Y(R) = Σ_p μ(p|R) μ′(p|R) Π_S Y(S)^{c_p(S)}`,
    certified finite (`systems.certified_least_solution`); in `[0, 1]`, and `collision_probability(p)` at `q = p`.
    The two pricings are read on one skeleton as II.D14 reads them (`common.two_pricings`: the same
    skeleton, or `p` the pricing of a mask of `q`'s, the sum then over the derivations `p` reaches; `0`
    from a rule the mask pruned). Lean: II.45, `PricedGrammars.Book.ChapterII.crossCollisionSum_least_le_one`, `PricedGrammars.Book.ChapterII.crossCollisionMass_derivationMeasure`
    (`PricedGrammars.CrossCollision.isLeast_crossCollisionSum`,
    `PricedGrammars.CrossCollision.crossCollisionMass_derivationMeasure`).
    """
    return float(math.exp(_cross_collision_log(p, q, start, 0.0)))


def cross_collision_bracket(p: Any, q: Any, start: str | None = None) -> tuple[float, float]:
    """`(lower, upper)` around `⟨μ, μ′⟩` for the two EXACT pricing outputs: the certified bounds of the least solution
    (`systems.certified_least_solution`) at the coefficients `ln μ + ln μ′` read from the two brackets' row bounds
    (II.34(c)) and rounded outward (the least solution is nondecreasing in every coefficient), the upper end capped
    at one (II.45). `Undecided` when a solve has no checked bracket or the system is not certified finite."""
    lo = _cross_collision_log(p, q, start, -1.0)
    hi = _cross_collision_log(p, q, start, 1.0)
    return float(down(math.exp(lo))) if lo > -math.inf else 0.0, min(1.0, float(up(math.exp(hi))))


def _cross_collision_log(p: Any, q: Any, start: str | None, side: float) -> float:
    """`ln Y(start)` of the cross collision system: the floats' value (`side = 0`), the certified lower
    (`−1`) or upper (`+1`) bound at the lower or upper row bounds."""
    pair = common.two_pricings(p, q)
    s_full = common.start_index(pair.full, start)
    if pair.masked and pair.full.rules[s_full] not in pair.grammar.rule_positions:
        return -math.inf  # `p` reaches no derivation from there
    s = pair.start(start)
    coef = pair.log_P + pair.log_Q
    if side:
        ends, end = common.log_row_bounds, int(side > 0)
        other = ends(q)[end]
        coef = ends(p)[end] + (other if pair.positions is None else other[pair.positions])
        coef = up(coef) if side > 0 else down(coef)
    sol = certified_least_solution(pair.grammar, coef, targets=[s])
    value = {0.0: sol.log, 1.0: sol.upper, -1.0: sol.lower}[side][s]
    if not (np.isfinite(sol.log[s]) or (side < 0 and sol.log[s] == -np.inf)) or (side > 0 and not np.isfinite(value)):
        raise Undecided("the cross collision system's least solution was not certified finite "
                        "(II.45 places it in [0, 1])")
    return float(value)


def expected_coinciding_pairs(priced: Any, n: int, start: str | None = None) -> float:
    """`𝔼[coll_N] = C(N, 2) · Y_2(s)` (II.13(a), G14): exact at every `N`.

    Each of the `N(N−1)/2` unordered pairs of draws coincides with probability `Y_2(s)`.
    """
    n = _draws(n)
    return n * (n - 1) / 2 * collision_probability(priced, start)


def coinciding_pairs_variance(priced: Any, n: int, start: str | None = None) -> float:
    """`Var(coll_N) = C(N,2)(Y_2 − Y_2²) + N(N−1)(N−2)(Y_3 − Y_2²)` (II.13(b)).

    Pairs sharing a draw are correlated through `Y_3`, the chance that three draws coincide.
    """
    n = _draws(n)
    g = priced.grammar
    s = common.start_index(g, start)
    Y2 = float(powered_sums(priced, 2).array[s])
    Y3 = float(powered_sums(priced, 3).array[s])
    value = n * (n - 1) / 2 * (Y2 - Y2**2) + n * (n - 1) * (n - 2) * (Y3 - Y2**2)
    return max(value, 0.0)  # a variance: at a law of one derivation the rounding can carry it below zero


def _draws(n: Any) -> int:
    if isinstance(n, bool) or not isinstance(n, (int, np.integer)) or n < 0:
        raise InvalidArgument(f"the number of draws must be a non-negative int, got {n!r}")
    return int(n)
