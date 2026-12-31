"""The law of greatest entropy at a fixed expected charge, named by that property and read into shares.

On an admissible grammar with start `s` and a positive charge `γ` (II.D20), with `Γ_γ(τ)` the
accumulated charge of a derivation:

    Z_θ(R) = Σ_{τ∈Der(R)} e^{−θ Γ_γ(τ)},     Q_θ(p|R) = e^{−θγ(p)} Π_S Z_θ(S)^{c_p(S)} / Z_θ(R),

for `θ` above the abscissa of convergence `θ_γ = inf{θ : Z_θ(s) < ∞}`. For every target `c` with
`Γ_min(s) < c < sup_τ Γ_γ(τ)` exactly one law on `Der(s)` has the greatest entropy among the laws with
expected charge `c`: `Q_θ` at the unique `θ` whose expected charge is `c`; its
entropy is `θc + ln Z_θ(s)` (II.37(a)). That law is proper, strictly positive and subcritical, so its
shares at `γ` are read off the chart, `m_p = n_R Q_θ(p|R) Γ̄(p)/Γ̄(R)` with `Γ̄` its expected charges
(II.37(b)). Nothing is edited: the law is named by a property and installed only as that share vector
(probabilities are output only).

**How `θ` is found.** The expected charge `Γ̄(s)` of `Q_θ` (one linear solve under `Q_θ`) is strictly
decreasing and continuous in `θ` on `(θ_γ, ∞)` (strictly when two derivations differ in charge, which the
target's range check `Γ_min(s) < c` implies), tends to `Γ_min(s)` as `θ → ∞` and, when `Der(s)` is
infinite, to `∞` at `θ_γ` (II.37(a); proved:
`PricedGrammars.Skeleton.continuousOn_maxEntropy_expectedCharge`,
`PricedGrammars.Skeleton.strictAntiOn_maxEntropy_expectedCharge`,
`PricedGrammars.Skeleton.tendsto_maxEntropy_expectedCharge_atTop`,
`PricedGrammars.Skeleton.exists_tendsto_maxEntropy_expectedCharge_nhdsGT`; the unique `θ`
`PricedGrammars.Skeleton.maxEntropy_existsUnique`). The abscissa `θ_γ` is located as in `counting_sequence.py` (it is the
charge-graded pressure at order zero); `θ` is then found by bisection on a bracket found by
doubling, reading `Γ̄(s) = ∞` where `Z_θ` diverges. `Z_θ` is solved in logs (`systems.log_least_solution`), so
it keeps its digits at every `θ`; it is the charge-graded counting sequence's tree total
(`PricedGrammars.TreeSystem.chargeCensus_eq_treeTotal`, its Jacobian
`PricedGrammars.TreeSystem.censusJacobian_toReal_eq_treeJacobian`). The admissibility of a `θ` (above `θ_γ`) is certified at `θ` itself,
under outward rounding: a checked supersolution of `Z_θ` with its Jacobian's radius checked below one.

## Implements
G81: II.37(a) (existence and uniqueness by the monotone expected charge; the entropy `θc + ln Z`), I.35
(the installable named law, at the weights `e^{−θγ}`: `PricedGrammars.NamedLaw.maxEntropyLaw_door`),
(b) (pricing coordinates: the shares at `γ` read off the chart); II.D20 (the charge-graded counting sequence at order
zero, its abscissa of convergence, the cheapest derivations). II.37(f), the law of greatest
entropy under a whole-grammar radius target `ρ(M) = r < 1` (`max_entropy_at_radius`; Lean `PricedGrammars.Book.ChapterII.exists_maxEntropy_of_realRadius_eq`,
`PricedGrammars.Book.ChapterII.exists_eq_zero_of_realRadius_eq_zero`), entering on its support as a named law through the chart (I.35(e)); the search in
log-weight coordinates through `scfg.domain`'s objects (the gauge `potential_shift`, the size-tilt line), with its
certificate (`RadiusCertificate`).

## Scope
From the grammar's start (every rule is reachable from it, so the law has a row at every rule). A
data charge (family or fixed values); a component-supplied charge is refused with its remedy: pass
the frozen values it supplied as a fixed charge. The ends `c = Γ_min(s)` (the uniform law on the
cheapest derivations, a mask) and, on a finite `Der(s)`, the largest charge, are refused: they are masks, a
structure change. A target so large that its `θ` lies within the floats' reach of
`θ_γ` is refused (`SolveFailed`) rather than returned with a miss above `1e-7`, relatively (`MATCH`:
an implementation choice — the book states the exact `θ`; the tolerance is this package's).
The law is installed through the chart as a named law (`named.install_named_law`, I.35). The law
`Q_θ` is read through the chart in logarithms (`chart.log_read_off`): a probability below the
smallest double (a derivation far dearer than the cheapest, at a large `θ`) keeps its share, and only
the float view of the result shows it as zero. A cut pricing's cut law
is not built here. `charge=None` is the step charge (the grammar is not yet
priced); see `measure/__init__.py`. `max_entropy_at_radius` is a numerical search in log-weight
coordinates (II.53: a table `θ` named by the rows of its named law, moved onto the target along its size-tilt
line; BFGS from several starts, then on the faces `θ = −∞` its vanishing productions reach): no probability row is
formed or renormalised (probabilities are output only). It certifies the maximum GLOBALLY only at `r = 0` (an exhaustive
search over acyclic supports, on small skeletons; past its limits the law returned at `r = 0` is the best a search
found, with the certificate "none"); at `0 < r < 1` its certificate is LOCAL (stationarity, a
negative reduced Hessian, no gain from reopening a dropped production), neither global maximality nor uniqueness
(II.37(f) claims existence only); dense linear algebra, for grammars of tens of rules.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from functools import cached_property
from typing import Any

import numpy as np

from .. import charge as charges
from .. import chart, named
from ..errors import InvalidArgument, SolveFailed, Undecided
from ..systems import MATCH, MAX_DOUBLINGS, blocks, certified_least_solution, cheapest, mean_matrix, pieces
from . import common
from .counting_sequence import abscissa
from .maxent_radius import (
    RADIUS_CURVATURE,
    RADIUS_FACES,
    RADIUS_GRADIENT,
    RADIUS_MATCH,
    RADIUS_REOPEN,
    RADIUS_SPREAD,
    RADIUS_STARTS,
    ZERO_EXHAUSTIVE,
    ZERO_MOVES,
    ZERO_ORDERS,
    MaxEntropyAtRadius,
    RadiusCertificate,
    max_entropy_at_radius,
)

__all__ = [
    # the law of greatest entropy at an expected charge (this module)
    "BISECTION_STEPS", "MaxEntropyLaw", "max_entropy",
    # the law of greatest entropy under a radius target (`maxent_radius`)
    "RADIUS_CURVATURE", "RADIUS_FACES", "RADIUS_GRADIENT", "RADIUS_MATCH", "RADIUS_REOPEN", "RADIUS_SPREAD",
    "RADIUS_STARTS", "ZERO_EXHAUSTIVE", "ZERO_MOVES", "ZERO_ORDERS", "MaxEntropyAtRadius", "RadiusCertificate", "max_entropy_at_radius",
]

BISECTION_STEPS = 300


@dataclass(frozen=True)
class MaxEntropyLaw:
    """The law of greatest entropy at an expected charge (II.37).

    `theta` is its `θ`; `priced` the grammar priced at the charge at the shares the chart reads off
    the law (its pricing output is the law, its `Γ̄(s)` the target); `entropy` is `θc + ln Z_θ(s)`;
    `abscissa` is `θ_γ` (`-inf` when `Der(s)` is finite).
    """

    theta: float
    priced: Any
    entropy: float
    abscissa: float


def max_entropy(grammar: Any, expected_charge: float, charge: Any = None) -> MaxEntropyLaw:
    """The law of greatest entropy among those with expected charge `expected_charge` (G81).

    Each derivation weighted by `e^{−θ Γ_γ(τ)}`, with `θ` chosen so the expected charge is the
    target; returned priced at `charge` (default the step charge) at the shares read off the chart. A search over
    `θ`, each step a nonlinear solve: half a minute on a grammar of 400 rules.
    """
    target = common.number(expected_charge, "expected_charge")
    resolved = charges.require_data(charge, grammar, "max_entropy",
                                    remedy="max_entropy reads a data charge (a family or fixed values); a "
                                           "component-supplied charge is read as the frozen values it supplied: "
                                           "pass them as a fixed charge")
    tilt = _Tilt(grammar, resolved.values)
    tilt.check(target)
    theta = tilt.theta_for(target)
    priced, log_Z = tilt.install(theta, resolved.family)
    reached = float(priced.solved_charge.array[tilt.start])
    if abs(reached - target) > MATCH * target:
        raise SolveFailed(
            f"the expected charge {target!r} is too close to the abscissa of convergence for double "
            f"precision (reached {reached!r} at θ = {theta!r}, the abscissa at {tilt.abscissa!r})"
        )
    return MaxEntropyLaw(theta, priced, float(theta * reached + log_Z[tilt.start]), tilt.abscissa)


class _Tilt:
    """The tilted laws `Q_θ` of a grammar at a data charge `γ`, from its start: their abscissa of convergence, their
    expected charge, the `θ` of a target, and the pricing that installs one."""

    def __init__(self, grammar: Any, gamma: np.ndarray):
        self.grammar, self.gamma, self.start = grammar, gamma, grammar.start_index
        self.finite = not common.cyclic_components(grammar, common.reach(grammar, self.start))

    @cached_property
    def abscissa(self) -> float:
        """`θ_γ`, the abscissa of convergence, below which `Z_θ(s)` diverges (`-inf` when `Der(s)` is
        finite)."""
        g = self.grammar
        return -math.inf if self.finite else abscissa(g, np.zeros(len(g.productions)), self.gamma, self.start)

    def check(self, target: float) -> None:
        """Refuse a target outside `(Γ_min(s), sup_τ Γ_γ(τ))`: its ends are masks, not tilts."""
        g, s = self.grammar, self.start
        least = cheapest(g, self.gamma)
        most = _dearest(g, self.gamma)[s] if self.finite else math.inf
        if not least[s] < target < most:
            raise InvalidArgument(
                f"the expected charge must lie strictly between the cheapest derivation's "
                f"({least[s]:.12g}) and {'the dearest' if self.finite else 'infinity'} ({most:.12g}); "
                f"got {target!r}"
            )

    def _counting_sequence(self, theta: float):
        """The certified least solution `ln Z_θ` at the weights `e^{−θγ}`, or None at or below `θ_γ`.
        Admissibility is certified under outward rounding: `θ > θ_γ` exactly when `Z_θ` is finite with its
        Jacobian's radius below one (the dressed matrix of `Q_θ`, II.37), checked by a supersolution
        (`certified_least_solution(strict=True)`); `Undecided` within rounding of `θ_γ`."""
        solution = certified_least_solution(self.grammar, -theta * self.gamma, strict=True)
        return solution if np.all(np.isfinite(solution.log)) else None

    def log_law(self, theta: float) -> tuple[np.ndarray, np.ndarray] | None:
        """`(ln Q_θ, ln Z_θ)`, or None at or below `θ_γ` (`_counting_sequence`): the rows of the named law of
        the weights `e^{−θγ}` (`named.log_named_rows`)."""
        solution = self._counting_sequence(theta)
        if solution is None:
            return None
        return named.log_named_rows(self.grammar, -theta * self.gamma, solution.log), solution.log

    def expected(self, theta: float) -> float:
        """`Γ̄(s)`, the expected charge of `Q_θ` (`inf` beyond or at `θ_γ`).

        For the search only, a `θ` the floats cannot place on either side of `θ_γ` (`Undecided`)
        reads as `θ_γ` (`inf`): the search then moves away from it, and the `θ` it returns is one
        whose law was certified admissible (never the undecided one)."""
        try:
            found = self.log_law(theta)
            if found is None:
                return math.inf
            g, Q = self.grammar, np.exp(found[0])
            M = mean_matrix(g, Q, sparse=True)
            expected_charge = chart.expected_charge_of_law(M, common.row_average(g, Q, self.gamma), blocks(g))
        except Undecided:
            return math.inf
        # None: at θ_γ, critical to the floats
        return math.inf if expected_charge is None else float(expected_charge[self.start])

    def theta_for(self, target: float) -> float:
        """The `θ` at which `Γ̄(s)` of `Q_θ` meets the target: it falls in `θ`; a doubling bracket, then bisection to the
        last representable `θ` (near `θ_γ` it is steep)."""
        lo, hi = _bracket(self.expected, target, self.abscissa)
        for _ in range(BISECTION_STEPS):
            mid = (lo + hi) / 2
            if not lo < mid < hi:
                break
            if self.expected(mid) > target:
                lo = mid
            else:
                hi = mid
        return hi

    def install(self, theta: float, family: Any) -> tuple[Any, np.ndarray]:
        """`Q_θ` priced at the charge, its shares read off the chart in logarithms (a production
        probability below the smallest double keeps its share); with `ln Z_θ`.

        Through the chart as a named law (`named.install_named_law`, I.35): `Q_θ` is the named law of the weights
        `e^{−θγ}`, its normaliser the charge-graded counting sequence `Z_θ`, its size finite above `θ_γ`
        (`PricedGrammars.NamedLaw.maxEntropyLaw_door`); the install reads the certificate at `θ` that
        `_counting_sequence` already holds and re-checks the size (defensive)."""
        from ..priced import price

        solution = self._counting_sequence(theta)
        if solution is None:
            raise SolveFailed(f"theta = {theta!r} is not certified above the abscissa of convergence {self.abscissa!r}")
        installed = named.install_named_law(self.grammar, -theta * self.gamma, self.gamma,
                                            what=f"the maximum-entropy law at theta = {theta!r}",
                                            solution=solution)
        return (price(self.grammar, family if family is not None else self.gamma, log_shares=installed.log_shares),
                solution.log)


def _bracket(expected: Any, target: float, theta_abscissa: float) -> tuple[float, float]:
    """`lo < hi` with `expected(lo) > target ≥ expected(hi)`, by doubling away from `θ_γ`."""
    if math.isinf(theta_abscissa):
        lo, hi = -1.0, 1.0
        for _ in range(MAX_DOUBLINGS):
            if expected(lo) > target:
                break
            lo *= 2
        else:
            raise SolveFailed("no θ found whose expected charge exceeds the target")
    else:
        lo, hi = theta_abscissa, theta_abscissa + 1.0
        at_abscissa = expected(lo)
        if not at_abscissa > target:
            raise SolveFailed(
                f"the expected charge {target!r} is too close to the abscissa of convergence for double precision: "
                f"at the abscissa θ_γ = {theta_abscissa!r} (as the floats place it) the law's expected charge is "
                f"{at_abscissa!r}; the target is reached only at a θ nearer the abscissa than a double resolves "
                "(a cyclic component goes critical there while the start reaches it with tiny probability)"
            )
    for _ in range(MAX_DOUBLINGS):
        if expected(hi) <= target:
            return lo, hi
        hi = lo + 2 * (hi - lo) if not math.isinf(theta_abscissa) else 2 * hi
    raise SolveFailed("no θ found whose expected charge is below the target")


def _dearest(grammar: Any, gamma: np.ndarray) -> np.ndarray:
    """`max_τ Γ_γ(τ)` per rule, bottom-up over the condensation: finite on the rules whose reach is
    acyclic, `inf` on every rule that reaches a cycle."""
    x = np.full(len(grammar.rules), np.inf)
    known = np.zeros(len(grammar.rules))
    infinite = np.zeros(len(grammar.rules))
    for piece in pieces(grammar):
        if piece.cyclic or np.any(piece.outside @ infinite):
            infinite[piece.rules] = 1.0
            continue
        through = gamma[piece.prods] + piece.outside @ known
        x[piece.rules] = known[piece.rules] = np.max(through)
    return x
