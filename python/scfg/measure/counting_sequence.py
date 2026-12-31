"""The pressure of the counting sequence, the discovery exponent, and the pricing-coordinate divergence criterion.

The size-stratum sums `S_n(β) = Σ_{|τ|=n} P(τ)^β` have the generating function
`Σ_n S_n(β) e^{−zn} = Z_{β,z}(s)`, the least solution at `s` of the charged powered system (II.D19, II.56(d))

    Z_{β,z}(R) = Σ_p P(p|R)^β e^{−z B(p)} Π_S Z_{β,z}(S)^{c_p(S)},     P(p|R) = m_p Γ̄(R)/(n_R Γ̄(p)),

at the node grading `B ≡ 1`. The pressure is where it stops converging (II.D8, II.15(e)):
`𝒫(β) = −ln z*(β) = inf{z : Z_{β,z}(s) < ∞}`; graded by any positive charge `B` it is the
charge-graded pressure `𝒫_{γ′}(β)` (II.D19, G73). `𝒫(0) = b` is the growth of the counting sequence and `−𝒫(1) = r` the
size decay rate.

**How the pressure is computed.** `z ↦ Z_{β,z}(s)` is nonincreasing, finite above `𝒫_{γ′}(β)` and
infinite below it, so `𝒫_{γ′}(β)` is located by bisection on the verdict finite/infinite of the least
solution (`systems.log_least_solution`), after a bracket found by doubling. On a reach with no cyclic component
every `Z` is a finite sum, and the pressure is `−∞`.

**How the discovery exponent is computed.** The discovery exponent (Karlin's occupancy exponent, read
here at the grammar's size-stratum sums) `β*` is the root of the pressure when a cyclic component
is reachable and the counting sequence grows, and `0` otherwise (II.15(d), II.29(b)). `𝒫` is convex and
nonincreasing (II.15(a)); II.15(b) gives one way only: `Y_β(s) = Z_{β,0}(s)` is finite where `𝒫(β) < 0`
and infinite where `𝒫(β) > 0` (at `β*` on a branching reach `Y` may be finite with `𝒫 = 0`, II.38(a)).
The bisection rests instead on II.11(c),(d) (`PricedGrammars.Book.ChapterII.poweredSum_least_fixedPoint_poweredStep`): `β ↦ Y_β(s)` is
nonincreasing, finite above the critical order and infinite below it, and the critical order is `β*` when
a cyclic component is reachable. So `β*` is found by bisection on `[0, 1]` on the finiteness of `Y_β(s)`
(`Y_1 = 1` is finite; `Y_0(s)`, the number of
derivations, is infinite when a cyclic component is reachable). When every reachable cyclic
component is rigid (II.D9) the counting sequence is polynomial, `b = 0`, and `β* = 0` exactly (II.16(b)); when
no cyclic component is reachable, `Der(s)` is finite and `β* = 0` (II.19(a)).

**The criterion (G16, II.23).** For a reachable cyclic component `C`, `β ↦ ρ(M_β|C)` is continuous and
strictly decreasing on `[0, 1]` from `ρ(M_0|C) ≥ 1` to `ρ(M|C) < 1`; its crossing `β_C` of one is
found by bisection, and `β* ≥ max_C β_C`, with equality on the linear grammars (II.23(d),
`PricedGrammars.Book.ChapterII.poweredSum_eq_top_of_one_le_componentRadius_criterion`).

**The equipartition interval (II.29(d)).** When a cyclic component is reachable from `s`, the pressure
is convex and real near `1`, so its one-sided slopes `𝒫′_−(1) ≤ 𝒫′_+(1)` exist, and under the law
conditioned on `|τ| = n` the surprisal per node `s_P(τ)/n` lies in `[−𝒫′_+(1) − ε, −𝒫′_−(1) + ε]` with
probability tending to one along the sizes of an occupied residue class of a lowest dominant component
(II.29(d), Lean `PricedGrammars.Book.ChapterII.equipartition_interval_leftDeriv_rightDeriv`). By convexity every chord brackets the slopes from outside:
`(𝒫(1) − 𝒫(1−h))/h ≤ 𝒫′_−(1)` and `𝒫′_+(1) ≤ (𝒫(1+h) − 𝒫(1))/h` for every `h > 0`. `equipartition_interval`
reads these chords on the certified pressure brackets (outward-rounded at each step, the tightest over
a ladder of `h`), so the interval it returns CONTAINS `[−𝒫′_+(1), −𝒫′_−(1)]` and the concentration
holds in it; its ends approach the slopes as `h` falls (to about `EQUIPARTITION_STEPS[-1]` times the
curvature, plus the bisection's tolerance over `h`). It is not a two-sided enclosure of each slope: no
chord bounds the left slope from above at a corner. Where the interval is a point (a differentiable
`𝒫`) it is II.29(c)'s `λ(1)`; the law of `s_P(τ)/n` inside the interval is not a function of the
pressure (II.29(c)'s witness: one pressure, two limit laws), and nothing here reads it.

**The counting function and the component readings.** `counting_function` counts the derivations of
probability at least `1/x` (II.D8's `ν`) by enumerating their log-probabilities rule by rule, bottom-up, pruned at
`ln P ≥ −ln x` (a sub-derivation is at least as likely as the whole, so nothing below the threshold is ever
needed; `ν(x) ≤ x`). `discovery_bounds` reads II.18(a)'s bounds on `𝔼 U(N)` and II.17(a)'s exact sum, enclosed by
the enumeration. Per reachable cyclic component (II.D12, II.D23): the component radius `ρ_C` of `M_β|C`
(`component_radii`, a certified Collatz–Wielandt bracket from the bracket's row bounds), the component pressure
`𝒫_C(β)` (`component_pressures`, the pressure from a rule of `C`), the dominant and lowest dominant components at
an order (`dominant_component`), the span `ϖ_C` and the occupied residues (`component_spans`,
`occupied_residues`, exact integer arithmetic); the entropy `h(β)`, minus the Legendre transform of the pressure, enclosed from chords
(`legendre_entropy_interval`, II.20), the stay-bound exponent floor (`stay_exponent_bound`, V.15), and the pressure
enclosed by the bracket rows' powered matrices (`pressure_bounds`, III.22(c)).
The critical order over every real order (`critical_order`, II.D7): `−∞` on a reach with no cyclic
component, the discovery exponent otherwise.

## Implements
G15 (the
exponent as the root of the pressure; the degenerate arm of II.16), G16 (II.23(a), (c): the
component radii of `M_β` and the bound they give), G73 (II.35(a), (c): the counting sequence graded by a
positive charge and its pressure); G13's equipartition at a corner (II.29(d): `equipartition_interval`);
II.D8, II.D9, II.D19, II.56. The systems read here are multiplicative instances of
the general tree total, so each is its least solution (Lean `PricedGrammars.TreeSystem.treeStep_treeTotal`,
`PricedGrammars.TreeSystem.treeTotal_eq_iSup_iterate`): the charged powered system
`PricedGrammars.TreeSystem.chargedPoweredSum_eq_treeTotal`, the powered sums
`PricedGrammars.TreeSystem.poweredSum_eq_treeTotal`, the charge-graded counting sequence
`PricedGrammars.TreeSystem.chargeCensus_eq_treeTotal`. The powered matrix is the powered system's Jacobian
at `Y = 1` (`PricedGrammars.TreeSystem.treeJacobian_one_rpow`), and `Y_β ≥ 1` at `β ≤ 1`
(`PricedGrammars.Skeleton.one_le_poweredSum_of_finishProb_eq_one`), so a component radius above
one forces `Y_β = ∞` at a rule of that component, by the general bridge
`PricedGrammars.TreeSystem.exists_treeTotal_eq_top_of_one_lt_componentRadius` (radius at least one, for
powered sums only: `PricedGrammars.PoweredDivergence.poweredSum_eq_top_of_one_le_componentRadius`),
and so at every start that reaches it (at `β ≥ 0` and the rows of a law the program draws:
`PricedGrammars.PoweredDivergence.poweredSum_eq_top_of_reach`). The counting function and the
discovery bounds (II.17(a), (b), II.18(a), II.19's `ν`; Lean `PricedGrammars.Book.ChapterII.lintegral_distinctCount_eq_tsum`, `PricedGrammars.Book.ChapterII.ae_tendsto_log_distinctCountUpto_discoveryExponent`, `PricedGrammars.Book.ChapterII.limsup_log_countingFunction_eq_discoveryExponent`), the component
objects (II.D12, II.D23; `PricedGrammars.Book.ChapterII.pressure_eq_iSup_reachable_componentPressure`, `PricedGrammars.Book.ChapterII.exists_strataConvergeAlong_occupiedClasses`), the entropy `h` (II.20(a), (b); `PricedGrammars.Book.ChapterII.discoveryExponent_bounds_of_tangentIntercept`), the linear-grammar
identity and the branching gap read on the radii (II.26; `PricedGrammars.Book.ChapterII.pathClassIdentity`), the decay rate below every component radius
(II.46; `PricedGrammars.Book.ChapterII.sizeDecayRate_le_neg_log_componentRadius_of_isPricedRows`), the exponent from a stay bound (V.15; `PricedGrammars.Book.ChapterV.le_discoveryExponent_of_stay_bound`), and the certified pressure enclosure
(III.22(c); `PricedGrammars.Book.ChapterIII.certifiedPressure_enclosure`).

## Scope
Bisection to about `1e-12` in the order or the pressure, on CERTIFIED verdicts, each a certificate checked under outward rounding: the
least solution's finite/infinite verdict (`systems.log_least_solution`: a checked supersolution, a
checked growth vector) and the component radii's (`linear.below_one`, a checked Collatz–Wielandt
vector); a probe the floats cannot decide is never read as either side (`certify.bisect_convergence`), and
`abscissa_bracket` returns the bracket with its certified ends. Not computed here: the certificate `cert(x)`
and its grid (II.24, II.34: `measure.stage_certificate`), the pressure's derivative (only its one-sided slopes
are bracketed from outside, by `equipartition_interval` and `legendre_entropy_interval`), and the cumulative
discovery law `U(N)` itself (that is drawn, not computed; `discovery_bounds` encloses its mean); a cut
pricing's cut law is not built here. The readings that live in `measure.counting_function`, `measure.radii` and `measure.spans`
(re-exported here) have their own scope notes. A grading must be a data
charge (a family or a fixed positive charge). `grading=None` is the step charge; the `charge=None`
conventions of the other measurement families are in `measure/__init__.py`.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp

from .. import charge as charges
from ..certify import ConvergenceBracket, U, bisect_convergence, decided, down, up
from ..counting.sums import longest_per_rule
from ..errors import InvalidArgument, Refused, SolveFailed, Undecided
from ..grammar import Grammar
from ..systems import MAX_DOUBLINGS, below_one, certified_least_solution, log_least_solution
from . import common
from .counting_function import COUNT_LIMIT, EXPECTED_HORIZON, TIE, DiscoveryBounds, counting_function, discovery_bounds
from .radii import PressureEnclosure, StayBound, component_radii, pressure_bounds, stay_exponent_bound
from .spans import component_spans, occupied_residues

__all__ = [
    # the pressure and the discovery exponent (this module)
    "BISECTION_STEPS", "TOLERANCE", "EQUIPARTITION_STEPS", "DivergenceCriterion", "EquipartitionInterval",
    "DominantComponents", "LegendreEntropyInterval", "abscissa", "abscissa_bracket", "by_rule_local",
    "component_pressures", "critical_order", "discovery_exponent", "divergence_criterion", "dominant_component",
    "equipartition_interval", "legendre_entropy_interval", "pressure",
    # the same objects at a proper law (II.D8's last paragraph, II.59)
    "LAW_ROW_TOLERANCE", "LawSupport", "law_discovery_exponent", "law_left_intercept", "law_pressure",
    "law_pressure_bracket", "law_support",
    # the counting function and the discovery bounds (`counting_function`)
    "COUNT_LIMIT", "EXPECTED_HORIZON", "TIE", "DiscoveryBounds", "counting_function", "discovery_bounds",
    # the component radii, the stay-bound floor and the pressure enclosure (`radii`)
    "PressureEnclosure", "StayBound", "component_radii", "pressure_bounds", "stay_exponent_bound",
    # the spans and the occupied residues (`spans`)
    "component_spans", "occupied_residues",
]

BISECTION_STEPS = 200
TOLERANCE = 1e-12
CLOSING_STEPS = 30  # secant steps that close in on an abscissa before the bisection (`_located`)
EQUIPARTITION_STEPS = (1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4)  # the chords' widths `h` (II.29(d))


@dataclass(frozen=True)
class DivergenceCriterion:
    """The criterion of G16 from a start: `orders[C] = β_C` per reachable cyclic component `C`
    (keyed by its rule names), where `ρ(M_β|C)` crosses one, and `bound = max_C β_C ≤ β*`
    (`0` when no cyclic component is reachable). Each order is the lower end of its bracket, an order at
    which the radius is certified at least one, so `bound` is itself at most the discovery exponent."""

    orders: Mapping[tuple[str, ...], float]
    bound: float


def pressure(priced: Any, beta: float, grading: Any = "node", start: str | None = None) -> float:
    """`𝒫_{γ′}(β) = inf{z : Σ_τ P(τ)^β e^{−z Γ_{γ′}(τ)} < ∞}` (II.D8, II.D19); `−inf` on an acyclic reach.

    The exponential growth rate of the counting sequence of derivations from `start`, each counted with weight
    `P(τ)^β`, per unit of the grading charge `B` (`"node"`: one per production application, the
    size; else a charge family or a fixed positive charge; `grading=None` is the step charge
    `1 + cost`). `pressure(p, 0)` is the growth of the counting sequence `b`; `−pressure(p, 1)` the size decay rate
    `r`. When every reachable cyclic component is rigid (II.D9) the pressure at order 0 is exactly 0
    (II.16(b)).

    Lean: the counting sequence sum is `PricedGrammars.TreeSystem.chargedPoweredSum_eq_treeTotal` (at the coefficient
    `P(p|R)^β e^{−z B(p)}`), its least solution by `PricedGrammars.TreeSystem.treeTotal_eq_iSup_iterate`.
    """
    beta = common.real(beta, "the order beta")
    g = priced.grammar
    gradings = _grading(g, grading)
    return abscissa(g, beta * common.log_output(priced), gradings, common.start_index(g, start))


@dataclass(frozen=True)
class EquipartitionInterval:
    """The interval of II.29(d) read from outside: `lower ≤ −𝒫′_+(1)` and `−𝒫′_−(1) ≤ upper`, certified.

    - `lower`, `upper`: the returned interval, which contains `[−𝒫′_+(1), −𝒫′_−(1)]`, so the surprisal per
      node concentrates in `[lower − ε, upper + ε]` along the sizes II.29(d) names;
    - `left_slope_lower`: a certified lower bound on `𝒫′_−(1)` (the best left chord), `= −upper`;
    - `right_slope_upper`: a certified upper bound on `𝒫′_+(1)` (the best right chord), `= −lower`;
    - `pressure_at_one`: the certified bracket of `𝒫(1) = −r` the chords were read against;
    - `steps`: the chord widths `(h_left, h_right)` whose chords gave the ends.
    """

    lower: float
    upper: float
    left_slope_lower: float
    right_slope_upper: float
    pressure_at_one: tuple[float, float]
    steps: tuple[float, float]


def equipartition_interval(priced: Any, start: str | None = None,
                           steps: tuple[float, ...] = EQUIPARTITION_STEPS) -> EquipartitionInterval:
    """II.29(d): an interval certified to contain `[−𝒫′_+(1), −𝒫′_−(1)]`, read from chords of the convex pressure.

    The node-graded pressure `𝒫` (II.D8) is convex (II.15(a)), so for every `h > 0` the left chord
    `(𝒫(1) − 𝒫(1−h))/h` is at most `𝒫′_−(1)` and the right chord `(𝒫(1+h) − 𝒫(1))/h` at least `𝒫′_+(1)`. Each
    chord is read on the certified brackets of the pressure of the exact pricing output (`abscissa_bracket`, moved
    outward by the row bounds of II.34(c); the differences and quotients rounded outward), the best over `steps`.
    Each step costs two pressures, each some twenty nonlinear solves: the seven default steps take a minute or two
    on a grammar of 400 rules, and fewer steps, such as `steps=(1e-2, 1e-4)`, are as certified and less tight. Refused when no
    cyclic component is reachable from `start` (then `Der(s)` is finite and II.29(d) has no hypothesis to
    meet); `Undecided` when a pressure bracket has an end the floats did not certify.

    Lean: the slopes and the concentration are II.29(d), `PricedGrammars.Book.ChapterII.equipartition_interval_leftDeriv_rightDeriv`
    (`PricedGrammars.Skeleton.leftDeriv_le_rightDeriv_realPressure_one`,
    `PricedGrammars.SizeEquipartition.exists_occupiedClasses_tendsto_cond_codeLength_mem_Icc`).
    """
    g = priced.grammar
    s = common.start_index(g, start)
    if not common.cyclic_components(g, common.reach(g, s)):
        raise Refused(f"no cyclic component is reachable from {g.rules[s]!r}: finitely many derivations, so no "
                      "size grows and II.29(d) has nothing to read")
    p_lo, p_hi, best_left, best_right, h_left, h_right = _chords(g, _LogRows.of_pricing(priced), s, 1.0, steps)
    return EquipartitionInterval(lower=-best_right, upper=-best_left, left_slope_lower=best_left,
                                 right_slope_upper=best_right, pressure_at_one=(p_lo, p_hi),
                                 steps=(h_left, h_right))


@dataclass(frozen=True, eq=False)
class _LogRows:
    """The rows of a law in logarithms, `log`, with `slack`: how far each may be from the logarithm of the exact row."""

    log: np.ndarray
    slack: np.ndarray

    @classmethod
    def of_pricing(cls, priced: Any) -> "_LogRows":
        """A pricing's rows, within its row bounds (II.34(c)): what is read from them holds for the exact output."""
        log_P = common.log_output(priced)
        lo, hi = common.log_row_bounds(priced)
        return cls(log_P, up(np.maximum(hi - log_P, log_P - lo)))

    @classmethod
    def of_law(cls, log_law: np.ndarray) -> "_LogRows":
        """The logarithms of a law's own rows: each is off by its rounding."""
        return cls(log_law, 2 * U * np.abs(log_law))

    @property
    def lower(self) -> np.ndarray:
        """At most the logarithm of every exact row."""
        return down(self.log - self.slack)


def _pressure_bracket(g: Grammar, rows: _LogRows, beta: float, s: int) -> ConvergenceBracket:
    """The node-graded pressure `𝒫(β)` from rule `s` bracketed for the exact rows. `𝒫` is nondecreasing in every
    coefficient `β ln P`, and a constant added to all of them is added to it (every derivation of `n` nodes gains `n`
    times the constant): so the abscissa at the float coefficients, bracketed on certified verdicts, is moved
    outward by the farthest any of them is from the exact one."""
    found = abscissa_bracket(g, beta * rows.log, np.ones(len(g.productions)), s)
    if beta == 0.0 or math.isinf(found.hi):  # the coefficients are exact, or there is no cycle to read
        return found
    used = common.reach(g, s)[g.prod_rule]
    margin = float(np.max(up(abs(beta) * (rows.slack + 2 * U * np.abs(rows.log)))[used]))
    return ConvergenceBracket(float(down(found.lo - margin)), float(up(found.hi + margin)),
                              found.lo_certified, found.hi_certified)


def _certified_pressure(g: Grammar, rows: _LogRows, beta: float, s: int) -> tuple[float, float]:
    """The two ends of `_pressure_bracket`; `Undecided` when one is not certified."""
    found = _pressure_bracket(g, rows, beta, s)
    if not (found.lo_certified and found.hi_certified):
        raise Undecided(f"the pressure at order {beta!r} has an end the floats did not certify")
    return float(found.lo), float(found.hi)


def _chords(g: Grammar, rows: _LogRows, s: int, beta: float,
            steps: tuple[float, ...]) -> tuple[float, float, float, float, float, float]:
    """`(𝒫_lo(β), 𝒫_hi(β), left, right, h_left, h_right)`: the best certified chords of the convex pressure at `β`
    over the widths `steps` — `left ≤ 𝒫′_−(β)` and `right ≥ 𝒫′_+(β)` — each read on the certified brackets,
    differences and quotients rounded outward."""
    widths = common.reals(steps, "steps")
    if widths.ndim != 1 or not widths.size or not np.all(np.isfinite(widths) & (widths > 0)):
        raise InvalidArgument(f"steps: the chords' widths, a nonempty sequence of finite positive numbers, got {steps!r}")
    if np.any((beta - widths == beta) | (beta + widths == beta)):
        raise InvalidArgument(f"steps: every width must move the order {beta!r} in floating point, got {steps!r}")
    p_lo, p_hi = _certified_pressure(g, rows, beta, s)
    best_left, best_right = -math.inf, math.inf
    h_left = h_right = math.nan
    for h in widths.tolist():
        b_left, b_right = beta - h, beta + h
        w_left, w_right = beta - b_left, b_right - beta  # the chord widths the orders really have
        _, left_hi = _certified_pressure(g, rows, b_left, s)
        _, right_hi = _certified_pressure(g, rows, b_right, s)
        left = float(down(down(p_lo - left_hi) / w_left))      # ≤ (𝒫(β) − 𝒫(β−h))/h ≤ 𝒫′_−(β)
        right = float(up(up(right_hi - p_lo) / w_right))       # ≥ (𝒫(β+h) − 𝒫(β))/h ≥ 𝒫′_+(β)
        if left > best_left:
            best_left, h_left = left, w_left
        if right < best_right:
            best_right, h_right = right, w_right
    return p_lo, p_hi, best_left, best_right, h_left, h_right


def abscissa(grammar: Grammar, log_coef: np.ndarray, grading: np.ndarray, start: int) -> float:
    """`inf{z : x_z(s) < ∞}`, `x_z` the least solution at `ln a_p = log_coef(p) − z B(p)`.

    `abscissa_bracket(...).value`: `−inf` when no cyclic component is reachable from `start` (every sum
    is finite); exactly `0` at order 0 (`log_coef ≡ 0`) when every reachable cyclic component is
    rigid (II.16(b), II.37(c)).
    """
    return abscissa_bracket(grammar, log_coef, grading, start).value


def abscissa_bracket(grammar: Grammar, log_coef: np.ndarray, grading: np.ndarray, start: int) -> ConvergenceBracket:
    """The abscissa of convergence `inf{z : x_z(s) < ∞}` as a certified bracket (a
    certificate checked under outward rounding).

    Doubling to a bracket, then `_located` on the CERTIFIED verdict finite/infinite of `x_z(s)`
    (`systems.certified_least_solution`: a checked supersolution above the abscissa, a checked growth
    vector below it), monotone in `z`. `hi` is a point where the sum is certified finite, `lo` one where it
    is certified infinite; a probe the floats cannot decide is never read as either
    (`certify.bisect_convergence`). The ends of the trivial cases are exact.
    """
    reachable = common.reach(grammar, start)
    components = common.cyclic_components(grammar, reachable)
    if not components:
        return ConvergenceBracket(-math.inf, -math.inf, True, True)
    if not np.any(log_coef) and _all_rigid(grammar, reachable):
        return ConvergenceBracket(0.0, 0.0, True, True)  # a polynomial counting sequence: the abscissa is zero, not a bisection's last digit

    def finite(z: float) -> bool:
        return bool(np.isfinite(log_least_solution(grammar, log_coef - z * grading)[start]))

    hi = 1.0
    for _ in range(MAX_DOUBLINGS):
        if decided(finite, hi):
            break
        hi = 2 * hi + 1
    else:
        raise SolveFailed("no order of convergence found for the counting sequence (doubling exhausted)")
    lo = hi - 1.0
    for _ in range(MAX_DOUBLINGS):
        if decided(finite, lo) is False:
            break
        lo = hi - 2 * (hi - lo)
    else:
        raise SolveFailed("the counting sequence converges at every order found (doubling exhausted)")
    return _located(grammar, lambda z: log_coef - z * grading, start, lo, hi, True, True)


def _located(grammar: Grammar, coefficients: Callable[[float], np.ndarray], start: int, lo: float, hi: float,
             lo_certified: bool = False, hi_certified: bool = False) -> ConvergenceBracket:
    """The boundary `t*` in `[lo, hi]` between divergence (below) and convergence (above) of the least solution at
    `start` with `ln a_p = coefficients(t)(p)`, as a certified bracket within `TOLERANCE`.

    `bisect_convergence` on the certified verdicts, begun on a bracket that a few secant steps have closed in: as
    `t` falls to `t*` the radius `ρ` of the Jacobian at the solution, which the certified solve reports, rises to
    one on some cyclic component, and `(1 − ρ)²` (`1 − ρ` on a component whose productions hold at most one
    reference to it) falls to zero nearly linearly in `t`. The secant only chooses where to look: every certified
    end of the bracket is a point whose own verdict is certified, and a point between two undecided ones is read
    as undecided."""
    components = common.cyclic_pieces(grammar, common.reach(grammar, start))
    powers = [(piece.rules, 2 if np.asarray(piece.inside.sum(axis=1)).max() > 1 else 1) for piece in components]
    band = [math.inf, -math.inf]  # the least and the greatest undecided point met
    gaps: dict[float, float] = {}  # at the points met on the finite side, how far the radius is from one

    def finite(t: float) -> bool:
        if band[0] <= t <= band[1]:
            raise Undecided("the point lies between two the floats could not decide")
        try:
            solution = certified_least_solution(grammar, coefficients(t), targets=[start])
        except Undecided:
            band[:] = min(band[0], t), max(band[1], t)
            raise
        if not np.isfinite(solution.log[start]):
            return False
        gaps[t] = min(float(1.0 - np.max(solution.radius[rules])) ** power for rules, power in powers)
        return True

    def narrow(a: float, b: float) -> bool:
        return b - a <= TOLERANCE * max(1.0, abs(b))

    probe, reach = hi, 1 / 32  # the next point sits this part of the way from the secant's root to `hi`
    for _ in range(CLOSING_STEPS):
        if (verdict := decided(finite, probe)) is None:
            break
        if verdict:
            hi, hi_certified, reach = probe, True, 1 / 32
        else:
            lo, lo_certified, reach = probe, True, min(8 * reach, 1 / 2)
        near = sorted(gaps)[:2]
        if not near:
            break
        if len(near) < 2:
            probe = hi - (hi - lo) / 1024
            continue
        root = near[0] - gaps[near[0]] * (near[1] - near[0]) / (gaps[near[1]] - gaps[near[0]] or math.inf)
        resolution = TOLERANCE * max(1.0, abs(hi))
        if hi - max(root, lo) <= 4 * resolution:
            break
        probe = max(root, lo) + max((hi - max(root, lo)) * reach, resolution)
    below = 2 * TOLERANCE * max(1.0, abs(hi))
    while (probe := min(hi, band[0]) - below) > lo:  # the finite side has arrived: look just below it
        if (verdict := decided(finite, probe)) is False:
            lo, lo_certified = probe, True
        elif verdict:
            hi, hi_certified = probe, True
        below *= 4
    return bisect_convergence(finite, lo, hi, narrow, BISECTION_STEPS, lo_certified, hi_certified)


def discovery_exponent(priced: Any, start: str | None = None) -> float:
    """`β* = inf{β ≥ 0 : Y_β(s) < ∞}`, the root of the pressure where the counting sequence grows (II.D8, II.15(d)).

    The exponent with which the number of distinct derivations among `N` draws grows, `N^{β* + o(1)}`
    (II.19(b), G15). The value returned is the lower end of a certified bracket of width at most
    `TOLERANCE`, read at II.34(c)'s lower rows: `Y_β(s)` is certified infinite there for the exact pricing output.
    `0` when no cyclic component is reachable (finitely many derivations) and when every reachable cyclic component is
    rigid (the counting sequence grows polynomially, II.16(b)).

    Lean: `Y_β` is `PricedGrammars.TreeSystem.poweredSum_eq_treeTotal`; past the bracket it is infinite
    below `β*` (`PricedGrammars.Skeleton.poweredSum_eq_top_of_lt_discoveryExponent`).
    """
    g = priced.grammar
    s = common.start_index(g, start)
    reachable = common.reach(g, s)
    components = common.cyclic_components(g, reachable)
    if not components or _all_rigid(g, reachable):
        return 0.0
    low = _LogRows.of_pricing(priced).lower  # infinite at the lower rows, so infinite at the exact ones
    found = _located(g, lambda beta: beta * low, s, 0.0, 1.0)
    # the certified-infinite end: `Y_β(s) = ∞` there, so it is at most `β*` and every β at or below it
    # is certified to have no escort (the bracket is within `TOLERANCE`)
    return found.lo if found.lo_certified else found.value


def divergence_criterion(priced: Any, start: str | None = None) -> DivergenceCriterion:
    """G16: `β_C` with `ρ(M_β|C) = 1` per reachable cyclic component, and `β* ≥ max_C β_C` (II.23).

    A component whose powered matrix still has radius at least one at order `β` forces the discovery exponent to
    be at least `β`. Lean: the powered matrix is `PricedGrammars.TreeSystem.treeJacobian_one_rpow`; radius
    at least one makes the powered sum infinite
    (`PricedGrammars.PoweredDivergence.poweredSum_eq_top_of_one_le_componentRadius`).
    """
    g = priced.grammar
    s = common.start_index(g, start)
    low = _LogRows.of_pricing(priced).lower  # a radius at least one there is at least one at the exact rows
    orders = {}
    for piece in common.cyclic_pieces(g, common.reach(g, s)):

        def excess(beta: float) -> bool:  # ρ(M_β|C) ≥ 1, certified (`below_one`), no eigenvalue
            return not below_one(by_rule_local(piece, down(down(np.exp(down(beta * low[piece.prods]))))))

        order = 0.0
        if decided(excess, 0.0) is not False:  # β_C is where `excess` turns false: bisect on its negation
            order = bisect_convergence(lambda b: not excess(b), 0.0, 1.0, lambda a, b: b - a <= TOLERANCE).lo
        orders[common.component_key(g, piece.rules)] = order
    return DivergenceCriterion(orders, max(orders.values(), default=0.0))


def by_rule_local(piece, values: np.ndarray) -> sp.csr_matrix:
    """`M(R, S) = Σ_{p∈R} values(p) c_p(S)` on one component's own rules (`values` over its productions)."""
    agg = sp.csr_matrix((values, (piece.rule_of, np.arange(len(values)))),
                        shape=(len(piece.rules), len(values)))
    return (agg @ piece.inside).tocsr()


def _grading(grammar: Grammar, grading: Any) -> np.ndarray:
    """The grading charge `B` per production: `"node"` is `B ≡ 1`, `None` the step charge, else a data charge."""
    if isinstance(grading, str) and grading == "node":
        return np.ones(len(grammar.productions))
    return charges.require_data(
        grading, grammar, "the graded counting sequence", remedy="a grading charge must be a data charge (family or fixed values)"
    ).values


def _all_rigid(grammar: Grammar, reachable: np.ndarray) -> bool:
    """II.D9 at every reachable cyclic component: linear, one stay per rule, and one derivation from
    every outside rule a stay references (the derivation counts solved once, when first needed)."""
    for piece in common.cyclic_pieces(grammar, reachable):
        inside = np.asarray(piece.inside.sum(axis=1)).ravel()
        if inside.max() > 1:
            return False
        stays = inside > 0
        if np.any(np.bincount(piece.rule_of[stays], minlength=len(piece.rules)) != 1):
            return False
        outside = np.unique(piece.outside[np.flatnonzero(stays)].indices)
        if not len(outside):
            continue
        # #Der(R) of the outside rules: infinite exactly when R reaches a cycle (combinatorial), else
        # the finite sum, solved on their (acyclic) reach only
        if np.any(np.isinf(longest_per_rule(grammar)[outside])):
            return False
        log_counts = log_least_solution(grammar, np.zeros(len(grammar.productions)), targets=outside)
        if not np.all(log_counts[outside] < np.log(1.5)):
            return False
    return True


# ---------------------------------------------------- the component pressures and the dominant components (II.D12)


def component_pressures(priced: Any, beta: float, start: str | None = None) -> dict[tuple[str, ...], tuple[float, float]]:
    """`𝒫_C(β)`, the component pressure, per cyclic component reachable from `start`, as a certified bracket
    (II.D12; II.22(a)).

    `𝒫_C(β) = lim sup_n n^{-1} ln S^R_n(β)` read from a rule `R` of `C` — the same at every rule of `C`
    (II.22(a)) — so it is the node-graded pressure from that rule (`pressure`), bracketed on certified verdicts
    for the exact pricing output (the row bounds of II.34(c)). II.22(a): the pressure from `start` is the largest of them
    (`dominant_component`). `Undecided` when an end is not certified. Hands back nothing (a measurement).
    """
    beta = common.real(beta, "the order beta")
    g = priced.grammar
    s = common.start_index(g, start)
    comps = common.cyclic_components(g, common.reach(g, s))
    rows = _LogRows.of_pricing(priced) if comps else None
    return {common.component_key(g, comp): _certified_pressure(g, rows, beta, int(comp[0])) for comp in comps}


@dataclass(frozen=True)
class DominantComponents:
    """The dominant components at an order (II.D12; II.22(a), (b)).

    - `pressure`: the certified bracket of `𝒫(β)` from the start (`(−inf, −inf)` with no cyclic component);
    - `pressures`: each reachable cyclic component's `𝒫_C(β)` bracket (`component_pressures`);
    - `dominant`: the components whose bracket reaches the top one — `𝒫_C(β) = 𝒫(β)` is an equality of reals,
      so a component is left out only when its pressure is CERTIFIED below `𝒫(β)`;
    - `lowest`: the dominant components below which, in the condensation, no dominant component lies.
    """

    order: float
    pressure: tuple[float, float]
    pressures: Mapping[tuple[str, ...], tuple[float, float]]
    dominant: tuple[tuple[str, ...], ...]
    lowest: tuple[tuple[str, ...], ...]


def dominant_component(priced: Any, beta: float, start: str | None = None) -> DominantComponents:
    """The dominant and the lowest dominant components at the order `β` from `start` (II.D12; II.22(a), (b)).

    A reachable cyclic `C` is dominant when `𝒫_C(β) = 𝒫(β)`, and II.22(a) says one is (the pressure is the largest
    component pressure); II.22(b) reads the size strata along the occupied residues of a lowest dominant one. Every
    pressure is a certified bracket, so `dominant` keeps each component not certified below the top (see
    `DominantComponents`); on a tie the floats cannot split, more than one is listed. Hands back nothing.
    """
    beta = common.real(beta, "the order beta")
    g = priced.grammar
    s = common.start_index(g, start)
    comps = common.cyclic_components(g, common.reach(g, s))
    if not comps:
        return DominantComponents(beta, (-math.inf, -math.inf), {}, (), ())
    rows = _LogRows.of_pricing(priced)
    brackets = {comp: _certified_pressure(g, rows, beta, int(comp[0])) for comp in comps}
    top_lo = max(b[0] for b in brackets.values())
    top_hi = max(b[1] for b in brackets.values())
    dominant = [comp for comp in comps if brackets[comp][1] >= top_lo]
    lowest = [C for C in dominant
              if not any(D != C and common.reach(g, int(C[0]))[int(D[0])] for D in dominant)]
    return DominantComponents(beta, (top_lo, top_hi), {common.component_key(g, c): brackets[c] for c in comps},
                              tuple(common.component_key(g, c) for c in dominant), tuple(common.component_key(g, c) for c in lowest))


# ----------------------------------------------------------------------------------- the entropy h(β) (II.20)


@dataclass(frozen=True)
class LegendreEntropyInterval:
    """II.20's entropy `h(β)`, minus the Legendre transform of the pressure, at an order, enclosed from chords (II.20(a), (b)).

    - `lower ≤ h_+(β) ≤ h_−(β) ≤ upper`, `h_±(β) = 𝒫(β) − β 𝒫′_±(β)`: where `𝒫′(β)` exists both are `h(β)`; at
      `β = 1`, `h_−(1)` is II.D8's `h_−`;
    - `pressure`: the certified bracket of `𝒫(β)`; `left_slope_lower ≤ 𝒫′_−(β)`, `right_slope_upper ≥ 𝒫′_+(β)`;
    - `exponent_floor`: at `β = 1` when `b > 0` is certified, the lower bound `1 − r/λ(1) ≤ β*` of II.20(b) read
      at the certified ends (`λ(1) = −𝒫′_−(1) ≥ −right_slope_upper`, `r = −𝒫(1)`); None otherwise.
    """

    order: float
    lower: float
    upper: float
    pressure: tuple[float, float]
    left_slope_lower: float
    right_slope_upper: float
    exponent_floor: float | None


def legendre_entropy_interval(priced: Any, beta: float = 1.0, start: str | None = None,
                           steps: tuple[float, ...] = EQUIPARTITION_STEPS) -> LegendreEntropyInterval:
    """An interval certified to contain `h_±(β) = 𝒫(β) − β𝒫′_±(β)`, the entropy `h`, minus the Legendre transform of the pressure (II.D8, II.20).

    `𝒫` is convex, so every left chord lies below `𝒫′_−(β)` and every right chord above `𝒫′_+(β)`; with
    `β ≥ 0`, `𝒫_lo(β) − β·right ≤ h_+(β) ≤ h_−(β) ≤ 𝒫_hi(β) − β·left`, each end rounded outward. II.20(a):
    where `𝒫′` exists `h(β) ∈ [0, b]`; II.20(b), when `b > 0`: `β* ≥ 1 − r/λ(1)`, returned as `exponent_floor`
    at `β = 1`. W-II.20 is the witness that `h(1) = 0` can hold with `b > 0` (`PricedGrammars.Book.ChapterII.witness_tiedBranchGrammar_tangentIntercept_eq_zero`). The ends
    approach `h_±` as the chords shrink (the pressure's curvature times the last width). Refused when no cyclic
    component is reachable (`𝒫 = −∞`); `Undecided` when a pressure end is not certified. The ends hold for the exact
    pricing output, and cost what `equipartition_interval`'s do, `steps` included. Hands back nothing.
    """
    beta = common.real(beta, "the order beta")
    if not beta >= 0:
        raise InvalidArgument(f"the entropy h is read at a finite order beta >= 0, got {beta!r}")
    g = priced.grammar
    s = common.start_index(g, start)
    if not common.cyclic_components(g, common.reach(g, s)):
        raise Refused(f"no cyclic component is reachable from {g.rules[s]!r}: the pressure is -inf")
    rows = _LogRows.of_pricing(priced)
    if beta == 0.0:
        p_lo, p_hi = _certified_pressure(g, rows, 0.0, s)
        left, right = -math.inf, math.inf
        lower, upper = p_lo, p_hi
    else:
        p_lo, p_hi, left, right, _, _ = _chords(g, rows, s, beta, steps)
        lower = float(down(p_lo - float(up(beta * right))))
        upper = float(up(p_hi - float(down(beta * left))))
    floor = None
    if beta == 1.0:
        b = _certified_pressure(g, rows, 0.0, s)
        lam = -right  # λ(1) = −𝒫′_−(1) ≥ −𝒫′_+(1) ≥ −right
        r_hi = -p_lo
        if b[0] > 0 and lam > 0 and r_hi >= 0:
            floor = max(0.0, float(down(1.0 - float(up(r_hi / lam)))))
    return LegendreEntropyInterval(beta, lower, upper, (p_lo, p_hi), left, right, floor)


# ================================================================================================
# The pressure objects at a proper law (II.D8's last paragraph; II.59).

LAW_ROW_TOLERANCE = 1e-9  # a row of a proper law sums to one within this


@dataclass(frozen=True, eq=False)
class LawSupport:
    """The derivations of positive probability under a proper law `Q` from a start, as a grammar (II.D8 at `Q`).

    - `grammar`: the productions with `Q(p|R) > 0` whose children each hold a derivation of positive probability,
      rooted at `start` (unreached rules pruned); None when no derivation from `start` has positive probability;
    - `kept`: the position, in the input grammar, of each production of `grammar`;
    - `log_law`: `ln Q(p|R)` on `grammar`'s productions (finite);
    - `start`: the rule the objects are read from.

    At every order `β ≠ 0` the stratum sums `S^{Q,s}_n(β)` see only these derivations (`0^β = 0` for `β > 0`);
    at `β = 0` (`0^0 = 1`, the counting sequence) they count every derivation of the input grammar.
    """

    grammar: Grammar | None
    kept: np.ndarray
    log_law: np.ndarray
    start: str


def _proper_law(grammar: Grammar, law: Any) -> np.ndarray:
    """A proper law as one value per production: rows nonnegative and finite, each summing to one."""
    Q = common.given_law(grammar, law)
    if not np.all(np.isfinite(Q)) or np.any(Q < 0):
        raise InvalidArgument("law: every row entry must be finite and >= 0 (a proper law, II.D8)")
    sums = np.bincount(grammar.prod_rule, Q, minlength=len(grammar.rules))
    if np.max(np.abs(sums - 1.0), initial=0.0) > LAW_ROW_TOLERANCE:
        raise InvalidArgument(f"law: every row must sum to one (a proper law, II.D8), got row sums {sums}")
    return Q


def law_support(grammar: Grammar, law: Any, start: str | None = None) -> LawSupport:
    """The derivations of positive probability under the proper law `law` from `start` (`LawSupport`). A reading."""
    from .. import graph  # below this module

    Q = _proper_law(grammar, law)
    s = common.start_index(grammar, start)
    name = grammar.rules[s]
    n_rules, rule_of, C = len(grammar.rules), grammar.prod_rule, grammar.C_sparse
    positive = Q > 0
    keep = np.flatnonzero(positive)
    live = graph.productivity(C[keep], rule_of[keep], n_rules)[0] >= 0  # a derivation of positive probability
    if not live[s]:
        return LawSupport(None, np.zeros(0, dtype=int), np.zeros(0), name)
    children_live = np.asarray(C @ (~live).astype(float)).ravel() == 0
    kept_mask = positive & children_live
    rules: dict[str, list[Any]] = {r: [] for r in grammar.rules}
    origin: dict[tuple[str, int], int] = {}
    for pos, p in enumerate(grammar.productions):
        if kept_mask[pos]:
            origin[(p.rule, len(rules[p.rule]))] = pos
            rules[p.rule].append((p.body, {"cost": p.cost, "label": p.label}))
    G = Grammar({r: alts for r, alts in rules.items() if alts}, start=name)
    kept = np.array([origin[p.key] for p in G.productions], dtype=int)
    return LawSupport(G, kept, np.log(Q[kept]), name)


def _law_reading(grammar: Grammar, law: Any, beta: float, start: str | None) -> tuple[Grammar, np.ndarray, int] | None:
    """`(grammar, ln Q, start index)` of the stratum sums at order `β`, or None when they vanish
    at every size (no derivation of positive probability, `β > 0`)."""
    Q = _proper_law(grammar, law)
    if beta == 0.0:  # `0^0 = 1`: the counting sequence of the input grammar, whatever the law
        return grammar, np.zeros(len(grammar.productions)), common.start_index(grammar, start)
    if beta < 0 and np.any(Q[common.reach(grammar, common.start_index(grammar, start))[grammar.prod_rule]] == 0):
        raise InvalidArgument("a law with a zero row entry the start reaches is read at orders beta >= 0 only "
                              "(0^beta is infinite at beta < 0)")
    support = law_support(grammar, Q, start)
    if support.grammar is None:
        return None
    return support.grammar, support.log_law, support.grammar.start_index


def law_pressure_bracket(grammar: Grammar, law: Any, beta: float, start: str | None = None) -> ConvergenceBracket:
    """`𝒫_Q(β)` at a proper law `Q` (II.D8's last paragraph), as a certified bracket: the node-graded pressure of the
    stratum sums `S^{Q,s}_n(β) = Σ_{|τ|=n} Q(τ)^β` over the finite derivations from `start`.

    The abscissa of convergence of the least solution at `β ln Q(p|R) − z` (`abscissa_bracket`), `Q` the rows as they
    are given and every logarithm's rounding counted, on the derivations
    of positive probability (`law_support`) at `β ≠ 0` and on every derivation at `β = 0` (`𝒫_Q(0) = b`, the
    growth rate of the counting sequence, whatever
    the law). `−inf` (both ends) when the strata vanish or `Der(s)` is finite. At a
    pricing output it is `pressure(priced, β)`'s bracket. A critical law (`ρ(M_Q) = 1`) has `𝒫_Q(1) = 0`, a
    supercritical one `𝒫_Q(β) = 𝒫_{Q_fin}(β)` (II.59(a), (d)). A reading: the law is read, nothing is installed.
    """
    beta = common.real(beta, "the order beta")
    read = _law_reading(grammar, law, beta, start)
    if read is None:
        return ConvergenceBracket(-math.inf, -math.inf, True, True)
    g, log_law, s = read
    return _pressure_bracket(g, _LogRows.of_law(log_law), beta, s)


def law_pressure(grammar: Grammar, law: Any, beta: float, start: str | None = None) -> float:
    """`𝒫_Q(β)` at a proper law `Q` (II.D8's last paragraph): the midpoint of `law_pressure_bracket`. A reading."""
    return law_pressure_bracket(grammar, law, beta, start).value


def law_discovery_exponent(grammar: Grammar, law: Any, start: str | None = None) -> float:
    """`β*_Q = inf{β ≥ 0 : Y_β(s) < ∞}`, `Y_β(s) = Σ_τ Q(τ)^β` over the finite derivations from `start`, at a proper
    law `Q` (II.D8's last paragraph).

    `0` when `Y_0(s)` (the number of derivations of the input grammar) is finite, when no derivation has positive
    probability, and when every cyclic component of the derivations of positive probability is rigid (II.D9:
    polynomially many derivations of each size, each of exponentially falling probability, so `Y_β < ∞` at every
    `β > 0`). Otherwise the lower end of a certified bracket of width at most `TOLERANCE` on `[0, 1]`
    (`Y_β(s)` certified infinite there; `Y_1(s) = q_s ≤ 1` is finite). A critical law has `β*_Q = 1` (II.59(a)); a
    supercritical law has its conditioned law's (II.59(d)). At a pricing output it is `discovery_exponent`.
    A reading: nothing is installed.
    """
    Q = _proper_law(grammar, law)
    s = common.start_index(grammar, start)
    if not common.cyclic_components(grammar, common.reach(grammar, s)):
        return 0.0
    support = law_support(grammar, Q, start)
    G = support.grammar
    if G is None:
        return 0.0
    reachable = common.reach(G, G.start_index)
    if not common.cyclic_components(G, reachable) or _all_rigid(G, reachable):
        return 0.0
    low = _LogRows.of_law(support.log_law).lower
    found = _located(G, lambda beta: beta * low, G.start_index, 0.0, 1.0)
    return found.lo if found.lo_certified else found.value


def law_left_intercept(grammar: Grammar, law: Any, start: str | None = None,
                       steps: tuple[float, ...] = EQUIPARTITION_STEPS) -> LegendreEntropyInterval:
    """An interval certified to contain `h_−(Q) = 𝒫_Q(1) − 𝒫′_{Q,−}(1)` at a proper law `Q` (II.D8's last
    paragraph): `legendre_entropy_interval`'s chords at order one, read on `law_pressure_bracket`'s pressure.

    `lower ≤ h_+(1) ≤ h_−(Q) ≤ upper`, the ends rounded outward; `exponent_floor` is None (II.20(b)'s floor is read
    at pricing outputs only). II.59(a): a strictly positive critical law has `h_−(Q) > 0`; (c)(ii): W-II.20 has
    `h_− = 0`. Refused when no derivation of positive probability lies in a cyclic component (`𝒫_Q = −∞`);
    `Undecided` when a pressure end is not certified. A reading: nothing is installed.
    """
    Q = _proper_law(grammar, law)
    support = law_support(grammar, Q, start)
    G = support.grammar
    if G is None or not common.cyclic_components(G, common.reach(G, G.start_index)):
        raise Refused(f"no cyclic component carries a derivation of positive probability from {support.start!r}: "
                      "the pressure of the law is -inf")
    p_lo, p_hi, left, right, _, _ = _chords(G, _LogRows.of_law(support.log_law), G.start_index, 1.0, steps)
    lower = float(down(p_lo - right))
    upper = float(up(p_hi - left))
    return LegendreEntropyInterval(1.0, lower, upper, (p_lo, p_hi), left, right, None)


# ================================================================================================
# The critical order over every real order (II.D7).


def critical_order(priced: Any, start: str | None = None) -> float:
    """The critical order `k_c(s) = inf{k ∈ ℝ : Y_k(s) < ∞}` of the powered sums `Y_k(s) = Σ_τ P(τ)^k`, read over
    every real `k` (II.D7), so `k_c ∈ [−∞, 1)`.

    - No cyclic component reachable from `s`: `Der(s)` is finite, every `Y_k(s)` is a finite sum, and
      `k_c = −∞` (negative orders included).
    - A cyclic component reachable: `Der(s)` is infinite, so `Y_0(s)` (the number of derivations) is infinite,
      and so is `Y_k(s) ≥ Y_0(s)` at every `k < 0` (each `P(τ) ≤ 1`); hence `k_c ≥ 0` and `k_c = β*`, the
      discovery exponent (`discovery_exponent`: the lower end of its certified bracket, `0` exactly when every
      reachable cyclic component is rigid, II.16(b)). `β* = max(0, k_c)` (II.D8) holds with equality here.

    A measurement of the pricing's law; nothing is installed.
    """
    g = priced.grammar
    s = common.start_index(g, start)
    if not common.cyclic_components(g, common.reach(g, s)):
        return -math.inf
    return discovery_exponent(priced, g.rules[s])
