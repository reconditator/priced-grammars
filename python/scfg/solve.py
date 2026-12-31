"""SOLVE: the fixed point `Γ̄` of the charged operator, component by component.

At shares `m` and a state `x ≥ 0` (I.D7):

    γ_x(p) = γ(p) + Σ_S c_p(S) x(S),        Φ(x)(R) = n_R / Σ_{p∈R} m_p / γ_x(p).

`Γ̄ = Φ(Γ̄)` is unique and positive on every admissible grammar (G1, I.10). The solve runs bottom-up
through the condensation (I.26, G11): on a component `C`, with `Γ̄` fixed below, the *priced-in system*
has the effective charge `γ_C(p) = γ(p) + Σ_{S below C} c_p(S) Γ̄(S)` (I.D14) and keeps only the
references into `C`.
- An acyclic component is one rule with no reference to itself: `Γ̄(R) = Φ(0)(R)`, in closed form.
- A cyclic component is solved in two phases.
  1. A *certified start* (I.11(c)): the componentwise minimum of the supersolutions at hand — the
     structural bound `B` of the priced-in system when it is finite (I.D9), and the warm start
     doubled until it is a supersolution. When neither is available the start is found by fair
     iteration from zero (I.10(c)), trying after each epoch the Newton step and the doubled state.
  2. Newton–policy steps from the start (III.D6), which from a supersolution decrease monotonically
     to `Γ̄` (III.9(c)) in a number of steps logarithmic in `B/Γ̄` (III.10(d)). Each step solves the
     linear system in `Γ̄`-scaled coordinates (`u = z/x`), whose matrix has row sums below one, and
     reads every entry of the tangent as a ratio of solved charges, so no square of a charge is
     formed and the solve is the same at every charge scale (G5) as long as the solved charges and
     their reciprocals are doubles; where they are not, `SolveFailed` says so. The stop test is two-sided: `max_R |x⁺(R) − x(R)| / x(R) ≤ rtol`, or the
     step stops shrinking once the residual is at the floating-point floor. No step is clamped: a
     coordinate that rounding leaves below `Γ̄` is corrected by the next step, which from any state
     with `ρ(D_x) < 1` lands on a supersolution (III.9(f)).
- Every solved component, and the assembled `Γ̄`, is then *verified*: the relative residual
  `max_R |Φ(Γ̄)(R) − Γ̄(R)| / Γ̄(R)` must be at most `SOLVE_TOLERANCE`, else `SolveFailed` is raised.
  The solver never returns an unverified `Γ̄`.

At the charge of a family that reads the solution below (I.D4, I.26(b), IV.D6) and at any charge frozen from one, the solve is of the
*cut skeleton* `G_cut` (I.D14, II.D13): every reference across a component boundary is deleted, so a
component's system keeps only its references into itself, at its own charge, with nothing priced in
from below (`cut=True`). Then `Γ̄(p) = γ(p) + Σ_{S∈C(R)} c_p(S) Γ̄(S)` and the solved charge `Γ̄` is the expected charge
of the *piece* (II.27(a)); the cut law is read on the full grammar. A `ComponentCharge` is always
solved on the cut.

Certificates: `is_supersolution` (a point the operator maps below itself bounds `Γ̄`
from above, I.11(a)); `upper_bound_factor` (how much a near-supersolution must be scaled to be one,
by concavity, I.9(c)); `fair_iteration` and `stopping_rule` with the stopping rule at a tolerance
`ε ∈ (0, γ_min)` (I.D7, I.10(d)); `structural_bound` `B` (I.D9, I.2); `subcriticality_bound`
`1 − min_R d(R)/Γ̄(R)` (I.13(c)).

**The bracket (I.11).** Every solve also returns a CHECKED subsolution and supersolution,
`Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi` in exact arithmetic for the stored charge and shares — at a cut solve whose supplied
charge carries a certified band, for every charge in the band (`band_bracket`, III.18(d)) —
(`SolveResult.solved_charge_lo`, `solved_charge_hi`; at
a cut solve also in its anchored logs, `log_solved_charge_lo`, `log_solved_charge_hi`). Per component, bottom-up: the lower
system is priced in at `Γ̄^lo` below and the upper at `Γ̄^hi` below (I.D14; `Φ` is monotone in what is
priced in), each priced-in charge rounded outward. Above, `upper_bracket` scales the solved `Γ̄` by the
factor concavity certifies (I.9(c): `Φ(κy) ≤ κΦ(y) − (κ − 1)Φ(0)`) and a small margin;
below, `lower_bracket` scales it by `t ≤ 1` from `Φ(tΓ̄) ≥ tΦ(Γ̄) + (1 − t)Φ(0)` (I.9(c)), takes the
componentwise maximum with the climb's last iterate when that was used (a subsolution, I.10(c)),
and falls back to `Φ(0)` rounded down (always a subsolution, I.11(c)). Each end is accepted only
when the checked test holds under outward rounding (`operator.is_subsolution`,
`operator.is_checked_supersolution`; in logs `LogSystem.phi_bounds`). The checks of every component
together are the global check: on a component the global `Φ` IS the priced-in one at the values
below. `Γ̄^hi` is None when no checked supersolution was found (a component too close to critical for
the margins tried); `Γ̄^lo` always exists. The bracket is LAZY: the solve keeps what it needs per
component (the priced-in pieces, the climb's last iterates, the log systems) and computes all four ends
together, in the same bottom-up order and from the same inputs, on the first read of any of them (by
`certificate`, `bracket.row_bounds` or a caller), then caches them; a pricing nobody checks never pays
for it.

## Implements
G1 (I.10, I.11; the checked bracket, I.11(a), (b)), G5 (scale-free arithmetic, I.18),
G10 (Newton–policy from a supersolution, III.9, III.10(d)), G11 (I.26(a)); G36's warm start across a
share step, III.19(e), III.19(e)′ (`share_step`: the tangent margin `θ`, the first-order predictor and the
explicit radius `(θ/8)·√(a/(1 + a))`); the solve sensitivity `dΓ̄ = (I − J)^{-1}(∂_γΦ·dγ + ∂_mΦ·dm)`
(`sensitivity`, III.20, III.D15) and the rate constant `υ_min` (`rate_constant`, III.D8, III.6); the output law at
unnormalised shares read off a hand-built system (`output_at`, I.12(a), (b)); the hook of I.26(b) for
a family that reads the solution below (IV.D6): a `ComponentCharge` is asked for its charge on each component given the pricing strictly below it
(the rules the component reaches, outside it), and the assembled result is one solve of `G_cut`
(I.26(b)); `cut=True` solves `G_cut` at a fixed charge (the frozen charge of such a family, I.22).

## Scope
The solve is floating point; only the bracket `Γ̄^lo`, `Γ̄^hi` is checked under outward rounding (a-priori
error bounds, IEEE-754 round-to-nearest assumed, as in `certify`), and it is a bracket of the exact
fixed point for the STORED charge and shares, or, at a cut solve whose supplied charge carries a
certified band (`SolveResult.charge_band`; the Diversity family's IV.21 interval), of the fixed point at
the EXACT supplied charge: the stored-charge bracket moved by the band's reach (`band_bracket`; I.9(e),
I.18, III.18(d)). A supplied charge with no certified band is bracketed as stored. `is_supersolution` allows a relative slack of 1e-12, which
by itself bounds nothing; `upper_bound_factor` states what such a point does bound. The productivity
gate is decided structurally when the `Grammar` is built, so the solver never meets a non-productive
skeleton. Policy iteration is not separate: the Newton step and the policy step coincide (III.9(e)).
The module is the fixed point `Γ̄` (its iterations, the component-by-component solve, the cut solve and
the bounds they certify) read together; two pieces live beside it and are re-exported here:
`solve_bracket` (the checked ends of one system's bracket and the band's reach) and `solve_calculus`
(the share step, the sensitivity, the rate constant and the output law at unnormalised shares).
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from . import graph
from ._frozen import read_only, set_frozen
from .certify import U, down, mulvec_bounds, up
from .charge import ComponentCharge, PricingBelow, validated_logs
from .errors import InvalidArgument, SolveFailed
from .grammar import Grammar
from .linear import resolvent_solve  # noqa: F401  (re-exported: `solve.resolvent_solve`)
from .logsolve import LogSystem, solve_log
from .maps import refuse_nan
from .operator import (  # noqa: F401  (the operator and its tangent, re-exported: `solve.operator`, ...)
    System,
    _bound,
    concavity_factor,
    global_system,
    is_checked_supersolution,
    is_subsolution,
    is_supersolution,
    newton_step,
    operator,
    operator_bounds,
    residual,
    scaled_tangent,
    tangent,
    through,
    upper_bound_factor,
)
from .solve_bracket import (  # noqa: F401  (the checked bracket of one system, re-exported: `solve.band_bracket`, ...)
    LOOSE,
    MARGINS,
    REFINE,
    band_bracket,
    band_of,
    band_systems,
    log_lower_bracket,
    log_upper_bracket,
    lower_bracket,
    upper_bracket,
)
from .solve_calculus import (  # noqa: F401  (the readings at a solved fixed point, re-exported: `solve.share_step`, ...)
    OutputReading,
    ShareStep,
    output_at,
    rate_constant,
    sensitivity,
    share_step,
    tangent_margin,
)
from .systems import MAX_DOUBLINGS, Piece, pieces

SOLVE_TOLERANCE = 1e-10  # the largest relative residual a returned Γ̄ may have


class _Pending:
    """The marker of a bracket end not computed yet."""

    def __repr__(self) -> str:
        return "PENDING"

    def __reduce__(self) -> str:
        return "PENDING"  # one marker: a pickled or copied one is `PENDING` again


PENDING = _Pending()


class _LazyBracketEnd:
    """A `SolveResult` bracket field computed on first read (a data descriptor, so the frozen dataclass
    stores through it). Its class-level value, the dataclass default, is None; `PENDING` stored by the
    solve means "compute from `bracket_of` when read"."""

    NAMES = ("solved_charge_lo", "solved_charge_hi", "log_solved_charge_lo", "log_solved_charge_hi")

    def __set_name__(self, owner, name):
        self.slot = "_" + name

    def __get__(self, obj, owner=None):
        if obj is None:
            return None
        value = obj.__dict__.get(self.slot, None)
        if value is PENDING:
            obj._fill_bracket()
            value = obj.__dict__[self.slot]
        return value

    def __set__(self, obj, value):
        set_frozen(obj, **{self.slot: read_only(value) if isinstance(value, np.ndarray) else value})


@dataclass(frozen=True, eq=False)
class SolveResult:
    """The fixed point and how it was reached.

    `Γ̄` per rule; `charge` the charge actually used per production (assembled bottom-up for a
    component family); `epochs` fair-iteration epochs (III.D7: one synchronous pass `x ← Φ(x)` updates
    every rule once, so it is one epoch) and `newton_steps` Newton–policy steps, summed over
    components; `residual = max_R |Φ(Γ̄)(R) − Γ̄(R)| / Γ̄(R)`, at most `SOLVE_TOLERANCE`.
    A cut solve (`solve_cut`) also returns its anchored logarithms: per rule the component's scale
    `log_scale` and the rule's anchor `log_anchor` (relative to the scale), `log_solved_charge = ln Γ̄ −
    log_scale − log_anchor`; per production `log_charge = ln γ − log_scale`. `Γ̄` and `charge` are then the float
    views of the absolute values (0 where a value lies below the smallest double). None for a full solve.
    `Γ̄^lo ≤ Γ̄_true ≤ Γ̄^hi` is the checked bracket of the exact fixed point (I.11; see the module
    docstring); at a cut solve `log_solved_charge_lo`, `log_solved_charge_hi` hold it in the same anchored logs as `log_solved_charge` and
    `Γ̄^lo`, `Γ̄^hi` are float views. `Γ̄^hi` (and its log) is None when no checked supersolution was found.
    `charge_band` (a cut solve) is the certified interval of a SUPPLIED charge (`charge.ChargeBand`, in
    the frame of `log_charge`): when it is certified, the bracket is of the fixed point at the EXACT
    supplied charge — the lower end a checked subsolution at the band's lower charge, the upper end a
    checked supersolution at its upper charge (`Φ` is nondecreasing in the charge, I.9(e); III.18(d),
    IV.21(b)); otherwise (None, or uncertified) the bracket is of the stored charge.
    The four bracket fields are computed on first read and cached (`_LazyBracketEnd`); a value passed
    to the constructor (or to `dataclasses.replace`) is stored as given. Every array is read-only and
    the result's own. A pickled or copied result holds its bracket: it is computed first.
    """

    solved_charge: np.ndarray
    charge: np.ndarray
    epochs: int
    newton_steps: int
    residual: float
    log_solved_charge: np.ndarray | None = None
    log_charge: np.ndarray | None = None
    log_scale: np.ndarray | None = None
    log_anchor: np.ndarray | None = None
    charge_band: Any = None
    solved_charge_lo: np.ndarray | None = _LazyBracketEnd()
    solved_charge_hi: np.ndarray | None = _LazyBracketEnd()
    log_solved_charge_lo: np.ndarray | None = _LazyBracketEnd()
    log_solved_charge_hi: np.ndarray | None = _LazyBracketEnd()
    bracket_of: Callable[["SolveResult"], dict[str, Any]] | None = field(default=None, repr=False, compare=False)

    def __post_init__(self) -> None:
        for name, value in list(self.__dict__.items()):
            if isinstance(value, np.ndarray):
                set_frozen(self, **{name: read_only(value)})

    def __getstate__(self) -> dict[str, Any]:
        for name in _LazyBracketEnd.NAMES:
            getattr(self, name)
        return {**self.__dict__, "bracket_of": None}

    def __setstate__(self, state: dict[str, Any]) -> None:
        self.__dict__.update(state)
        self.__post_init__()

    def _fill_bracket(self) -> None:
        """Compute the bracket once (`bracket_of`, handed this result) and store every end still pending."""
        thunk = self.__dict__.get("bracket_of")
        found = thunk(self) if thunk is not None else {}
        for name in _LazyBracketEnd.NAMES:
            if self.__dict__.get("_" + name, PENDING) is PENDING:
                set_frozen(self, **{name: found.get(name)})  # through the descriptor
        set_frozen(self, bracket_of=None)


# -- iterations -----------------------------------------------------------------------------------

_quiet = np.errstate(over="ignore", divide="ignore", invalid="ignore")  # what overflows is refused by `_in_range`


def _in_range(x: np.ndarray) -> np.ndarray:
    """`x` when every value is a positive double; `SolveFailed` otherwise. A solved charge is positive and
    finite (I.10): a zero or an infinity is a value (or a reciprocal) past the range of a double."""
    if np.all(np.isfinite(x)) and np.all(x > 0):
        return x
    raise SolveFailed("the solved charges leave the range of a double: a solved charge, or the reciprocal of one, is "
                      f"above {np.finfo(float).max:.3g}. Divide every charge by one constant that brings them back: "
                      "the pricing output does not change (I.18)")


@_quiet
def fair_iteration(
    sys: System, x0: np.ndarray, eps: float, max_epochs: int = 1_000_000
) -> tuple[np.ndarray, int]:
    """Jacobi iteration `x ← Φ(x)` with the stopping rule of I.D7 at tolerance `eps`.

    Each epoch updates every rule (a fair schedule); the rule halts at the end of the first epoch in
    which no coordinate moves by more than `eps`. With `0 < eps < γ_min` (the least charge) it never
    falsely stops (I.10(d)); it certifies no distance to `Γ̄`. Returns `(x, epochs)`; raises
    `SolveFailed` if it does not halt within `max_epochs`, or when a value leaves the range of a double.
    """
    least = float(sys.gamma.min())
    if not 0 < eps < least:
        raise InvalidArgument(f"the stopping tolerance must lie in (0, γ_min) = (0, {least})")
    x = np.array(x0, dtype=float)
    for epoch in range(1, max_epochs + 1):
        new = _in_range(operator(sys, x))
        moved = float(np.max(np.abs(new - x)))
        x = new
        if moved <= eps:
            return x, epoch
    raise SolveFailed(f"fair iteration did not stop within {max_epochs} epochs")


def stopping_rule(sys: System, eps: float, max_epochs: int = 100_000) -> int | None:
    """The I.D7 stopping rule from zero at tolerance `eps ∈ (0, γ_min)`: the epoch at which it halts.

    Halting certifies that the skeleton is productive (I.10(d)); None means it did not halt within
    `max_epochs` or within the range of a double (which certifies nothing either way).
    """
    try:
        return fair_iteration(sys, np.zeros(sys.size), eps, max_epochs)[1]
    except SolveFailed:
        return None


def solve_system(
    sys: System,
    x0: np.ndarray | None = None,
    rtol: float = 1e-13,
    max_epochs: int = 1_000_000,
    max_newton: int = 5_000,
) -> tuple[np.ndarray, int, int]:
    """Solve one system: a certified start, then Newton–policy steps to `Γ̄`, then verification.

    Returns `(Γ̄, epochs, newton_steps)`; raises `SolveFailed` when the result's relative residual
    exceeds `SOLVE_TOLERANCE` or no start is found.
    """
    x, _, epochs, steps = _solve_with_floor(sys, x0, rtol, max_epochs, max_newton)
    return x, epochs, steps


@_quiet
def _solve_with_floor(
    sys: System, x0: np.ndarray | None, rtol: float = 1e-13, max_epochs: int = 1_000_000,
    max_newton: int = 5_000,
) -> tuple[np.ndarray, np.ndarray | None, int, int]:
    """`solve_system` that also hands on the climb's last iterate, a subsolution (None when the start
    came from the warm start or the bound): `(Γ̄, sub, epochs, newton_steps)`."""
    x, sub, epochs = start_bracket(sys, x0, max_epochs)
    x, steps = newton_descent(sys, x, rtol, max_newton)
    found = residual(sys, x)
    if not found <= SOLVE_TOLERANCE:
        raise SolveFailed(
            f"the solve reached relative residual {found:.3g}, above {SOLVE_TOLERANCE:g}", found
        )
    return x, sub, epochs, steps


def certified_start(
    sys: System, x0: np.ndarray | None = None, max_epochs: int = 1_000_000
) -> tuple[np.ndarray, int]:
    """A supersolution to start Newton from (I.11(c)), and the fair-iteration epochs spent finding it.

    The componentwise minimum of the warm start doubled into a supersolution and the structural
    bound `B` of the system (when finite); failing both, fair iteration from zero (`climb`).
    """
    x, _, epochs = start_bracket(sys, x0, max_epochs)
    return x, epochs


def start_bracket(
    sys: System, x0: np.ndarray | None = None, max_epochs: int = 1_000_000
) -> tuple[np.ndarray, np.ndarray | None, int]:
    """`certified_start` with the subsolution the climb leaves behind: `(supersolution, sub, epochs)`,
    `sub` None when no climb was needed (the subsolution of last resort is then `Φ(0)`, I.11(c))."""
    found = [y for y in (doubled(sys, x0), system_bound(sys)) if y is not None]
    if found:
        return np.minimum.reduce(found), None, 0
    return climb(sys, max_epochs)


def doubled(sys: System, x0: np.ndarray | None) -> np.ndarray | None:
    """`2^k x0` for the least `k ≥ 0` (at most `MAX_DOUBLINGS`) that is a supersolution, else None."""
    if x0 is None:
        return None
    y = np.asarray(x0, dtype=float)
    if not (np.all(np.isfinite(y)) and np.all(y > 0)):
        return None
    for _ in range(MAX_DOUBLINGS + 1):
        if is_supersolution(sys, y):
            return y
        y = 2 * y
    return None


def system_bound(sys: System) -> np.ndarray | None:
    """The structural bound `B` (I.D9) of a system, or None when it overflows or fails the check."""
    B = _bound(sys.C, sys.rule_of, sys.size, sys.gamma, sys.m, sys.n)
    return B if is_supersolution(sys, B) else None


@_quiet
def climb(sys: System, max_epochs: int = 1_000_000
          ) -> tuple[np.ndarray, np.ndarray, int]:
    """Fair iteration from zero until a supersolution is in hand (I.10(c), I.11(c)).

    After each epoch `x ← Φ(x)` (a subsolution, rising to `Γ̄`), try `2x`, the Newton step `x⁺` and
    `2N(x)`. By concavity `2x` is a supersolution as soon as no coordinate moves by more than
    `Φ(0)/2` in an epoch (the I.D7 stopping rule at tolerance `c/2` reaches that, I.10(d)).
    Returns `(supersolution, last iterate, epochs)`: the last iterate is a subsolution in exact
    arithmetic (III.8, I.11(b)); in the floats it is a candidate the bracket checks.
    """
    x = np.zeros(sys.size)
    for epoch in range(1, max_epochs + 1):
        x = _in_range(operator(sys, x))
        z = newton_step(sys, x)
        for y in (2 * x,) if z is None else (z, 2 * z, 2 * x):
            if is_supersolution(sys, y):
                return y, x, epoch
    raise SolveFailed(f"no supersolution reached within {max_epochs} epochs")


@_quiet
def newton_descent(
    sys: System, x: np.ndarray, rtol: float = 1e-13, max_newton: int = 5_000
) -> tuple[np.ndarray, int]:
    """Newton–policy steps `x ← x⁺` from a supersolution (III.9(c)), unclamped.

    Stops when `max_R |x⁺(R) − x(R)| / x(R) ≤ rtol`, or when the step stops shrinking while the
    residual is already within `SOLVE_TOLERANCE` (the floating-point floor). A step with no positive
    solution falls back to one epoch `x ← Φ(x)`, which keeps a supersolution one. Raises
    `SolveFailed` after `max_newton` steps. Returns `(x, steps)`.
    """
    previous = np.inf
    for steps in range(1, max_newton + 1):
        z = newton_step(sys, x)
        if z is None:
            z = _in_range(operator(sys, x))
        step = float(np.max(np.abs(z - x) / x))
        x = z
        if step <= rtol:
            return x, steps
        if step >= previous and residual(sys, x) <= SOLVE_TOLERANCE:
            return x, steps
        previous = step
    raise SolveFailed(
        f"Newton–policy iteration did not settle within {max_newton} steps", residual(sys, x)
    )


# -- the whole grammar ----------------------------------------------------------------------------


@_quiet
def solve(
    grammar: Grammar,
    charge: np.ndarray | ComponentCharge,
    m: np.ndarray,
    warm_start: np.ndarray | None = None,
    rtol: float = 1e-13,
    cut: bool = False,
) -> SolveResult:
    """`Γ̄ = Γ̄_{γ,m}`, bottom-up through the condensation (I.26), verified.

    `charge` is a positive array over productions or a `ComponentCharge`, which is asked on each
    component for its charge given the pricing strictly below it (I.26(b)) and checked positive
    there; a `ComponentCharge` is solved on the cut skeleton, and `cut=True` solves the cut skeleton at
    a fixed charge. `warm_start` is any nonnegative state (one value per rule). The result keeps its own
    copy of the charge and the shares: its bracket is of the inputs as they were at the call. Raises
    `SolveFailed` when the solved charges leave the range of a double.
    """
    cut = cut or isinstance(charge, ComponentCharge)
    if cut:
        return solve_cut(grammar, charge, m, warm_start, rtol)
    n_rules = len(grammar.rules)
    solved_charge = np.full(n_rules, np.nan)
    known = np.zeros(n_rules)  # Γ̄ on the components solved so far, zero elsewhere
    gamma, m = read_only(np.asarray(charge, dtype=float)), read_only(np.asarray(m, dtype=float))
    epochs = newton = 0
    solved = []  # per component, what its bracket needs: (cyclic, piece, the climb's last iterate)
    for comp, piece in zip(grammar.condensation, pieces(grammar)):
        rules = piece.rules
        sys = _priced_in(grammar, piece, gamma, m, known)
        sub = None
        if comp.cyclic:
            start = None if warm_start is None else warm_start[rules]
            solved_charge[rules], sub, s, k = _solve_with_floor(sys, start, rtol)
            epochs, newton = epochs + s, newton + k
        else:
            solved_charge[rules] = _in_range(operator(sys, np.zeros(1)))
        known[rules] = solved_charge[rules]
        solved.append((comp.cyclic, piece, sub))
    whole = global_system(grammar, gamma, m)
    _in_range(whole.n[whole.rule_of] * through(whole, solved_charge))  # the pricing output's denominators
    found = residual(whole, solved_charge)
    if not found <= SOLVE_TOLERANCE:
        raise SolveFailed(f"the assembled Γ̄ has relative residual {found:.3g}", found)
    return SolveResult(solved_charge, gamma, epochs, newton, found, solved_charge_lo=PENDING, solved_charge_hi=PENDING,
                       bracket_of=lambda res: _bracket_full(grammar, gamma, m, solved_charge, solved))


@_quiet
def _bracket_full(grammar: Grammar, gamma: np.ndarray, m: np.ndarray, solved_charge: np.ndarray,
                  solved: list) -> dict:
    """The checked bracket of a full solve (the module docstring), bottom-up over the components the
    solve went through, in its order: `{"solved_charge_lo", "solved_charge_hi",
    "log_solved_charge_lo", "log_solved_charge_hi"}` (no logs here)."""
    n_rules = len(grammar.rules)
    lo = np.zeros(n_rules)  # the checked bracket on the components bracketed so far
    hi = np.zeros(n_rules)
    bracketed = True
    for cyclic, piece, sub in solved:
        rules = piece.rules
        sys_lo, sys_hi = _priced_in_bracket(piece, gamma, m, grammar.n[rules].astype(float), lo,
                                            hi if bracketed else None)
        if cyclic:
            lo[rules] = lower_bracket(sys_lo, solved_charge[rules], sub)
            top = upper_bracket(sys_hi, solved_charge[rules]) if bracketed else None
        else:
            lo[rules] = operator_bounds(sys_lo, np.zeros(1))[0]
            top = operator_bounds(sys_hi, np.zeros(1))[1] if bracketed else None
        if top is None or not np.all(np.isfinite(top)):
            bracketed = False
        else:
            hi[rules] = top
    return {"solved_charge_lo": lo, "solved_charge_hi": hi if bracketed else None,
            "log_solved_charge_lo": None, "log_solved_charge_hi": None}


def solve_cut(
    grammar: Grammar,
    charge: np.ndarray | ComponentCharge,
    m: np.ndarray,
    warm_start: np.ndarray | None = None,
    rtol: float = 1e-13,
    log_charge: np.ndarray | None = None,
    log_m: np.ndarray | None = None,
    log_scale: np.ndarray | None = None,
    charge_band: Any = None,
) -> SolveResult:
    """`Γ̄` of the cut skeleton (I.D14, I.26(b)), one component at a time, in anchored logarithms.

    On the cut each component's system reads nothing below it, and scaling the charge of one component
    by `e^{−s}` scales its solved charges by `e^{−s}` and leaves its pricing unchanged (G5). So each
    component is solved in logs at its charge relative to its own scale `s_C = min_{p∈C} ln γ(p)`, and
    within it every rule is read relative to its anchor `σ(R)` (`logsolve`): the solve forms only
    differences of log-charges, which are what the pricing depends on. This keeps the digits however
    large the logs grow — a Diversity charge is the reciprocal of a variety, and varieties multiply up
    the condensation (`ln γ ≈ −10^16` on a thousand rules). A `ComponentCharge` is asked for its
    log-charge on each component given the pricing strictly below it (`log_of_component`). A fixed
    charge is read from `log_charge` (relative to `log_scale`, per production, when given) or else from
    `charge`; the shares from `log_m` or else `m`.

    The result holds, per rule, the component's scale `log_scale = s_C` and the anchor `log_anchor = σ`
    (relative to `s_C`), and `log_solved_charge = v = ln Γ̄ − s_C − σ`; per production `log_charge = ln γ − s_C`.
    `Γ̄` and `charge` are the float views of the absolute values (0 below the smallest double).
    `charge_band` (a `charge.ChargeBand` in the frame of `log_charge`/`log_scale` as given) is carried
    into the result's frame and read by its bracket (`SolveResult.charge_band`).
    """
    n_rules = len(grammar.rules)
    family = charge if isinstance(charge, ComponentCharge) else None
    rel = np.full(len(grammar.productions), np.nan)  # ln γ − s_C
    if family is None:
        rel = np.array(log_charge if log_charge is not None else np.log(charge), dtype=float)
    given = np.zeros(len(grammar.productions)) if log_scale is None else np.asarray(log_scale, float)
    with np.errstate(divide="ignore"):
        log_m = np.asarray(log_m if log_m is not None else np.log(m), dtype=float)
    v = np.full(n_rules, np.nan)
    sigma = np.full(n_rules, np.nan)
    scale = np.full(n_rules, np.nan)
    epochs = newton = 0
    worst = 0.0
    solved = []  # per component, what its bracket needs: (cyclic, its log system, rules, productions)
    succ = graph.successors(grammar.C_sparse, grammar.prod_rule, n_rules) if family else None
    state = _Solved(m, rel, log_m, v, scale, sigma, grammar.prod_rule)
    for comp, piece in zip(grammar.condensation, pieces(grammar)):
        rules, prods = piece.rules, piece.prods
        names = [grammar.productions[p] for p in prods]
        if family is not None:
            below = PricingBelow(grammar, comp.rules, state, succ)
            absolute = validated_logs(family.log_of_component(grammar, comp.rules, below), names)
            s_C = float(absolute.min())
            rel[prods] = absolute - s_C
        else:
            validated_logs(rel[prods], names)
            rel[prods] += given[prods] - given[prods[0]]  # one scale per component
            s_C = float(rel[prods].min())
            rel[prods] -= s_C
            s_C += float(given[prods[0]])
        scale[rules] = s_C
        sys = LogSystem(rel[prods], piece.inside, log_m[prods], grammar.n[rules], piece.rule_of)
        sigma[rules] = sys.sigma
        if comp.cyclic:
            warm = None
            if warm_start is not None and np.all(warm_start[rules] > 0):
                warm = np.log(warm_start[rules]) - s_C - sys.sigma
            v[rules], s, k = solve_log(sys, warm, rtol, SOLVE_TOLERANCE)
            epochs, newton = epochs + s, newton + k
            worst = max(worst, sys.residual(v[rules]))
        else:
            v[rules] = sys.phi(np.zeros(1))  # closed form: no reference into the component
        solved.append((comp.cyclic, sys, rules, prods))
    if charge_band is not None and family is None:
        # the band is read against the given scale; the result's frame is its own scale `s_C`:
        # `ln γ − s_C = (ln γ − given) + given − s_C`, each addition rounded outward
        charge_band = charge_band.offset(given).offset(-scale[grammar.prod_rule])
    return SolveResult(_view(sigma + v, scale), _view(rel, scale[grammar.prod_rule]), epochs, newton,
                       worst, v, rel, scale, sigma, charge_band if family is None else None,
                       solved_charge_lo=PENDING, solved_charge_hi=PENDING,
                       log_solved_charge_lo=PENDING, log_solved_charge_hi=PENDING,
                       bracket_of=lambda res: _bracket_cut(n_rules, v, sigma, scale, solved, res.charge_band))


def _bracket_cut(n_rules: int, v: np.ndarray, sigma: np.ndarray, scale: np.ndarray, solved: list,
                 charge_band: Any = None) -> dict:
    """The checked bracket of a cut solve in anchored logs, component by component (each component's
    system is independent on the cut), with its float views. With a certified charge band, it is a
    bracket of the fixed point at every charge in the band (`band_bracket`; I.9(e), III.18(d), IV.21(b))."""
    band = band_of(charge_band)
    v_lo = np.full(n_rules, np.nan)
    v_hi = np.full(n_rules, np.nan)
    bracketed = True
    for cyclic, sys, rules, prods in solved:
        v_lo[rules], top = band_bracket(sys, prods, band, v[rules], cyclic)
        if top is None or not np.all(np.isfinite(top)):
            bracketed = False
        else:
            v_hi[rules] = top
    lo, hi = absolute_ends(sigma, scale, v_lo, v_hi)
    with np.errstate(under="ignore", over="ignore"):
        # down(inf) is the largest double, up(0) the smallest: each view is an end wherever the value lies
        return {"solved_charge_lo": np.maximum(down(down(np.exp(lo))), 0.0),
                "solved_charge_hi": up(up(np.exp(hi))) if bracketed else None,
                "log_solved_charge_lo": v_lo, "log_solved_charge_hi": v_hi if bracketed else None}


def absolute_ends(sigma: np.ndarray, scale: np.ndarray, v_lo: np.ndarray, v_hi: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`(lo, hi)` with `lo ≤ σ + s_C + v_lo` and `σ + s_C + v_hi ≤ hi`: the ends of a cut solve's bracket as
    logarithms of the solved charges themselves, the two additions counted at `4u` of the sizes of their parts."""
    size = np.abs(sigma) + np.abs(scale)
    lo, hi = sigma + scale + v_lo, sigma + scale + v_hi
    return down(lo - 4 * U * (size + np.abs(v_lo))), up(hi + 4 * U * (size + np.abs(v_hi)))


def _view(rel: np.ndarray, scale: np.ndarray) -> np.ndarray:
    """The float view of values held as logs relative to a scale (0 below the smallest double; NaN
    stays NaN)."""
    with np.errstate(under="ignore", over="ignore", invalid="ignore"):
        return np.exp(rel + scale)


@dataclass(frozen=True, eq=False)
class _Solved:
    """The arrays `solve_cut` fills component by component, NaN where it has not come yet, as a `PricingBelow`
    reads them. An entry is written once, so what is read below a component does not depend on when."""

    shares: np.ndarray
    log_charge: np.ndarray
    log_shares: np.ndarray
    log_solved_charge: np.ndarray
    log_scale: np.ndarray
    log_anchor: np.ndarray
    rule_of: np.ndarray

    @property
    def charge(self) -> np.ndarray:
        return _view(self.log_charge, self.log_scale[self.rule_of])

    @property
    def solved_charge(self) -> np.ndarray:
        return _view(self.log_anchor + self.log_solved_charge, self.log_scale)


def solve_global_oracle(
    grammar: Grammar,
    gamma: np.ndarray,
    m: np.ndarray,
    warm_start: np.ndarray | None = None,
    cut: bool = False,
) -> np.ndarray:
    """`Γ̄` from one solve of the whole system (of `G_cut` when `cut`), without the condensation
    (the right side of G11). A test oracle only: no operator solves the whole grammar at once."""
    return solve_system(global_system(grammar, gamma, m, cut), warm_start)[0]


def _priced_in_bracket(piece: Piece, gamma: np.ndarray, m: np.ndarray, n: np.ndarray, lo: np.ndarray,
                       hi: np.ndarray | None) -> tuple[System, System]:
    """The lower and upper priced-in systems of one component (I.D14): `γ_C` at the checked `Γ̄^lo`
    (`Γ̄^hi`) below, rounded down (up); `Φ` is nondecreasing in the priced-in charge, so a checked
    subsolution (supersolution) of the lower (upper) system is one of the global system at the bracket
    below. With `hi` None the upper system is priced in at zero (it is then not used)."""
    g = gamma[piece.prods]
    with np.errstate(over="ignore"):
        gamma_lo = np.maximum(down(g + mulvec_bounds(piece.outside, lo, entry_error=0.0)[0]), 0.0)
        gamma_hi = g if hi is None else up(g + mulvec_bounds(piece.outside, hi, entry_error=0.0)[1])
    return (System(gamma=gamma_lo, C=piece.inside, m=m[piece.prods], n=n, rule_of=piece.rule_of),
            System(gamma=gamma_hi, C=piece.inside, m=m[piece.prods], n=n, rule_of=piece.rule_of))


def _priced_in(grammar: Grammar, piece: Piece, gamma: np.ndarray, m: np.ndarray, known: np.ndarray) -> System:
    """The priced-in system on one component (I.D14): `γ_C(p) = γ(p) + Σ_{S below} c_p(S) Γ̄(S)`.

    `known` is `Γ̄` on the rules below (zero there for the cut skeleton, where nothing is priced in);
    the system keeps only the references into the component (sparse, local columns).
    """
    return System(
        gamma=gamma[piece.prods] + piece.outside @ known,
        C=piece.inside,
        m=m[piece.prods],
        n=grammar.n[piece.rules].astype(float),
        rule_of=piece.rule_of,
    )


# -- certificates ---------------------------------------------------------------------------------


def structural_bound(grammar: Grammar, gamma: np.ndarray, m: np.ndarray) -> np.ndarray:
    """`B(R) = (n_R / m_{p*}) (γ(p*) + Σ_S c_{p*}(S) B(S))` over witness productions (I.D9, I.2).

    A supersolution, so `Γ̄ ≤ B` (I.11(c)). It can be astronomically large and overflows to inf on
    deep skeletons with small shares; the solver uses the bound of each priced-in system instead.
    """
    keys = tuple(p.key for p in grammar.productions)
    refuse_nan(gamma, "the charge", keys)
    refuse_nan(m, "the shares", keys)
    return _bound(grammar.C_sparse, grammar.prod_rule, len(grammar.rules), gamma, m, grammar.n)


def subcriticality_bound(
    grammar: Grammar, gamma: np.ndarray, P: np.ndarray, solved_charge: np.ndarray
) -> float:
    """`1 − min_R d(R)/Γ̄(R)` with `d(R) = Σ_p P(p|R) γ(p)`: an upper bound on `ρ(M)` (I.13(c)).

    It is at least as sharp as `1 − min_R d(R) / max_R Γ̄(R)`.
    """
    keys = tuple(p.key for p in grammar.productions)
    for values, what, names in ((gamma, "the charge", keys), (P, "the probabilities", keys),
                                (solved_charge, "the solved charges", grammar.rules)):
        refuse_nan(values, what, names)
    d = np.bincount(grammar.prod_rule, P * gamma, minlength=len(grammar.rules))
    return float(1 - np.min(d / solved_charge))
