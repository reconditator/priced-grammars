"""TUNE: second-order steps in share logits toward a solved-charge target (G47).

For a target `Γ̄^tgt` over rules the objective is `Obj(η) = ½‖Γ̄(η) − Γ̄^tgt‖²` (VI.D9) on the share logits
`η`, whose image `σ(η)` is always a share vector: every iterate is a pricing, safe at every charge (G7,
VI.18), and the run never touches a probability row. With `J_res = ∂Γ̄/∂η` and `e = Γ̄(η) − Γ̄^tgt`, a
round computes a direction and a step length:

| method | direction | clause |
|---|---|---|
| "lm" | `Δ = −(J_resᵀJ_res + μ·I + Π)⁻¹ J_resᵀ e` (Levenberg–Marquardt, gauge-fixed) | VI.21, VI.22(c), VI.28(b) |
| "gauss_newton" | `Δ = −J_res⁺ e` (the minimum-norm Gauss–Newton step) | VI.22(a), (c); VI.28(b) |
| "newton" | `Δ = −(∇²Obj + μ·I + Π)⁻¹ ∇Obj` (the full Hessian of VI.20(a)) | VI.22(a) |

`Π` is the projector onto the gauge (per-rule constant logit shifts, `gradient.gauge_projector`): adding
it makes the normal equations solvable without moving the law, and `Δ` sums to zero in every rule. At full
column rank on the gauge quotient the minimum-norm step is the gauge-fixed Gauss–Newton step (damping
`μ = 0` of "lm"); below full rank it is the step of VI.28(b), which converges to *a* point of the
solution fibre, one depending on the start (VI.28(c)). The step length is the gain `α` (`search=False`:
the fixed-gain iteration, linear rate `1 − α` near a full-rank or constant-rank target, VI.22(a), (c),
VI.28(b)) or the first `α·β^k` passing Armijo's test
`Obj(η + tΔ) ≤ Obj(η) + c·t·(∇Obj·Δ)` (`search=True`, VI.21: `Obj` then decreases monotonically). A
Newton direction that is not a descent direction (the Hessian indefinite on the quotient) is replaced by
the Levenberg–Marquardt direction of the same round, and the report counts it.

**Damping.** `damping` is a number `μ ≥ 0` (held along the run), "residual" (`μ_t = ‖e_t‖` clipped to
`damping_bounds = (μ_0, μ_1)`, the default: bounded along the run as VI.21 asks, and `O(‖e_t‖)` down to
`μ_0` as VI.22(c) and VI.28(b) ask for superlinear convergence), or a function `damping(t, residual_norm)`
of the round and the residual's norm. A rule growing without bound makes the steps summable and can stall
the run away from any stationary point (VI.21's damping witness): the report shows the damping of every
round.

**The two outcomes (VI.21).** With Armijo search and damping bounded below by `μ_0 > 0` and above, exactly
one of: (I) the logits stay bounded modulo the gauge and every limit point is stationary (the residual is
zero where `J_res` has full row rank); (II) the logits are unbounded modulo the gauge and along a
subsequence the shares approach a closed share vector with productive support (the target lies outside
the achievable range, e.g. `Γ̄(A) ≤ 1` on `A → ⟨A⟩⟨A⟩ | ε` at the unit charge, whose range is `(1, ∞)`).
The report records the logit spread (largest minus least logit within a rule, the largest over rules)
and the shares that fall below `face_tolerance·n_R` at the end, the reading of (II); the run itself is
the same in both cases.

## Implements
G47 (every iterate is a pricing, VI.18): VI.21
(the Armijo-searched Levenberg–Marquardt iteration), VI.22(a), (c) (the fixed-gain
iteration), VI.28(b), (c) (the minimum-norm Gauss–Newton iteration).

## Scope
The program evaluates `Γ̄` exactly at every iterate (a re-solve); VI.22(b) (noisy evaluations) is a
statement about an operation the program does not perform, and nothing here draws from an iterate. The
target is a solved charge at every rule; expected COUNTS are `target.from_expected_counts` (closed
form, VI.24) and the per-rule interval check of a solved-charge target is
`target.solved_charge_targets` (VI.29): the tuner approaches a target, it never decides whether one is
attainable. Matrices are dense in the number of productions. A trial point whose shares leave double
precision, or whose solve is refused, fails the Armijo test (and ends a fixed-gain run): such a point is
never installed.
"""

from __future__ import annotations

import inspect
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from .. import solve
from ..errors import InvalidArgument, ScfgError, WrongType
from ..priced import PricedGrammar, priced_of
from ..sample import whole_number
from ..systems import log_row_sum
from . import gradient
from .frame import read_pricing
from .inputs import kind_of, real_number, true_or_false

METHODS = ("lm", "gauss_newton", "newton")
DAMPING_BOUNDS = (1e-12, 1e6)
MAX_BACKTRACKS = 60


@dataclass(frozen=True)
class TuneRound:
    """One round: the objective and residual at its start, the direction's kind, the damping, the step
    taken (`step = α·β^k`, `k` the Armijo exponent), and the radius bound of the iterate it produced."""

    objective: float
    residual_norm: float
    gradient_norm: float
    damping: float
    direction: str
    armijo_exponent: int
    step: float
    radius_bound: float


@dataclass(frozen=True, eq=False)
class TuneRun:
    """The run report of `tune`. `priced` is the last iterate (a pricing, safe at every charge).

    `converged` is True when the residual fell below the tolerance; `reason` says why the run ended
    ("residual below tolerance", "stationary", "no Armijo step", "step too small", "left double
    precision", "round limit"). `rounds` holds every round; `objective` the objective at every iterate
    (start included); `logits` the logits of every iterate (gauge representative `Σ_{q∈R} e^{η_q} = 1`).
    `radius_bound` is `1 − min_R d(R)/Γ̄(R)` at every iterate, an upper bound on `ρ(M)` below one (I.13(c)):
    every iterate is safe. `logit_spread` and `vanishing` read VI.21's case (II): the largest within-rule
    logit spread at the end and the productions whose share fell below `face_tolerance·n_R`.
    `rank` is the rank of `J_res` at the last iterate; `fallbacks` counts the Newton rounds that took the
    Levenberg–Marquardt direction.
    """

    priced: PricedGrammar
    method: str
    target: np.ndarray
    converged: bool
    reason: str
    rounds: tuple[TuneRound, ...]
    objective: tuple[float, ...]
    logits: tuple[np.ndarray, ...] = field(repr=False)
    radius_bound: tuple[float, ...]
    logit_spread: float
    vanishing: tuple
    rank: int
    fallbacks: int

    @property
    def residual(self) -> np.ndarray:
        """`Γ̄ − Γ̄^tgt` at the last iterate, over rules."""
        return self.priced.solved_charge.array - self.target


def tune(
    priced: Any,
    target: Any,
    method: str = "lm",
    damping: Any = "residual",
    gain: float = 1.0,
    search: bool = True,
    armijo: float = 1e-4,
    backtrack: float = 0.5,
    max_rounds: int = 200,
    tolerance: float = 1e-12,
    damping_bounds: tuple[float, float] = DAMPING_BOUNDS,
    face_tolerance: float = 1e-8,
) -> TuneRun:
    """Tune the shares of `priced` toward the solved-charge target `target`, every iterate a pricing (G47).

    `target` is `{rule: Γ̄^tgt}` naming every rule, an array over rules, or a pricing on the same skeleton
    (its solved charges: an achievable target `Γ̄(η_true)`). A target not above zero is refused: every solved charge
    is positive, so no run could reach it. `method` is "lm" (Levenberg–Marquardt,
    VI.21), "gauss_newton" (the minimum-norm step, VI.22, VI.28) or "newton" (the full Hessian, VI.20(a),
    VI.22(a)); `damping` as in the module docstring (read by "lm" and "newton"). `search=True` takes the
    first step `gain·backtrack^k` passing Armijo's test with constant `armijo` (VI.21's `c`, `β`);
    `search=False` the fixed gain (VI.22(c), VI.28(b)). The run stops at `‖e‖ ≤ tolerance·max(1, ‖Γ̄^tgt‖)`
    or after `max_rounds`. The charge is held (a cut pricing keeps its frozen charge); only the shares
    move, through their logits. Hands back a `TuneRun` whose `.priced` re-enters as itself (SHARES: its
    share vector is a share vector at this charge).
    """
    priced = read_pricing(priced)
    if method not in METHODS:
        raise InvalidArgument(f"method must be one of {METHODS}, got {method!r}")
    search = true_or_false(search, "search")
    gain = real_number(gain, "the gain")
    max_rounds = whole_number(max_rounds, "max_rounds")
    tolerance = real_number(tolerance, "the tolerance")
    face_tolerance = real_number(face_tolerance, "face_tolerance")
    if tolerance < 0:
        raise InvalidArgument(f"the tolerance is at least 0, got {tolerance}")
    if not 0.0 < gain <= 1.0:
        raise InvalidArgument(f"the gain must be in (0, 1], got {gain}")
    armijo, backtrack = real_number(armijo, "the Armijo constant"), real_number(backtrack, "the backtracking ratio")
    if not (0.0 < armijo < 1.0 and 0.0 < backtrack < 1.0):
        raise InvalidArgument("the Armijo constant and the backtracking ratio must lie in (0, 1)")
    damp = _damping_rule(damping, damping_bounds)
    g = priced.grammar
    tgt = gradient.solved_charge_target(g, target)
    low = np.flatnonzero(tgt <= 0)
    if low.size and not isinstance(priced_of(target), PricedGrammar):
        raise InvalidArgument(f"the target solved charge of rule {g.rules[int(low[0])]!r} is {tgt[low[0]]:g}, and every "
                              "solved charge is above zero: no share vector attains it")
    stop = tolerance * max(1.0, float(np.linalg.norm(tgt)))
    Pi = gradient.gauge_projector(g)

    current = priced
    eta = _logits(current)
    rounds: list[TuneRound] = []
    objective = [_objective(current, tgt)]
    logits = [eta.copy()]
    radius = [_radius_bound(current)]
    fallbacks = 0
    reason = "round limit"
    for t in range(max_rounds):
        e = current.solved_charge.array - tgt
        e_norm = float(np.linalg.norm(e))
        if e_norm <= stop:
            reason = "residual below tolerance"
            break
        J = gradient.charge_jacobian(current, "logits")
        grad = J.T @ e
        g_norm = float(np.linalg.norm(grad))
        if g_norm <= 1e-15 * max(1.0, e_norm) * max(1.0, float(np.abs(J).max(initial=0.0))):
            reason = "stationary"
            break
        mu = 0.0 if method == "gauss_newton" else float(damp(t, e_norm))
        if mu < 0 or not np.isfinite(mu):
            raise InvalidArgument(f"the damping must be a nonnegative number, got {mu}")
        kind = method
        if method == "gauss_newton":
            delta = -np.linalg.pinv(J) @ e
        elif method == "lm":
            delta = -_gauge_fixed_solve(J.T @ J + mu * np.eye(len(eta)), Pi, grad)
        else:
            H = gradient.charge_hessian(current, tgt, "full")
            delta = -_gauge_fixed_solve(H + mu * np.eye(len(eta)), Pi, grad)
            if not float(grad @ delta) < 0:
                delta = -_gauge_fixed_solve(J.T @ J + max(mu, damping_bounds[0]) * np.eye(len(eta)), Pi, grad)
                kind, fallbacks = "lm", fallbacks + 1
        slope = float(grad @ delta)
        step, k, trial = _step(current, eta, delta, slope, objective[-1], tgt, gain, search, armijo, backtrack)
        if trial is None:
            reason = "no Armijo step" if search else "left double precision"
            break
        rounds.append(TuneRound(objective[-1], e_norm, g_norm, mu, kind, k, step, _radius_bound(trial)))
        if step * float(np.abs(delta).max(initial=0.0)) <= 1e-16 * max(1.0, float(np.abs(eta).max())):
            reason = "step too small"
            current, eta = trial, _logits(trial)
            objective.append(_objective(current, tgt))
            logits.append(eta.copy())
            radius.append(rounds[-1].radius_bound)
            break
        current, eta = trial, _logits(trial)
        objective.append(_objective(current, tgt))
        logits.append(eta.copy())
        radius.append(rounds[-1].radius_bound)
    else:
        if float(np.linalg.norm(current.solved_charge.array - tgt)) <= stop:
            reason = "residual below tolerance"
    converged = float(np.linalg.norm(current.solved_charge.array - tgt)) <= stop
    if converged:
        reason = "residual below tolerance"
    spread = _spread(g, eta)
    small = current.shares.array < face_tolerance * g.n[g.prod_rule]
    J_end = gradient.charge_jacobian(current, "logits")
    s = np.linalg.svd(J_end, compute_uv=False)
    rank = int(np.sum(s > gradient.RANK_TOLERANCE * s.max())) if s.size and s.max() > 0 else 0
    return TuneRun(current, method, tgt, converged, reason, tuple(rounds), tuple(objective), tuple(logits),
                   tuple(radius), spread, tuple(g.productions[p].key for p in np.flatnonzero(small)), rank,
                   fallbacks)


def _gauge_fixed_solve(A: np.ndarray, Pi: np.ndarray, b: np.ndarray) -> np.ndarray:
    """`(A + Π)⁻¹ b`, the gauge-fixed solve; where `A + Π` is singular (zero damping below full rank) the
    minimum-norm solution of the same system."""
    try:
        return np.linalg.solve(A + Pi, b)
    except np.linalg.LinAlgError:
        return np.linalg.pinv(A + Pi) @ b


def _damping_rule(damping: Any, bounds: tuple[float, float]) -> Callable[[int, float], float]:
    if not isinstance(bounds, (tuple, list)) or len(bounds) != 2:
        raise WrongType(f"damping_bounds is a pair (μ_0, μ_1), got {bounds!r}")
    lo, hi = (real_number(b, "a damping bound", finite=False) for b in bounds)
    if not 0.0 < lo <= hi:
        raise InvalidArgument(f"damping_bounds must satisfy 0 < μ_0 ≤ μ_1, got {bounds}")
    if damping is None:
        return lambda t, r: 0.0
    if isinstance(damping, str):
        if damping != "residual":
            raise InvalidArgument(f"damping is a number, 'residual' or a function, got {damping!r}")
        return lambda t, r: min(hi, max(lo, r))
    if callable(damping):
        _require_two_arguments(damping)
        return lambda t, r: real_number(damping(t, r), "the damping function's value")
    value = real_number(damping, "the damping")
    if value < 0:
        raise InvalidArgument(f"the damping must be a nonnegative number, got {damping!r}")
    return lambda t, r: value


def _require_two_arguments(damping: Callable[..., Any]) -> None:
    """Refuse a damping function that cannot be called as `damping(t, r)`."""
    try:
        signature = inspect.signature(damping)
    except (TypeError, ValueError):  # a callable without a signature Python can read: the call will tell
        return
    try:
        signature.bind(0, 1.0)
    except TypeError:
        name = getattr(damping, "__name__", None) or kind_of(damping)
        raise WrongType(f"a damping function takes two arguments, the round t and the residual norm r; {name}"
                        f"{signature} does not") from None


def _logits(priced: PricedGrammar) -> np.ndarray:
    g = priced.grammar
    log_m = np.asarray(priced.shares.log, dtype=float)
    return log_m - log_row_sum(log_m, g.prod_rule, len(g.rules))[g.prod_rule]


def _at(priced: PricedGrammar, eta: np.ndarray) -> PricedGrammar | None:
    """The pricing at the shares `σ(η)`, re-solved; None when the shares leave double precision or the solve
    is refused (such a point is never installed)."""
    g = priced.grammar
    if not np.all(np.isfinite(eta)):
        return None
    shares = np.exp(eta - log_row_sum(eta, g.prod_rule, len(g.rules))[g.prod_rule]) * g.n[g.prod_rule]
    if not np.all(np.isfinite(shares) & (shares > 0)):
        return None
    try:
        out = priced.with_shares(shares)
    except ScfgError:
        return None
    if not np.all(np.isfinite(out.solved_charge.array)):
        return None
    return out


def _objective(priced: PricedGrammar, tgt: np.ndarray) -> float:
    e = priced.solved_charge.array - tgt
    return 0.5 * float(e @ e)


def _step(priced, eta, delta, slope, obj, tgt, gain, search, armijo, backtrack):
    """`(step, k, trial)`: the fixed gain, or the first `gain·β^k` passing Armijo's test."""
    if not search:
        trial = _at(priced, eta + gain * delta)
        return gain, 0, trial
    step = gain
    for k in range(MAX_BACKTRACKS):
        trial = _at(priced, eta + step * delta)
        if trial is not None and _objective(trial, tgt) <= obj + armijo * step * slope:
            return step, k, trial
        step *= backtrack
    return step, MAX_BACKTRACKS, None


def _radius_bound(priced: PricedGrammar) -> float:
    g = priced.grammar
    return solve.subcriticality_bound(g, priced.charge.array, priced.probabilities.array,
                                      priced.solved_charge.array)


def _spread(g, eta: np.ndarray) -> float:
    hi = np.full(len(g.rules), -np.inf)
    lo = np.full(len(g.rules), np.inf)
    np.maximum.at(hi, g.prod_rule, eta)
    np.minimum.at(lo, g.prod_rule, eta)
    return float(np.max(hi - lo))
