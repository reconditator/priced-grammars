"""The truncation certificate of a stage: the ratio bound `κ^run_j`, the tail-staleness certificate `ς^c_𝒥`, the gap `gap_𝒥`.

The *truncation certificate* follows V.D16 and V.29(c) over a repeat
measure (V.D13): `κ^run_j(λ, 𝒥) := max(κ^cap_𝒥(λ), max_{i<j} max_{n≥𝒥} f^{(i)}_n/Z^{(i)})` with `κ^cap_𝒥(λ) :=
min(e^{λB}, κ_𝒥(λ), κ°_𝒥(λ))` (the ramp's own bound, `sweep/kappa.py`) bounds the density ratio
`μ(τ)/P(τ)` of the run's laws at sizes `≥ 𝒥`. The *tail-staleness certificate* is
`ς^c_𝒥(λ) := (N − 1) κ^run_j(λ, 𝒥) √(Σ_{n≥𝒥} S_n(2))` (since `ς_n ≤ (N−1) κ^run_j(λ, 𝒥) P̄_n` under either measure and `P̄_n ≤ max_{|τ|=n} P(τ) ≤ √S_n(2)`), and the *truncation gap* is (V.D16)

    gap_𝒥(λ, t) = 2λt + λ · min(2Λ_ℛ(e^{2λt} − 1), curv_𝒥(λ) (e^{2λt} − 1)²),   curv_𝒥(λ) = ((n_j − 1)/2) κ^cap_𝒥(λ)² Y_2(s),

both arms at every measure: the first from the gradient bound (M3) of the measure (`r` is
`2Λ_ℛ`-Lipschitz in `‖·‖₁`), the second from its curvature (M5) and `Q_λ ≤ κ^cap_𝒥(λ) P` (V.29(a),(c));
`Y_2(s)` is the base's collision probability (II.11). A frontier is qualified at the strength it installs:
`gap_𝒥(λ_hi, ς^c_𝒥(λ_hi)) ≤ ε_tr` with `λ_hi` the upper end of the strength bracket (V.D15; V.29(c) holds
at every strength). All in logarithms, since `e^λ` can overflow (it does on `S → a S | b`). `κ^run_j` is defined in
one function, `log_density_ratio_bound`.

## Implements
V.D16 and V.29(c) (`κ^run_j`, `ς^c_𝒥`, `gap_𝒥`) over a repeat measure (V.D13).

## Scope
Floating point. The gap overflows to `inf` (then the certificate is simply not within
tolerance). On the collision route the certificate is V.29(c)'s at the collision measure (V.D13(c);
V.29 holds at every repeat measure, `PricedGrammars.Book.ChapterV.sizeCap_frontierCertificate`), read with its bracketed `h_n` and its gradient
bound `Λ_ℛ = N − 1`. With a single draw in the stage (`n_j = 1`) the curvature arm is zero and `gap_𝒥 = 2λt`.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import TYPE_CHECKING

import numpy as np

from .kappa import log_kappa_hat, staleness_cap

if TYPE_CHECKING:  # annotations only: the ramp re-exports this module
    from .family import Member
    from .ramp import Ramp


@dataclass(frozen=True)
class Truncation:
    """`κ^run_j(λ, 𝒥)`, `ς^c_𝒥(λ)` and `gap_𝒥(λ, ς^c_𝒥(λ))` against the tolerance `ε_tr` (V.D16, V.29(c), over the
    route's repeat measure), with logs.

    `log_density_ratio` is `ln κ^run_j(λ, 𝒥)`; `log_tail_staleness_bound` is `ln ς^c_𝒥(λ) = ln(N−1) + ln κ^run_j(λ, 𝒥) +
    ½ ln Σ_{n≥𝒥} S_n(2)` (`-inf` when the saturated class is empty); `density_ratio` and
    `tail_staleness_bound` are their exponentials (`inf` past the float range).
    """

    log_density_ratio: float
    log_tail_staleness_bound: float
    gap: float
    tolerance: float

    @property
    def density_ratio(self) -> float:
        """`κ^run_j(λ, 𝒥)` (`inf` past the floats)."""
        return math.exp(self.log_density_ratio) if self.log_density_ratio < 709 else math.inf

    @property
    def tail_staleness_bound(self) -> float:
        """`ς^c_𝒥(λ)`: zero when the saturated class is empty, `inf` past the floats."""
        s = self.log_tail_staleness_bound
        return 0.0 if s == -math.inf else (math.exp(s) if s < 709 else math.inf)

    @property
    def within(self) -> bool:
        """Whether the gap is at most the tolerance."""
        return self.gap <= self.tolerance


def log_density_ratio_bound(ramp: Ramp, history: tuple[tuple[Member, int], ...],
                            log_kappa_hat_value: float | None = None) -> float:
    """`ln κ^run_j(λ, 𝒥) = max(ln κ^cap_𝒥(λ), max_{i<j} ln max_{n≥𝒥} f^{(i)}_n/Z^{(i)})` (V.D16 over a repeat
    measure, V.D13).

    The one place it is defined. For the least-repeat law (`λ = ∞`) the first term is `+inf`.
    """
    frontier = ramp.member.classes.frontier
    own = log_kappa_hat(ramp) if log_kappa_hat_value is None else log_kappa_hat_value
    return max([own] + [m.log_max_density_ratio_from(frontier) for m, _ in history])


def truncation_gap(ramp: Ramp, t: float, log_kappa_hat_value: float | None = None) -> float:
    """`gap_𝒥(λ, t) = 2λt + λ min(2Λ_ℛ(e^{2λt} − 1), curv_𝒥(λ)(e^{2λt} − 1)²)` with `curv_𝒥(λ) = ((n_j − 1)/2)
    κ^cap_𝒥(λ)² Y_2(s)` (V.D16), both arms at every measure (`Λ_ℛ` the measure's cap)."""
    lam = ramp.strength
    if lam == 0 or t == 0:
        return 0.0
    route = ramp.route
    own = log_kappa_hat(ramp) if log_kappa_hat_value is None else log_kappa_hat_value
    with np.errstate(over="ignore", divide="ignore"):
        log_rise = float(np.log(np.expm1(2 * lam * t)))  # ln(e^{2λt} − 1); inf past the float range
        ctx = route.ctx
        n_j = ctx.draws
        log_Y2 = float(ctx.tables.log_collision_probability[ctx.tables.grammar.start_index])
        arms = []
        if n_j >= 2:
            arms.append(math.log((n_j - 1) / 2) + 2 * own + log_Y2 + 2 * log_rise)
        else:
            arms.append(-math.inf)  # a single draw: no curvature term
        cap = staleness_cap(ramp)
        arms.append(math.log(2 * cap) + log_rise if cap > 0 else -math.inf)
        least = min(arms)
        return float(2 * lam * t + (lam * math.exp(least) if least < 709 else math.inf))


def truncation(ramp: Ramp, history: tuple[tuple[Member, int], ...], N: int, eta: float) -> Truncation:
    """`ln ς^c_𝒥 = ln(N−1) + ln κ^run_j + ½ ln Σ_{n≥𝒥} S_n(2)`; `gap_𝒥` by `truncation_gap`, `0` with no tail."""
    classes = ramp.member.classes
    own = log_kappa_hat(ramp)
    log_K = log_density_ratio_bound(ramp, history, own)
    if not classes.saturated or N < 2:
        return Truncation(log_K, -math.inf, 0.0, eta)
    ctx = ramp.route.ctx
    log_s = math.log(N - 1) + log_K + 0.5 * ctx.tables.log_mass2_tail(ctx.start, classes.frontier)
    lam = ramp.strength
    if log_s > 709 or lam == math.inf:
        return Truncation(log_K, log_s, math.inf, eta)
    return Truncation(log_K, log_s, truncation_gap(ramp, math.exp(log_s), own), eta)
