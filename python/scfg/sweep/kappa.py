"""The ramp's density-ratio bound `κ^cap_𝒥(λ)`: the cap, `κ_𝒥` read one-sidedly, the size bound `κ°_𝒥`.

The truncation certificate (V.D16, V.29(c), over a repeat measure, V.D13;
`sweep/certificate.py`) bounds the density ratio `μ(τ)/P(τ)` of the run's laws at sizes `≥ 𝒥`; the
ramp's own part of that bound is `κ^cap_𝒥(λ) := min(e^{λB}, κ_𝒥(λ), κ°_𝒥(λ))` — `e^{λB}`
since the ramp's factors are at most one and its normaliser at least `e^{−λB}`, `B` the measure's
staleness cap (`1` for the exact repeat fraction, `N − 1` for the collision bound: an expected
collision count is not a probability); `κ_𝒥(λ)` the unique `x ≥ 1` with `ln x = Ψ_𝒥(λ, x)`, where,
with `q′` the size law of `Q_{λ,𝒥}` conditioned on the sizes below `𝒥`, `h_n` the history's
staleness of size `n`, `P̄_n := Σ_{|τ|=n} P(τ|n) P(τ) = S_n(2)/p_n` and `W` Lambert's function,

    Ψ_𝒥(λ, x) := KL(q′ ‖ P) + Σ_{n<𝒥} q′_n [λ h_n + W(λ (n_j − 1) P̄_n x e^{−λ h_n})]

(the Gibbs inequality `−ln Z_λ ≤ KL(q′‖P) + λ Σ q′_n ς_n(Q_λ)`, the union bound and the stationarity
form `ς_n ≤ h_n + (n_j−1) P̄_n e^{−λς_n}/Z_λ`, which both measures satisfy; the slope of `Ψ_𝒥` in
`ln x` is below one, so the root is unique and bounds `1/Z_λ`; `κ_𝒥 := e^{λB}` when no attainable
size lies below `𝒥`; upper brackets of `h_n`, `P̄_n` are valid). The constant is read one-sidedly:
the root finder's upper end `x₀` is checked to satisfy `ln x₀ ≥ Ψ_𝒥(λ, x₀)`, and moved up until it
does — any such `x₀` bounds `κ_𝒥` since `ln x − Ψ_𝒥(λ, x)` increases in `x`. The check reads the
compared quantity `ln x − Ψ_𝒥(λ, x)` itself, in logarithms where `W` is large (`u − λh_n − W_n = ln W_n
− ln(λ(n_j−1)P̄_n)`, `u = ln x`), so it stays of order `ln u` at the collision route's cap `u = λ(N−1)`,
and rounds it outward (each `ln W_n` from below, each `W_n` from above, `KL` from above) by margins
of a few roundoffs of its own summands, never of `Ψ_𝒥`'s magnitude (`log_kappa`). The *size bound*
`κ°_𝒥(λ) := min_{n<𝒥, p_n>0} e^{λ(h_n + (n_j−1)P̄_n/p_n)}/p_n` (V.D16) bounds `1/Z_λ` at each attainable
`n < 𝒥` in two lines (V.29(c): `q_n ≤ 1` gives `1/Z_λ ≤ e^{λς_n}/p_n`, and the curvature bound from `0`
with `e^{−λς_n}/Z_λ ≤ 1/p_n` gives `ς_n ≤ h_n + (n_j−1)P̄_n/p_n`), at every measure, the truncated ramp
included; it is computed from the tables `p_n`, `S_n(2)` and the route's `h_n` (on the collision route
its upper bracket `h̄_n`) and rounded outward (`log_kappa_size`). It is what keeps the frontier logarithmic in the count at a measure whose
staleness cap `B` grows with the count (V.24(j)): `κ_𝒥` alone grows faster than any power of `N`
there. All in logarithms, since `e^λ` can overflow (it does on `S → a S | b`).

## Implements
V.D16 and V.29(c) (`κ_𝒥`, the size bound `κ°_𝒥`, `κ^cap_𝒥`) over a repeat
measure (V.D13), V.24(j) (the size bound the frontier reads).

## Scope
Floating point: the root `ln κ_𝒥` to a relative `1e-10` and then verified upward under
the outward rounding of `log_kappa` (the rounding model of IEEE doubles; the base's tables `h_n`,
`P̄_n` and the solved `q′` are taken as read); `ln κ°_𝒥` likewise, from the tables `p_n`, `S_n(2)` and
`h_n` as read, rounded outward by a relative `16 ε`. On the collision route the bound is V.29(c)'s at
the collision measure (V.D13(c); V.29 holds at every repeat measure, `PricedGrammars.Book.ChapterV.sizeCap_frontierCertificate`), read with its
bracketed `h_n` and its gradient bound `Λ_ℛ = B = N − 1`.
"""

from __future__ import annotations

import math
from typing import TYPE_CHECKING

import numpy as np

from .root import monotone_root

if TYPE_CHECKING:  # annotations only: the ramp re-exports this module
    from .ramp import Ramp


def lambert_w_exp(t: np.ndarray) -> np.ndarray:
    """`W(e^t)` elementwise: the `w ≥ 0` with `w e^w = e^t`, i.e. `w + ln w = t`, by Newton in `w`
    for `t > −20` and the series `e^t − e^{2t}` below (where `W(z) = z − z² + …`)."""
    t = np.asarray(t, dtype=float)
    out = np.zeros_like(t)
    small = t <= -20
    out[small] = np.exp(t[small]) - np.exp(2 * t[small])
    tt = t[~small]
    w = np.where(tt > 1, tt - np.log(np.maximum(tt, 1.0)), 0.6 * np.exp(np.minimum(tt, 1.0)))
    for _ in range(60):
        w = np.maximum(w, 1e-300)
        f = np.log(w) + w - tt
        step = f / (1 / w + 1)
        w = w - step
        if np.all(np.abs(step) <= 1e-15 * np.maximum(w, 1e-300)):
            break  # converged: further steps move w by a rounding at most
    out[~small] = np.maximum(w, 0.0)
    return out


UPWARD = 1e-13  # the relative margin of an upward-rounded reading


def lambert_w_exp_upper(t: np.ndarray) -> np.ndarray:
    """A `w ≥ W(e^t)` elementwise, verified: `w + ln w ≥ t` (i.e. `w e^w ≥ e^t`, and `W` increases);
    the Newton value nudged up by `UPWARD` until the check passes."""
    w = lambert_w_exp(t)
    for _ in range(8):
        with np.errstate(divide="ignore"):
            short = (np.where(w > 0, w + np.log(np.maximum(w, 1e-300)), -np.inf) < t) & (w > 0)
        if not short.any():
            break
        w = np.where(short, w * (1 + UPWARD) + 1e-300, w)
    return w


def staleness_cap(ramp: Ramp) -> float:
    """`B`, the measure's staleness cap of the route the ramp was solved on (`1` without a route)."""
    return float(getattr(ramp.route, "staleness_cap", 1.0)) if ramp.route is not None else 1.0


EPS = 2.0 ** -52  # the unit roundoff's double: every outward margin below is a multiple of it


def log_kappa(ramp: Ramp) -> float:
    """`ln κ_𝒥(λ)` read one-sidedly: a `u₀` with `u₀ ≥ Ψ_𝒥(λ, e^{u₀})` under outward rounding, hence
    `u₀ ≥ ln κ_𝒥`, within a relative `1e-10` of the root; `λB` when the root lies beyond it, or the
    check cannot be certified below it, or no attainable size lies below `𝒥` (then `min(e^{λB}, κ_𝒥)
    = e^{λB}`).

    The compared quantity is `u − Ψ_𝒥(λ, e^u) = Σ_n q′_n d_n(u) − KL(q′‖P)` with `d_n(u) := u − λh_n −
    W_n`, `W_n := W(e^{y_n})`, `y_n := t_n + u`, `t_n := a_n − λh_n`, `a_n := ln(λ(n_j−1)P̄_n)`. Where `y_n > 0`
    it is read in logarithms, `d_n = ln W_n − a_n` (from `W_n + ln W_n = y_n`), so a large `u` (the cap
    `λ(N−1)` of the collision route) never enters as a difference of nearly equal numbers; elsewhere
    `W_n ≤ W(1) < 1` and `d_n` is read directly. Each `d_n` is replaced by a lower bound — `ln W_n` from
    below through the residual of `v + e^v = y_n` (slope `1 + e^v`), `W_n` from above (`w e^w ≥ e^{y_n}`,
    widened by the rounding of `y_n`) — with margins of a few roundoffs of the summands of
    `u − Ψ_𝒥` themselves, not of `Ψ_𝒥`'s magnitude; `KL` is read from above by the rounding of its
    summands. The check `Σ q′_n d̲_n − KL̄ ≥ 0` then certifies `u₀ ≥ Ψ_𝒥(λ, e^{u₀})`."""
    lam, route = ramp.strength, ramp.route
    cap = lam * staleness_cap(ramp)
    if route is None or not (0 < lam < math.inf):
        return cap
    ctx, classes = route.ctx, ramp.member.classes
    below = classes.sizes < classes.frontier  # the classes conditioned on (the saturated one excluded)
    log_q = ramp.member.log_class_law[below]
    if not below.any() or not np.any(np.isfinite(log_q)):
        return cap
    log_q = log_q - np.logaddexp.reduce(log_q)  # q′: conditioned on the sizes below 𝒥
    q = np.exp(log_q)
    live = q > 0
    sizes = classes.sizes[below][live]
    q, log_q = q[live], log_q[live]
    log_p = classes.log_mass[below][live]
    kl_terms = q * (log_q - log_p)
    # KL from above: the rounding of each summand and of the sum, in units of the summands' size
    kl = max(math.fsum(kl_terms), 0.0) + 8 * EPS * float(np.sum(q * (np.abs(log_q) + np.abs(log_p)) + np.abs(kl_terms)))
    h = route.history_staleness()[sizes - 1]
    lam_h = lam * h
    n_j = ctx.draws
    if n_j < 2:  # no W term: Ψ_𝒥 is a constant, rounded outward by its summands
        mean_h = math.fsum(q * lam_h)
        return min(cap, kl + mean_h + 8 * EPS * float(np.sum(q * np.abs(lam_h))))
    with np.errstate(divide="ignore", invalid="ignore"):
        log_pi = ctx.log_mass2()[sizes - 1] - ctx.log_mass()[sizes - 1]  # ln S_n(2)/p_n
    a = math.log(lam * (n_j - 1)) + log_pi  # ln(λ(n_j − 1)P̄_n)
    t = a - lam_h  # the W argument is e^{t + u}
    a_size = abs(math.log(lam * (n_j - 1))) + np.where(np.isfinite(log_pi), np.abs(log_pi), 0.0)
    t_size = a_size + np.abs(lam_h)  # the scale of the rounding in t

    def deficits(u: float, certified: bool) -> tuple[float, float]:
        """`u − Ψ_𝒥(λ, e^u)` (a lower bound of it when `certified`) and its slope `Σ q′_n/(1 + W_n)`."""
        y = t + u
        w = lambert_w_exp(y)
        logs = y > 0
        with np.errstate(divide="ignore"):
            v = np.log(np.where(logs, w, 1.0))
        d = np.where(logs, v - a, u - lam_h - w)
        slope = float(np.sum(q / (1 + w)))
        if not certified:
            return math.fsum(q * d) - kl, slope
        y_err = 4 * EPS * (t_size + abs(u))  # |y read − y| from the rounding of t and of t + u
        # ln W from below: |v − v*| ≤ |v + e^v − y*| / (1 + e^{min(v, v*)}), the residual read with its rounding
        resid = np.abs(v + w - y) + 4 * EPS * (np.abs(v) + w + np.abs(y)) + y_err
        shift = resid / (1 + 0.5 * w)  # valid while the shift is below ln 2 (then e^{v*} ≥ w/2)
        shift = np.where(shift < math.log(2), shift, resid)  # else the slope's floor one
        d_logs = v - shift - a - 4 * EPS * (np.abs(v) + a_size)
        # W from above where y ≤ 0: w e^w ≥ e^y, widened by the rounding of y (dW/dy = W/(1+W) ≤ W)
        w_up = lambert_w_exp_upper(y) * (1 + 2 * y_err + 1e-12) + 1e-300
        d_direct = u - lam_h - w_up - 4 * EPS * (abs(u) + np.abs(lam_h) + w_up)
        d = np.where(logs, d_logs, d_direct)
        value = math.fsum(q * d) - 4 * EPS * float(np.sum(q * np.abs(d))) - kl
        return value, slope

    def certified(u: float) -> bool:
        return deficits(u, True)[0] >= 0

    if not certified(cap):
        return cap  # the root exceeds λB (or the check cannot certify below it): e^{λB} is the sharper
    if certified(0.0):
        return 0.0
    root = monotone_root(lambda u: (*deficits(u, False), None), 0.0, cap,
                         narrow=lambda lo, hi, _: hi - lo <= 1e-10 * max(1.0, hi))
    u0 = root.hi
    for _ in range(60):  # the one-sided check: u₀ ≥ Ψ_𝒥(λ, e^{u₀}) rounded outward
        value, slope = deficits(u0, True)
        if value >= 0:
            return u0
        u0 = min(cap, u0 + 2 * (-value) / max(slope, 1e-300) + 1e-12 * max(1.0, u0))
    return cap


def log_kappa_size(ramp: Ramp) -> float:
    """`ln κ°_𝒥(λ)`, the size bound (V.D16, V.29(c)), read from above: the least over the attainable
    sizes `n < 𝒥` of `−ln p_n + λ(h_n + (n_j − 1) S_n(2)/p_n²)`; `inf` when none lies below `𝒥` or
    `λ = ∞` (the least-repeat law has no normaliser to bound).

    Each term bounds `ln(1/Z_λ)`: `q_n = p_n e^{−λ ς_n}/Z_λ ≤ 1` gives `1/Z_λ ≤ e^{λ ς_n}/p_n`, and the
    curvature bound (M5) from `0` with `e^{−λ ς_n}/Z_λ ≤ 1/p_n` gives `ς_n ≤ h_n + (n_j − 1) P̄_n/p_n`,
    `P̄_n/p_n = S_n(2)/p_n²`; under either measure, at the untruncated and the truncated ramp alike
    (each class below `𝒥` keeps its own stationarity factor). It is computed from the route's `h_n`
    (exact, or the collision route's upper bracket `h̄_n`) and the base's tables `p_n`, `S_n(2)` (taken
    as read, as in `log_kappa`), every term a sum of nonnegative parts rounded outward by a relative
    `16 ε` (`ε` the unit roundoff's double: the rounding of `ln S_n(2) − 2 ln p_n`, of its
    exponential, scaled by `|ln S_n(2)| + 2|ln p_n|`, and of the products and sums). At a size
    spread at the count it is `ln(1/p_n) + O(λδ)` (V.24(j)): the frontier's logarithmic bound at
    every repeat measure, with no gradient bound read."""
    lam, route = ramp.strength, ramp.route
    if route is None or lam == math.inf:
        return math.inf
    ctx, classes = route.ctx, ramp.member.classes
    sizes = classes.sizes[classes.sizes < classes.frontier]
    log_p = ctx.log_mass()[sizes - 1]
    live = np.isfinite(log_p)
    if not live.any():
        return math.inf
    sizes, log_p = sizes[live], log_p[live]
    h = route.history_staleness()[sizes - 1]
    m = ctx.draws - 1
    if m > 0:
        log_S2 = ctx.log_mass2()[sizes - 1]
        with np.errstate(over="ignore", invalid="ignore"):
            exponent = log_S2 - 2 * log_p  # ln(S_n(2)/p_n²) = ln(P̄_n/p_n)
            ratio = np.exp(exponent) * (1 + 4 * EPS * (np.abs(log_S2) + 2 * np.abs(log_p) + 1))
            own = m * ratio
    else:
        own = np.zeros_like(h)
    with np.errstate(over="ignore", invalid="ignore"):
        terms = (-log_p + lam * (h + own)) * (1 + 16 * EPS) + 4 * EPS
    terms = np.where(np.isnan(terms), math.inf, terms)
    return float(np.min(terms))


def log_kappa_hat(ramp: Ramp) -> float:
    """`ln κ^cap_𝒥(λ) = min(λ Λ_ℛ, ln κ_𝒥(λ), ln κ°_𝒥(λ))`: the ramp's own density-ratio bound (V.D16;
    each arm bounds `ln(1/Z_λ)` by V.29(c), the size bound at every repeat measure, V.24(j))."""
    return min(ramp.strength * staleness_cap(ramp), log_kappa(ramp), log_kappa_size(ramp))

