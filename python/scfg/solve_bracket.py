"""The checked bracket of one system's fixed point (I.11): the ends `Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi` under outward rounding.

A piece of `solve` (its module docstring, "The bracket (I.11)", is the mathematics; `solve` re-exports
every public name here). Given a float solution `Γ̄` of one `operator.System`, `lower_bracket` and
`upper_bracket` return a CHECKED subsolution and supersolution near it, scaled by the factors concavity
certifies (I.9(c)) and widened by the margins of `MARGINS`, or along the tangent direction; their twins
`log_lower_bracket`, `log_upper_bracket` do the same in anchored logs (`logsolve.LogSystem`). `band_of`,
`band_systems` and `band_bracket` move one component's bracket by the reach of a supplied charge's
certified band (III.18(d)). The solve assembles these ends bottom-up over the condensation
(`solve`'s private `_bracket_full`, `_bracket_cut`); the cut arm's readers (`cut`) and the Diversity family's
certified exports (`families.diversity_certified`) read the band ones directly.

## Implements
I.11(a), (b), (c) (the checked ends of one system), I.9(c) (the concavity factors), III.18(d) and
IV.21(b) (`band_bracket`: the bracket at every charge of a certified band).

## Scope
As `solve`: a-priori error bounds in float64, IEEE-754 round-to-nearest assumed (`certify`).
"""

from __future__ import annotations

from typing import Any

import numpy as np

from .certify import down, up
from .errors import ScfgError
from .linear import DENSE_BLOCK, resolvent_solve
from .logsolve import LogSystem
from .maps import refuse_nan
from .operator import (
    System,
    is_checked_supersolution,
    is_subsolution,
    newton_step,
    operator,
    operator_bounds,
    residual,
    scaled_tangent,
)

MARGINS = (0.0,) + tuple(10.0**-k for k in range(15, 0, -1))  # relative margins tried in turn
REFINE = 1e-13  # a priced-in system whose residual at Γ̄ is past this is re-solved first (Newton steps)


def _refine(sys: System, solved_charge: np.ndarray) -> np.ndarray:
    """`Γ̄` moved to the fixed point of `sys` when the bracket below shifted it (the lower or upper
    system is priced in at `Γ̄^lo` or `Γ̄^hi` below, not at the float `Γ̄`): up to three Newton–policy
    steps while the residual falls, so the margins of one component never compound with those below."""
    best, found = solved_charge, residual(sys, solved_charge)
    x = solved_charge
    for _ in range(3):
        if found <= REFINE:
            break
        z = newton_step(sys, x)
        if z is None:
            break
        r = residual(sys, z)
        if not r < found:
            break
        best, found, x = z, r, z
    return best


def lower_bracket(sys: System, solved_charge: np.ndarray, sub: np.ndarray | None = None) -> np.ndarray:
    """A CHECKED subsolution `y ≤ Γ̄_true` near a float solution `Γ̄` of one system (I.11(b)).

    By concavity through zero (I.9(c)), `Φ(tΓ̄) ≥ tΦ(Γ̄) + (1 − t)Φ(0) ≥ tΓ̄` once
    `t ≤ 1/(1 + s·max_R Γ̄(R)/Φ(0)(R))`, `s = max(0, max_R (Γ̄(R) − Φ(Γ̄)(R))/Γ̄(R))`; `tΓ̄` is lowered by
    the margins of `MARGINS` until `is_subsolution` holds, then raised to its componentwise maximum
    with `sub` (the climb's last iterate) when that still checks (the maximum of two subsolutions is
    one, `Φ` monotone). Failing every margin, `Φ(0)` rounded down, a subsolution with no check
    (`Φ(Φ(0)) ≥ Φ(0)`, I.11(c)).
    """
    refuse_nan(solved_charge, "solved_charge")
    solved_charge = _refine(sys, np.asarray(solved_charge, dtype=float))
    zero = np.zeros(sys.size)
    found = None
    if np.all(np.isfinite(solved_charge)) and np.all(solved_charge > 0):
        with np.errstate(over="ignore", under="ignore", divide="ignore", invalid="ignore"):
            phi0 = operator(sys, zero)
            excess = (solved_charge - operator(sys, solved_charge)) / solved_charge
            s = max(0.0, float(np.max(excess, initial=0.0)))
            t = 1.0 if s == 0 else 1.0 / (1.0 + s * float(np.max(solved_charge / phi0, initial=0.0)))
        for scale in _directions(t, lambda: _growth(sys, solved_charge), lower=True):
            y = down(solved_charge * scale)
            if np.all(y >= 0) and is_subsolution(sys, y):
                found = y
                break
    if found is None:
        found = operator_bounds(sys, zero)[0]
    if sub is not None:
        both = np.maximum(found, np.asarray(sub, dtype=float))
        if is_subsolution(sys, both):
            found = both
    return found


def upper_bracket(sys: System, solved_charge: np.ndarray) -> np.ndarray | None:
    """A CHECKED supersolution `y ≥ Γ̄_true` near a float solution `Γ̄` of one system (I.11(a)), or None.

    `κ = 1/(1 − s·max_R Γ̄(R)/Φ(0)(R))`, `s = max(0, max_R (Φ(Γ̄)(R) − Γ̄(R))/Γ̄(R))`, makes `κΓ̄` a
    supersolution by concavity (I.9(c), `upper_bound_factor`); it is raised by the margins of `MARGINS`
    until `is_checked_supersolution` holds.
    """
    refuse_nan(solved_charge, "solved_charge")
    solved_charge = np.asarray(solved_charge, dtype=float)
    if not (np.all(np.isfinite(solved_charge)) and np.all(solved_charge > 0)):
        return None
    solved_charge = _refine(sys, solved_charge)
    with np.errstate(over="ignore", under="ignore", divide="ignore", invalid="ignore"):
        phi0 = operator(sys, np.zeros(sys.size))
        s = max(0.0, float(np.max((operator(sys, solved_charge) - solved_charge) / solved_charge, initial=0.0)))
        gap = 1.0 if s == 0 else 1.0 - s * float(np.max(solved_charge / phi0, initial=0.0))
    for scale in _directions(1.0 / gap if gap > 0 else np.inf, lambda: _growth(sys, solved_charge), lower=False):
        with np.errstate(over="ignore"):
            y = up(solved_charge * scale)
        if is_checked_supersolution(sys, y):
            return y
    return None


def _directions(factor: float, growth, lower: bool):
    """The relative scalings tried for a bracket end, narrowest first: the concavity factor (`t` below,
    `κ` above) widened by each margin of `MARGINS`, first those within `LOOSE` of one; then, together
    with the wider ones, the tangent direction `1 ∓ ε z`, `z = (I − D̃)^{-1} 1` with `D̃` the tangent at
    `Γ̄` in `Γ̄`-scaled coordinates (`operator.scaled_tangent`; `growth`, computed
    only when needed: a component whose charges are negligible beside its solved charges, where
    `max Γ̄/Φ(0)` is astronomical and scaling `Γ̄` buys no slack). By concavity
    `Φ(Γ̄ + εu) ≤ Φ(Γ̄) + ε D_Γ̄ u` with `u − D_Γ̄ u = Γ̄` (and from below through the tangent at
    `Γ̄ − εu`), so a margin `ε` buys a slack `εΓ̄` at a width `εz`, the fixed point's own condition."""
    sign = -1.0 if lower else 1.0
    tried = []
    if np.isfinite(factor) and factor > 0:
        tried = [(abs(factor * (1.0 + sign * m) - 1.0), factor * (1.0 + sign * m)) for m in MARGINS]
    for width, scale in tried:
        if width <= LOOSE:
            yield scale
    rest = [t for t in tried if t[0] > LOOSE]
    z = growth()
    if z is not None:
        top = float(np.max(z))
        rest += [(m * top, 1.0 + sign * m * z) for m in MARGINS[1:]]
    for _, scale in sorted(rest, key=lambda t: t[0]):
        yield scale


LOOSE = 1e-9  # a concavity factor wider than this sends the bracket to the tangent direction too


def _growth(sys: System, solved_charge: np.ndarray) -> np.ndarray | None:
    """`z = (I − D̃)^{-1} 1`, `D̃` the tangent at `Γ̄` in `Γ̄`-scaled coordinates (`operator.scaled_tangent`),
    or None when it is not positive and finite (`ρ(D̃) ≥ 1` to the floats)."""
    D, _ = scaled_tangent(sys, solved_charge)
    try:
        with np.errstate(all="ignore"):
            z = resolvent_solve(D, np.ones(sys.size))
    except np.linalg.LinAlgError:
        return None
    return z if np.all(np.isfinite(z)) and np.all(z > 0) else None


def _log_growth(sys: LogSystem, v: np.ndarray) -> np.ndarray | None:
    """`_growth` in anchored logs (`LogSystem.scaled_tangent`)."""
    D, _ = sys.scaled_tangent(v)
    try:
        with np.errstate(all="ignore"):
            z = resolvent_solve(D.toarray() if sys.size <= DENSE_BLOCK else D, np.ones(sys.size))
    except np.linalg.LinAlgError:
        return None
    return z if np.all(np.isfinite(z)) and np.all(z > 0) else None


def log_lower_bracket(sys: LogSystem, v: np.ndarray) -> np.ndarray:
    """`lower_bracket` in anchored logs (`ln y − σ`): `v + ln t + ln(1 − margin)`, CHECKED by
    `LogSystem.is_checked_subsolution`; failing every margin, `Φ(0)` rounded down."""
    v = np.asarray(v, dtype=float)
    if np.all(np.isfinite(v)):
        with np.errstate(over="ignore", under="ignore", divide="ignore", invalid="ignore"):
            phi0 = sys.phi(np.full(sys.size, -np.inf))
            s = max(0.0, float(np.max(-np.expm1(sys.phi(v) - v), initial=0.0)))
            t = 1.0 if s == 0 else 1.0 / (1.0 + s * float(np.max(np.exp(v - phi0), initial=0.0)))
        for scale in _directions(t, lambda: _log_growth(sys, v), lower=True):
            if not np.all(scale > 0):
                continue
            y = down(v + np.log(scale))
            if sys.is_checked_subsolution(y):
                return y
    return sys.phi_bounds(np.full(sys.size, -np.inf))[0]


def log_upper_bracket(sys: LogSystem, v: np.ndarray) -> np.ndarray | None:
    """`upper_bracket` in anchored logs: `v + ln κ + ln(1 + margin)`, CHECKED by
    `LogSystem.is_checked_supersolution`, or None."""
    v = np.asarray(v, dtype=float)
    if not np.all(np.isfinite(v)):
        return None
    with np.errstate(over="ignore", under="ignore", divide="ignore", invalid="ignore"):
        phi0 = sys.phi(np.full(sys.size, -np.inf))
        s = max(0.0, float(np.max(np.expm1(sys.phi(v) - v), initial=0.0)))
        gap = 1.0 if s == 0 else 1.0 - s * float(np.max(np.exp(v - phi0), initial=0.0))
    for scale in _directions(1.0 / gap if gap > 0 else np.inf, lambda: _log_growth(sys, v), lower=False):
        y = up(v + np.log(scale))
        if sys.is_checked_supersolution(y):
            return y
    return None


def band_of(charge_band: Any) -> tuple[np.ndarray, np.ndarray] | None:
    """`(lo, hi)` of a certified `ChargeBand`, or None when there is none (or it is undecided)."""
    if charge_band is None or not charge_band.certified:
        return None
    try:
        return charge_band.get()
    except ScfgError:  # Undecided (a check failed), or a solve that did not verify: no certified band
        return None


def band_systems(sys: LogSystem, prods: np.ndarray, band: tuple[np.ndarray, np.ndarray] | None
                 ) -> tuple[LogSystem, LogSystem]:
    """The priced-in system at the lower and the upper end of a charge band, anchored at `sys`'s
    anchors (so their states read in one frame); `(sys, sys)` without a band."""
    if band is None:
        return sys, sys
    lo, hi = band
    return (LogSystem(lo[prods], sys.C, sys.log_m, sys.n, sys.rule_of, sigma=sys.sigma),
            LogSystem(hi[prods], sys.C, sys.log_m, sys.n, sys.rule_of, sigma=sys.sigma))


def band_bracket(sys: LogSystem, prods: np.ndarray, band: tuple[np.ndarray, np.ndarray] | None,
                 v: np.ndarray, cyclic: bool) -> tuple[np.ndarray, np.ndarray | None]:
    """The checked bracket of one component in anchored logs, `(v_lo, v_hi)` (`v_hi` None when no checked
    supersolution was found), of the fixed point at EVERY charge of the band when one is given.

    The bracket is checked at the stored charge `γ̂` (`log_lower_bracket`, `log_upper_bracket`), then
    moved by the band's reach: with `δ_lo = max_p (ln γ̂(p) − ln γ̲(p))` and `δ_hi = max_p (ln γ̄(p) −
    ln γ̂(p))` (at least zero), `e^{−δ_lo} γ̂ ≤ γ̲ ≤ γ ≤ γ̄ ≤ e^{δ_hi} γ̂`, and the fixed point is
    nondecreasing in the charge and scales with it (I.9(e), I.18), so `e^{−δ_lo} Γ̄^lo(γ̂) ≤ Γ̄(γ) ≤
    e^{δ_hi} Γ̄^hi(γ̂)` (III.18(d)'s argument at one layer; IV.21(b))."""
    if cyclic:
        lo, hi = log_lower_bracket(sys, v), log_upper_bracket(sys, v)
    else:
        lo, hi = sys.phi_bounds(np.zeros(sys.size))
    if band is None:
        return lo, hi
    with np.errstate(invalid="ignore"):
        d_lo = max(0.0, float(np.max(up(sys.log_gamma - band[0][prods]), initial=0.0)))
        d_hi = max(0.0, float(np.max(up(band[1][prods] - sys.log_gamma), initial=0.0)))
    return down(lo - d_lo), (None if hi is None else up(hi + d_hi))


__all__ = [
    "LOOSE", "MARGINS", "REFINE", "band_bracket", "band_of", "band_systems", "log_lower_bracket",
    "log_upper_bracket", "lower_bracket", "upper_bracket",
]
