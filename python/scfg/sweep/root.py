"""The one root finder of the sweep: `monotone_root`, safeguarded Newton on an increasing function.

Every root the sweep solves is the root of an increasing function in a bracket: the ramp's class
masses at a given normaliser and the normaliser itself (V.27(b)), the least repeat's water level and
its class masses (V.28(c)), the strength (V.D15), and the root `ln κ_𝒥` of the truncation
certificate (V.D16). Each is found by this one routine: a Newton step where it lands strictly inside
the bracket and makes progress, a bisection otherwise, side by side for an array of independent
equations.

## Implements
The root finding of V.D14 and V.27(b) (the stationarity form), V.D15 (the strength), V.28(c) (the
water level) and V.D16 (`κ_𝒥`).

## Scope
Floating point; each caller sets its own tolerances (`ftol`, `narrow`) and step budget, and reads
the final bracket.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

import numpy as np


@dataclass(frozen=True, eq=False)
class Root:
    """What `monotone_root` found: the last point read `x`, the final bracket `lo, hi`, and what `F`
    returned beside its value and slope at `x` (`aux`)."""

    x: Any
    lo: Any
    hi: Any
    aux: Any


def _where(condition: Any, a: Any, b: Any) -> Any:
    return np.where(condition, a, b) if np.ndim(condition) else (a if condition else b)


def monotone_root(F: Callable[[Any], tuple[Any, Any, Any]], lo: Any, hi: Any, *,
                  narrow: Callable[[Any, Any, Any], bool], start: Any = None, ftol: float = 0.0,
                  steps: int = 200) -> Root:
    """The root of an increasing `F` bracketed by `lo` and `hi`: safeguarded Newton, or bisection.

    `F(x)` returns `(value, slope, aux)`; `x` is a float, or an array of independent equations solved
    side by side. From `start` (default the midpoint) each step reads `F(x)` and stops when every
    `|value| < ftol`; else it moves the bracket's end on `x`'s side to `x` (`lo` where the value is
    negative, `hi` elsewhere) and stops when `narrow(lo, hi, x)`; else the next `x` is the Newton step
    `x − value/slope` where that lands strictly inside the bracket, the midpoint otherwise (always,
    when `slope` is None, or when the previous step did not halve `|value|`: Newton's method can
    zig-zag inside the bracket on a steep, curved `F`; or when the Newton step is longer than half
    the step before last: it creeps down an exponential slope, `|value|` falling by `e` per step while
    `x` moves one unit). An equation already within `ftol` keeps its
    `x`, its bracket closed on it (its Newton step would land on the bracket's end it has just
    become, and a bisection would move it off its root). At most `steps` reads.
    """
    x = 0.5 * (lo + hi) if start is None else start
    read = aux = None
    last = np.inf  # |F| at the previous read
    moved = before = np.inf  # |x| moved by the last step and by the one before it
    for _ in range(steps):
        read = x
        value, slope, aux = F(x)
        size = np.abs(value)
        settled = size < ftol
        if np.all(settled):
            break
        below = value < 0
        lo, hi = _where(below | settled, x, lo), _where(below & ~settled, hi, x)
        if narrow(lo, hi, x):
            break
        midpoint = 0.5 * (lo + hi)
        if slope is None:
            following = midpoint
        else:
            with np.errstate(divide="ignore", invalid="ignore"):
                step = x - value / slope
            # Newton's step where it lands inside the bracket, the last one at least halved |F|, and it
            # is at most half the step before last (else Newton creeps: down an exponential slope it
            # cuts |F| by `e` per step while moving `x` by one unit, and exhausts `steps` far from the
            # root; the bisection then keeps the bracket halving every second step at worst)
            creeping = np.abs(step - x) > 0.5 * before
            following = _where((step > lo) & (step < hi) & ~(size > 0.5 * last) & ~creeping, step, midpoint)
        following = _where(settled, x, following)  # an equation already solved stays where it is
        before, moved = moved, np.abs(following - x)
        x = following
        last = size
    return Root(read, lo, hi, aux)
