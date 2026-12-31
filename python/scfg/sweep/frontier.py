"""The frontier search of a sweep stage: the least qualifying `𝒥` (V.D16, with its truncation certificate).

A frontier `𝒥` qualifies at the stage ending at count `N` when the budget is attainable in `F_𝒥(P)`
and the truncation certificate's gap is within the tolerance `ε_tr` (the sweep's `eta`) at the strength the search takes (`λ_hi`, the
upper end of the strength bracket: `gap_𝒥(λ_hi, ς^c_𝒥(λ_hi)) ≤ ε_tr`), the strength of the law drawn, at
which the certificate is valid (V.29(c) holds at every strength). V.D16 reads the gap at the least strength
`λ_j(𝒥) ≤ λ_hi`; the two readings agree as the bracket closes, and the one at `λ_hi` is the more conservative
wherever the certificate is nondecreasing in the strength (its factors `λ`, `e^{λB}` and `κ°_𝒥` are; for
`κ_𝒥` it is not claimed).
`FrontierSearch` doubles `𝒥` until a frontier qualifies and bisects for the least one; with `verify_least_frontier` every smaller `𝒥` is checked.

## Implements
V.D16 (the frontier), V.28(c) (the cap at `largest size + 1` on a finite `Der(s)`), G79 (the refusal
past `max_frontier` names the numbers).

## Scope
The bisection finds the least `𝒥` when qualification is monotone in `𝒥` (the tail clause is; the
strength clause is not claimed monotone, V.20(c)); the stage records which search was run. On a finite `Der(s)`
whose budget is out of reach at the cap the search has tried the doublings only: at the cap every size has its own
class, so no frontier reaches a budget the cap does not (`F_𝒥(P) ⊆ F(P)`), and the stage law is the fallback.
"""

from __future__ import annotations

from typing import TYPE_CHECKING

from ..errors import Refused
from .ramp import Ramp, Truncation, truncation

if TYPE_CHECKING:
    from .sweep import Sweep

DOUBLING = "doubling-bisection: the least 𝒥 when qualification is monotone in 𝒥"
EXHAUSTIVE = "exhaustive: every smaller 𝒥 checked"
CAP = "the cap: the budget is out of reach where every size has its own class, so at every 𝒥"


class FrontierSearch:
    """The least `𝒥` at which the budget is attainable in `F_𝒥(P)` and `gap_𝒥(λ_j(𝒥), ς^c_𝒥) ≤ ε_tr` (V.D16),
    for the stage ending at count `N`: `run()` returns `(𝒥, ramp, search)`,
    `search` the words for how `𝒥` was found (`DOUBLING`, `EXHAUSTIVE` or `CAP`). The gap is read at the strength
    bracket's upper end `λ_hi ≥ λ_j(𝒥)`, the strength of the law drawn (see the module docstring: the more
    conservative reading wherever the certificate is nondecreasing in the strength).

    `𝒥` runs up to the cap: `largest size + 1` when `Der(s)` is finite (there `F_𝒥 = F` and nothing
    is truncated; a None ramp at the cap means the fallback), else `max_frontier`, past which the
    stage is refused with the numbers of the last attempt. The search doubles `𝒥` until a frontier
    qualifies and bisects for the least one (with `verify_least_frontier`, every smaller `𝒥` is then
    checked). Each strength search starts its bracket from the last strength found (`guess`).
    """

    def __init__(self, sweep: Sweep, N: int, n_j: int, history: tuple):
        self.sweep, self.N, self.n_j, self.history = sweep, N, n_j, history
        self.cap = sweep.largest_size + 1 if sweep.finite else sweep.max_frontier
        self.guess: float | None = None

    def attempt(self, frontier: int) -> tuple[Ramp | None, Truncation | None]:
        """The strength at `𝒥` and its truncation certificate; `(None, None)` when the budget is out of
        reach in `F_𝒥(P)`."""
        sw = self.sweep
        ramp = sw.strength_at(frontier, self.N, self.n_j, self.history, self.guess)
        if ramp is None:
            return None, None
        self.guess = ramp.strength
        return ramp, truncation(ramp, self.history, self.N, sw.eta)

    def qualifies(self, frontier: int) -> Ramp | None:
        """The ramp at `frontier` when the budget is attained there within the tolerance, else None."""
        ramp, cert = self.attempt(frontier)
        return ramp if ramp is not None and cert.within else None

    def run(self) -> tuple[int, Ramp | None, str]:
        """`(𝒥, ramp, search)`: the least frontier that qualifies, its ramp, and how it was found."""
        ramp = self.qualifies(1)
        if ramp is not None:
            return 1, ramp, EXHAUSTIVE
        lo, hi = 1, min(2, self.cap)
        ramp = self.qualifies(hi)
        while ramp is None:  # doubling
            if hi >= self.cap:
                if self.sweep.finite:
                    return self.cap, None, CAP
                raise self.refusal()
            lo, hi = hi, min(2 * hi, self.cap)
            ramp = self.qualifies(hi)
        while hi - lo > 1:  # bisection
            mid = (lo + hi) // 2
            candidate = self.qualifies(mid)
            if candidate is None:
                lo = mid
            else:
                hi, ramp = mid, candidate
        if not self.sweep.verify_least_frontier:
            return hi, ramp, DOUBLING
        if all(self.qualifies(frontier) is None for frontier in range(1, hi)):
            return hi, ramp, EXHAUSTIVE
        least = next(frontier for frontier in range(1, hi) if self.qualifies(frontier) is not None)
        return least, self.qualifies(least), EXHAUSTIVE

    def refusal(self) -> Refused:
        """No frontier up to the cap qualifies: the refusal, with the numbers of an attempt at the cap."""
        sw, frontier = self.sweep, self.cap
        last, cert = self.attempt(frontier)
        found = ("the budget is not attainable in F_𝒥(P)" if last is None else
                 f"strength λ={last.strength:.6g}, ln κ^run={cert.log_density_ratio:.6g}, "
                 f"ln ς^c_𝒥={cert.log_tail_staleness_bound:.6g}, gap_𝒥={cert.gap:.3g}")
        return Refused(
            f"no frontier up to max_frontier={frontier} qualifies at count {self.N} (budget {sw.budget}, "
            f"tolerance eta={sw.eta}): at frontier={frontier} {found}; "
            "the frontier grows linearly in the count on such a reach (G79)"
        )
