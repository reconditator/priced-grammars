"""The stage clock (V.D9): geometric checkpoints, fixed with the run, reading no draw.

Checkpoints `N_0 ≥ 1`, `N_{j+1} = ⌈e N_j⌉` (checkpoints with slack `Δ = 1`). Stage `0` is the draws
`1 ≤ i ≤ N_1`; stage `j ≥ 1` is the draws `N_j < i ≤ N_{j+1}`; stage `j` has `n_j` draws
(`n_0 = N_1`, `n_j = N_{j+1} − N_j`) and ends at the count `N_{j+1}`; its certified size is
`n̲_j = ⌈e N_j⌉ − N_j`.

## Implements
V.D9(a), (f) with the geometric rule.

## Scope
Only the geometric clock; a clock with other slack is not offered. `⌈e N⌉` is exact at every count: `e N` is bracketed by
fractions until both ends lie between the same two integers. A checkpoint past the largest double is refused, since the
stages read their counts in floats.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass, field

from ..errors import InvalidArgument
from ..sample import whole_number


@dataclass
class Clock:
    """`N_{j+1} = ⌈e N_j⌉` from `N_0 = n0`; checkpoints are computed on demand and kept."""

    n0: int = 1
    _checkpoints: list[int] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        self.n0 = whole_number(self.n0, "the first checkpoint n0", least=1)
        self._checkpoints = [self.n0]

    def checkpoint(self, j: int) -> int:
        """`N_j`."""
        j = whole_number(j, "a stage")
        while len(self._checkpoints) <= j:
            self._checkpoints.append(_next(self._checkpoints[-1]))
        return self._checkpoints[j]

    def end(self, j: int) -> int:
        """The count at which stage `j` ends: `N_{j+1}`."""
        return self.checkpoint(j + 1)

    def first(self, j: int) -> int:
        """The first count of stage `j`: `1` at stage 0, else `N_j + 1`."""
        return 1 if j == 0 else self.checkpoint(j) + 1

    def draws(self, j: int) -> int:
        """`n_j`, the number of draws of stage `j`."""
        return self.end(j) - self.first(j) + 1

    def certified_size(self, j: int) -> int:
        """`n̲_j = ⌈e N_j⌉ − N_j`."""
        return _next(self.checkpoint(j)) - self.checkpoint(j)

    def stage_of(self, count: int) -> int:
        """The stage containing draw `count ≥ 1`."""
        count = whole_number(count, "a draw count", least=1)
        j = 0
        while self.end(j) < count:
            j += 1
        return j


def _next(count: int) -> int:
    """`⌈e N⌉`, exact: with `s_k = Σ_{i≤k} 1/i!`, `s_k < e < s_k + 1/(k·k!)`, and `e N` is no integer."""
    k, factorial, total = 1, 1, 2  # total = k! s_k
    while True:
        k += 1
        factorial *= k
        total = total * k + 1
        below = total * count // factorial
        if (total * k + 1) * count // (factorial * k) == below:
            break
    if below >= sys.float_info.max:
        raise InvalidArgument("the stage clock's next checkpoint is past the largest double; start it at a smaller n0")
    return below + 1
