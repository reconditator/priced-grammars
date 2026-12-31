"""The remainder of a log table beyond its horizon, in logs: the tilt bound and the difference form.

`Tail` reads `Σ_{n>H} T^R_n` as the smaller of two readings: the size-tilt bound `Z_R(y) y^{−H}`
(I.D18; for `y > 1` below the tilt's radius of convergence, `Σ_{n>H} T_n ≤ y^{−H} Σ_n T_n y^n`) and
the difference from the table's total (`1` at order one, `Y_2` at order two), with a margin of
`ROUNDING` of the total where a stopping test reads it. A tail from `n ≤ H` is the tabulated sum `Σ_{m=n}^{H} T_m` plus that remainder.

## Implements
The tail bounds of I.D18 that V.31 and II.49 read.

## Scope
The tilt parameter `y` is the largest of `16, 8, 4, 2, 1.5, …, 1 + 2^{-10}` at which the tilted system
solves (a binary search over that ladder, about four solves per table); when none does only the
difference form remains. The margin `ROUNDING` is a judgement of the floats' rounding, not an
a-priori error bound (the tabulated entries come out of an `H`-deep convolution); nothing is
certified beyond what the floats show, and an a-priori tail bound is not implemented here.
"""

from __future__ import annotations

import math

import numpy as np

from ..errors import OutOfRange, Undecided
from .size_strata import SizeStrata
from .sums import largest_sizes, log_least_fixed_point, longest_per_rule

ROUNDING = 1e-13  # the margin of the difference form, relative to the table's total (Tail); not an a-priori bound
PLAIN_ROUNDING = 1e-15  # what the floats actually lose in the plain difference form, relative to the total


class Tail:
    """The remainder of one log table beyond the horizon, `Σ_{n>H} T^R_n`, in logs, as the smaller of two
    readings: the size-tilt bound `Z_R(y) y^{−H}` (I.D18; an upper bound, sharp when the tilt is strong)
    and the *difference form* `total_R − Σ_{n≤H} T^R_n` (exact in exact arithmetic). The difference form
    is raised by `ROUNDING · total_R` when a stopping test reads it (`outward=True`, the default): the
    margin is meant to cover the floats' rounding of the total and of the tabulated sum, so that reading
    is the floats' upper reading of the remainder (checked, not proved: the margin is not an a-priori
    bound), and the minimum of the two is one too. Its plain form (`outward=False`) is
    the best estimate of the remainder, `-inf` where the floats see none; `SizeTables.resolve_tails`
    makes it accurate where the class masses read it. When `Der(s)` is finite and the horizon has
    passed every rule's longest derivation the remainder is exactly zero (`-inf`).
    """

    UP = (2.0, 4.0, 8.0, 16.0)
    DOWN = tuple(1 + 2.0 ** (1 - k) for k in range(2, 12))

    def __init__(self, size_strata: SizeStrata, log_total: np.ndarray):
        self.size_strata = size_strata
        self.log_total = np.array(log_total, dtype=float)  # ln Σ_n T^R_n per rule
        self.longest = largest_sizes(size_strata.grammar)
        self.bounded = longest_per_rule(size_strata.grammar)  # per rule: the last size, inf on a cyclic reach
        log_a = size_strata.log_coefficient
        self.y, self.log_Z = 1.0, None
        if self.longest is not None:
            return  # finite: the tabulated tail is exact once the horizon passes the longest derivation
        # the largest solvable tilt gives the fastest-decaying bound; the tilted system solves exactly
        # for y below its radius of convergence, so a binary search over the ladder (descending) finds it in ~4 solves
        ladder = tuple(sorted(self.UP + self.DOWN, reverse=True))
        lo, hi = 0, len(ladder)  # ladder[lo] is the largest tried that failed (none yet), hi one past
        solved: dict[int, np.ndarray] = {}
        while lo < hi:
            mid = (lo + hi) // 2
            try:
                Z = log_least_fixed_point(size_strata.grammar, log_a + math.log(ladder[mid]))
            except Undecided:  # a tilt the floats cannot certify is not used (never read as solved)
                Z = None
            if Z is None:
                lo = mid + 1  # this y and every larger one fail
            else:
                solved[mid] = Z
                hi = mid  # this y solves; a larger one may too
        if lo < len(ladder):
            self.y, self.log_Z = ladder[lo], solved[lo]

    def _at_horizon(self, key: str, compute):
        """A per-horizon memo of the reductions over the table (`log_sums` is a full pass each time)."""
        cache = self.__dict__.setdefault("_memo", {})
        H = self.size_strata.horizon
        if cache.get("H") != H:
            cache.clear()
            cache["H"] = H
        if key not in cache:
            cache[key] = compute()
        return cache[key]

    def log_difference(self, outward: bool = True) -> np.ndarray:
        """`ln(total_R − Σ_{n≤H} T^R_n)` per rule; with `outward`, plus `ROUNDING · total_R`.

        The floats know `total_R` (a Newton solve to a relative `1e-14`), and the tabulated sum is a
        log-sum over `H` terms whose entries come out of an `H`-deep convolution; the margin
        `ROUNDING = 1e-13` of the total is taken to cover those errors (a remainder below the rounding
        floor would otherwise read as zero, and a stopping test's tail as too small). It is a margin
        checked against the floats, not an a-priori bound. The plain reading is `-inf` where the floats
        see no remainder.
        """
        def compute() -> np.ndarray:
            tabulated = self.size_strata.log_sums(0, self.size_strata.horizon + 1)
            with np.errstate(divide="ignore", invalid="ignore"):
                gap = np.minimum(tabulated - self.log_total, 0.0)
                return np.where(gap < 0, np.log(-np.expm1(gap)), -np.inf)

        difference = self._at_horizon("difference", compute)
        if outward:
            difference = np.logaddexp(difference, math.log(ROUNDING))
        return self.log_total + difference

    def log_tilt(self) -> np.ndarray | None:
        """`ln Z_R(y) − H ln y`, the tilt bound per rule, or None when no tilt solves."""
        if self.log_Z is None:
            return None
        return self.log_Z - self.size_strata.horizon * math.log(self.y)

    def log_remainders(self, outward: bool = True) -> np.ndarray:
        """`ln Σ_{n > H} T^R_n` at the current horizon `H`, for every rule: the smaller reading."""
        H = self.size_strata.horizon
        if self.longest is not None and int(self.longest.max()) <= H:
            return np.full(len(self.size_strata.grammar.rules), -np.inf)
        difference = self.log_difference(outward)
        tilt = self.log_tilt()
        out = difference if tilt is None else np.minimum(difference, tilt)
        return np.where(self.bounded <= H, -np.inf, out)  # a rule of bounded size: nothing beyond it

    def log_remainder(self, rule: str, outward: bool = True) -> float:
        """`ln Σ_{n > H} T^R_n` at one rule: the entry of `log_remainders(outward)`."""
        return float(self.log_remainders(outward)[self.size_strata.grammar.rule_index(rule)])

    def log_beyond(self, rule: str, n: int, outward: bool = True) -> float:
        """`ln Σ_{m ≥ n} T^R_m`: the tabulated part `m ≤ H` plus the remainder."""
        if n > self.size_strata.horizon + 1:
            raise OutOfRange(f"the tables reach size {self.size_strata.horizon}, not {n}")
        return float(np.logaddexp(self.size_strata.log_sum(rule, n, self.size_strata.horizon + 1), self.log_remainder(rule, outward)))

    def log_beyonds(self, n: int, outward: bool = True) -> np.ndarray:
        """`ln Σ_{m ≥ n} T^R_m` for every rule at once."""
        if n > self.size_strata.horizon + 1:
            raise OutOfRange(f"the tables reach size {self.size_strata.horizon}, not {n}")
        return np.logaddexp(self.size_strata.log_sums(n, self.size_strata.horizon + 1), self.log_remainders(outward))

