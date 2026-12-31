"""The distance of a corpus total to the normal law, read from the pricing before any draw (VI.46, G40).

A corpus of `n ≥ 1` derivations drawn independently from a pricing (the data model) gives each derivation the
value `X^f(τ) = Σ_{u∈τ} f_{p_u}` of a statistic `f` (II.D3). With `φ = φ^f(s)` its mean, `σ² = Var X^f_s > 0` its
variance and `cum_4 = cum^f_4(s)` its fourth cumulant from the start, the corpus total centred and scaled,
`(Σ_{i≤n} X^f(τ_i) − nφ)/(σ√n)`, lies within Kolmogorov distance (the largest gap between the two distribution
functions)

    (21/4)·√(3 + cum_4/σ⁴)/√n

of the standard normal law, at every `n ≥ 1`. The three numbers solve II.5's and II.7's linear systems
(`measure.statistic_mean`, `measure.statistic_variance`, `measure.cumulant(priced, 4)`), so the bound is read
from the pricing alone, before any derivation is drawn: `NormalBound.at(n)` is the bound at a corpus size and
`NormalBound.corpus_size(ε)` the least corpus size at which it is at most `ε`. The constant `21/4` is the universal
Berry–Esseen constant the bound is proved with (VI.46). The bound is above one, and
says nothing, until `n > (441/16)·(3 + cum_4/σ⁴)`.

`3 + cum_4/σ⁴` is the fourth standardised moment `𝔼(X − φ)⁴/σ⁴`, which is at least one; the bound comes from
VI.46's first bound `(21/4)·𝔼|X − φ|³/(σ³√n)` and `𝔼|X − φ|³ ≤ σ³√(3 + cum_4/σ⁴)` (Cauchy–Schwarz). The first bound
reads the third absolute moment, which no linear system gives; it is not computed here.

## Implements
VI.46's second bound (`(21/4)·√(3 + cum^f_4(s)/σ⁴)/√n`), read from the pricing of the law the corpus is drawn from
(Lean `PricedGrammars.Book.ChapterVI.kolmogorovDist_corpusTotal_le_and_cumulantVector`,
`PricedGrammars.Book.ChapterVI.isDataSample_kolmogorovDist_corpusTotal_le_shareLaw`); G40's second sentence.

## Scope
Reads a priced grammar (its pricing output; at a cut pricing, its cut law's rows, as every reading of
`measure.moments`) and returns numbers; nothing is drawn and nothing is installed. A subcritical law held as rows
is read by importing it first (IMPORT); a law beyond the safe set has no bound here. The statistic is read as in
`measure.moments` (`None` the pricing's charge, `"size"`, or one value per production). A statistic of zero
variance from the start is refused (`Refused`: VI.46 assumes `σ² > 0`). Floating point: the cumulant's digits are
those of II.7's solve (`measure.cumulant`).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import numpy as np

from ..errors import InvalidArgument, Refused
from . import common
from .moments import cumulant, statistic_mean, statistic_variance

BERRY_ESSEEN = 21 / 4  # the universal constant of VI.46's bounds
LARGEST = int(np.finfo(float).max)  # corpus sizes are read up to the largest double


@dataclass(frozen=True)
class NormalBound:
    """VI.46's bound at one statistic and start: `rule` the start, `mean` `φ^f(s)`, `variance` `σ² > 0`,
    `fourth_cumulant` `cum^f_4(s)`, `standardised_fourth_moment` `3 + cum_4/σ⁴` (at least one). The last is computed in
    the unit of the largest value of the statistic and is all the bound reads; of a statistic so small that `σ²` or
    `cum_4` lies below the smallest double, those two are printed as 0."""

    rule: str
    mean: float
    variance: float
    fourth_cumulant: float
    standardised_fourth_moment: float

    def at(self, n: int) -> float:
        """`(21/4)·√(3 + cum_4/σ⁴)/√n`: the Kolmogorov distance of the centred, scaled total of `n` derivations to
        the standard normal law is at most this (VI.46); above one it says nothing. The least double at or
        above the bound's value."""
        square = self._square() / _size(n)
        bound = math.sqrt(square)
        while Fraction(bound) ** 2 < square:
            bound = math.nextafter(bound, math.inf)
        while Fraction(lower := math.nextafter(bound, 0.0)) ** 2 >= square:
            bound = lower
        return bound

    def _square(self) -> Fraction:
        """`(441/16)·(3 + cum_4/σ⁴)`, the square of the bound at `n = 1`, exact in the number held."""
        return Fraction(BERRY_ESSEEN) ** 2 * Fraction(self.standardised_fourth_moment)

    def corpus_size(self, epsilon: float) -> int:
        """The least corpus size `n` with `at(n) ≤ epsilon`: `⌈(441/16)·(3 + cum_4/σ⁴)/ε²⌉`, in
        exact arithmetic."""
        epsilon = common.real(epsilon, "epsilon")
        if not epsilon > 0:
            raise InvalidArgument(f"epsilon: a positive distance, got {epsilon!r}")
        n = max(1, math.ceil(self._square() / Fraction(epsilon) ** 2))
        if n > LARGEST:
            raise InvalidArgument(f"epsilon: {epsilon!r} asks for a corpus size past the largest double (1.8e308); "
                                  "give a larger distance")
        return n


def _size(n: Any) -> int:
    if isinstance(n, bool) or not isinstance(n, (int, np.integer)) or not 1 <= n <= LARGEST:
        raise InvalidArgument(f"n: a corpus size, an integer at least one (and at most 1.8e308), got {n!r}")
    return int(n)


def _rounding(priced: Any, f: np.ndarray) -> np.ndarray:
    """How large `Var X^f_R` can come out, by rounding alone, for a statistic whose variance is zero: the variance
    system `(I − M) var = Var_R(y)` at row spreads the size of the rounding of `y_p = f_p + Σ_S c_p(S) φ^f(S)`."""
    g, C = priced.grammar, priced.grammar.C_sparse

    def solve(values: np.ndarray) -> np.ndarray:
        return common.solved(priced, common.row_mean(priced, values))

    root = np.exp(0.5 * common.log_output(priced))  # weighs an error before it is squared, as `common.row_covariance`
    size = np.abs(f)
    error = 16 * np.finfo(float).eps * (size + C @ solve(size))  # of one evaluation of y
    error = error + C @ solve(error)  # and of the means it reads
    return 4 * common.solved(priced, common.row_sum(g, (root * error) ** 2))


def normal_bound(priced: Any, statistic: Any = None, start: str | None = None) -> NormalBound:
    """VI.46's bound for the corpus total of `statistic` from `start` (the grammar's start when None), read from
    `priced`'s pricing before any draw; refused when the statistic's variance from `start` is zero, or so small that
    rounding alone could give it."""
    g = priced.grammar
    s = common.start_index(g, start)
    f = common.statistic(priced, statistic)
    # the bound is the same in every unit: small values are read where the largest is one, so that no square underflows
    unit = min(float(np.max(np.abs(f))), 1.0) or 1.0
    f = f / unit
    mean = float(statistic_mean(priced, f).array[s])
    var = float(statistic_variance(priced, f).array[s])
    if not var > _rounding(priced, f)[s]:
        raise Refused(f"VI.46 reads a statistic of positive variance; from {g.rules[s]!r} it is {var * unit * unit!r}, "
                      "zero to within rounding: the statistic takes one value on the derivations, or nearly")
    cum4 = float(cumulant(priced, 4, f).array[s])
    return NormalBound(rule=str(g.rules[s]), mean=mean * unit, variance=var * unit**2, fourth_cumulant=cum4 * unit**4,
                       standardised_fourth_moment=max(3.0 + cum4 / var / var, 1.0))  # at least one for every law


def normal_distance_bound(priced: Any, n: int, statistic: Any = None, start: str | None = None) -> float:
    """`(21/4)·√(3 + cum^f_4(s)/σ⁴)/√n` (VI.46): `normal_bound(priced, statistic, start).at(n)`."""
    return normal_bound(priced, statistic, start).at(_size(n))
