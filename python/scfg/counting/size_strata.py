"""The size strata: one recursion over the sizes, filled size by size in three semirings.

`SizeStrata` holds `T^R_n = Σ_{p∈R} a_p [z^{n−1}] Π_i T^{S_i}(z)` for every rule to a growing horizon
(II.24): exact Python integers (`exact=True`, the enumeration's counting sequence), logarithms of positive
floats (the size law, the collision size strata, the counting sequence in logs) or min-plus costs (the least cost
of a derivation of each size, which the probability order reads). Every mode is filled vectorised
over every (production, child) pair: a suffix product of the children's series per production turns
the inner sum into one convolution coefficient. `counting_sequence` is the exact count of the derivations of
each size from the start.

## Implements
II.24 (the recursion), II.D8 (size strata), II.47 (the counting sequence and the size law as tables).

## Scope
Exact counts only in `exact=True` (and `counting_sequence`); the log mode underflows nothing (a size stratum of
`e^{-10000}` is represented), the float views elsewhere do. See `scfg.counting`.
"""

from __future__ import annotations

import operator
from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..errors import InvalidArgument, OutOfRange
from ..grammar import Grammar
from ..maps import refuse_nan
from ..systems import log_row_sum


def _lse(a: np.ndarray, axis: int | None = None) -> np.ndarray | float:
    """`ln Σ e^a` with `-inf` for an empty or all-`-inf` reduction."""
    if a.size == 0:
        return -np.inf if axis is None else np.full(a.shape[:axis] + a.shape[axis + 1:], -np.inf)
    return np.logaddexp.reduce(a, axis=axis)


def _integer_rule_total(terms: np.ndarray, rule_of: np.ndarray, n_rules: int) -> np.ndarray:
    out = np.zeros(n_rules, dtype=object)
    np.add.at(out, rule_of, terms)
    return out


def _least_rule_total(terms: np.ndarray, rule_of: np.ndarray, n_rules: int) -> np.ndarray:
    least = np.full(n_rules, np.inf)
    np.minimum.at(least, rule_of, terms)
    return least


def _sum(x: np.ndarray, axis: int) -> np.ndarray:
    return np.sum(x, axis=axis)


def _least(x: np.ndarray, axis: int) -> np.ndarray:
    return np.min(x, axis=axis)


@dataclass(frozen=True)
class _Semiring:
    """What `SizeStrata` adds and multiplies with: `total` reduces an axis, `rule_total` sums the terms
    of each rule's productions, `times` is the product, `zero` and `one` their units."""

    zero: Any
    one: Any
    dtype: Any
    times: Callable[[Any, Any], Any]
    total: Callable[..., np.ndarray]
    rule_total: Callable[[np.ndarray, np.ndarray, int], np.ndarray]


_EXACT = _Semiring(0, 1, object, operator.mul, _sum, _integer_rule_total)
_LOG = _Semiring(-np.inf, 0.0, float, operator.add, _lse, log_row_sum)  # positive floats as logarithms
_MIN_PLUS = _Semiring(np.inf, 0.0, float, operator.add, _least, _least_rule_total)


class SizeStrata:
    """One table `T^R_n = Σ_{p∈R} a_p [z^{n−1}] Π_i T^{S_i}(z)` for every rule, to a growing horizon.

    The same recursion in three semirings. `exact=True`: `coefficient[p] = a_p` are Python ints and
    the table holds exact counts (the enumeration's tables). `exact=False`: the table holds
    `ln T^R_n` (`-inf` for zero). `minplus=True` (with `exact=False`, `log_coefficient` the costs):
    the min-plus tables `T^R_n = min_{p∈R} (c_p + min over splits of Σ_i T^{S_i}_{n_i})` (`+inf` for
    no derivation) — the least cost of a derivation of `(R, n)`, read by the probability order.
    Every mode is filled size by size, vectorised over every (production, child) pair.
    `table(rule)[n]` is the value at size `n` (index 0 unused). `extend(horizon)` fills further
    sizes; nothing is recomputed. `suffix(p, j)` is the series of the children `j, j+1, …` of
    production `p` (their convolution), which the unranking of `enumeration/canonical.py` walks.
    """

    def __init__(self, grammar: Grammar, coefficient: Any, exact: bool, horizon: int = 0,
                 log_coefficient: np.ndarray | None = None, minplus: bool = False):
        if minplus and (exact or log_coefficient is None):
            raise InvalidArgument("the min-plus mode needs exact=False and the costs as log_coefficient")
        self.grammar = grammar
        self.exact = exact
        self.minplus = minplus
        self.coefficient = list(coefficient)
        self._semiring = _EXACT if exact else (_MIN_PLUS if minplus else _LOG)
        with np.errstate(divide="ignore"):
            self._log_coef = None if exact else (
                np.log(np.asarray(self.coefficient, dtype=float)) if log_coefficient is None
                else np.array(log_coefficient, dtype=float))
        if not exact:
            refuse_nan(self._log_coef, "the coefficients of the size strata")
        # the coefficient in the semiring's own terms: the integer itself, its log, or the cost
        self._coef = np.array(self.coefficient, dtype=object) if exact else self._log_coef
        self.horizon = 0
        g = grammar
        children = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
        self._children = children
        # the (production, child j) pairs; pair (p, j) holds the series of children j..r−1 of p
        pair_prod, pair_child, pair_level = [], [], []
        self._first_pair = np.full(len(g.productions), -1, dtype=np.int64)
        for p, kids in enumerate(children):
            if kids:
                self._first_pair[p] = len(pair_prod)
            for j, child in enumerate(kids):
                pair_prod.append(p)
                pair_child.append(child)
                pair_level.append(len(kids) - 1 - j)  # 0 at the last child
        self._pair_child = np.array(pair_child, dtype=np.int64)
        self._pair_level = np.array(pair_level, dtype=np.int64)
        self._pair_next = np.arange(1, len(pair_prod) + 1, dtype=np.int64)  # (p, j+1) follows (p, j)
        self._leaf = np.array([not kids for kids in children], dtype=bool)
        self._T = self._zeros((len(g.rules), 1))
        self._S = self._zeros((len(pair_prod), 1))
        self.extend(horizon)

    def _zeros(self, shape: tuple[int, ...]) -> np.ndarray:
        return np.full(shape, self._semiring.zero, dtype=self._semiring.dtype)

    def _grow(self, a: np.ndarray, size: int) -> np.ndarray:
        if a.shape[1] >= size:
            return a
        out = self._zeros((a.shape[0], size))
        out[:, : a.shape[1]] = a
        return out

    @property
    def log_coefficient(self) -> np.ndarray | None:
        """The coefficient in logs as the tables read it (the costs in min-plus mode; None when exact):
        what the tail bound and `SizeTables.log_probabilities` read."""
        return self._log_coef

    def table(self, rule: str) -> np.ndarray:
        """`T^R_n` (exact) or `ln T^R_n` (log mode) for `n = 0, …, horizon`."""
        return self._T[self.grammar.rule_index(rule)]

    @property
    def tables(self) -> np.ndarray:
        """Every rule's table at once: shape `(rules, horizon + 1)`, rules in grammar order."""
        return self._T

    def suffix(self, p: int, j: int) -> np.ndarray:
        """`[z^m] Π_{i ≥ j} T^{S_i}(z)` for `m = 0, …, horizon`, children of production `p` from `j` on."""
        if j == len(self._children[p]):
            one = self._zeros((self.horizon + 1,))
            one[0] = self._semiring.one
            return one
        return self._S[self._first_pair[p] + j]

    def extend(self, horizon: int) -> None:
        """Fill sizes `horizon_old + 1, …, horizon` in order; each reads sizes below it only."""
        if horizon <= self.horizon:
            return
        size = horizon + 1
        self._T = self._grow(self._T, size)
        self._S = self._grow(self._S, size)
        for n in range(self.horizon + 1, size):
            self._step(n)
        self.horizon = horizon

    def _step(self, n: int) -> None:
        """Size `n` of every rule and pair at once: the children carry `n − 1` nodes in all, split
        between child `j` and the children after it (pair `(p, j)` reads `(p, j + 1)`)."""
        sr, m = self._semiring, n - 1
        T, S = self._T, self._S
        last = self._pair_level == 0
        S[last, m] = T[self._pair_child[last], m]
        a = np.arange(m + 1)
        for level in range(1, int(self._pair_level.max(initial=0)) + 1):
            pairs = np.flatnonzero(self._pair_level == level)
            if not len(pairs):
                continue
            A = T[self._pair_child[pairs][:, None], a[None, :]]
            B = S[self._pair_next[pairs][:, None], (m - a)[None, :]]
            S[pairs, m] = sr.total(sr.times(A, B), axis=1)
        children = S[np.maximum(self._first_pair, 0), m] if len(S) else self._zeros(self._leaf.shape)
        terms = np.where(self._leaf, self._coef if m == 0 else sr.zero, sr.times(self._coef, children))
        T[:, n] = sr.rule_total(terms, self.grammar.prod_rule, T.shape[0])

    def partial_sum(self, rule: str, below: int) -> Any:
        """`Σ_{n < below} T^R_n` (exact mode; needs `below − 1 ≤ horizon`)."""
        self._check(0, below)
        return self.table(rule)[:below].sum()

    def log_sum(self, rule: str, start: int, stop: int) -> float:
        """`ln Σ_{start ≤ n < stop} T^R_n` (log mode; `-inf` for an empty or zero range)."""
        self._check(start, stop)
        return float(_lse(self.table(rule)[start:stop]))

    def log_sums(self, start: int, stop: int) -> np.ndarray:
        """`ln Σ_{start ≤ n < stop} T^R_n` for every rule at once (log mode)."""
        self._check(start, stop)
        return _lse(self._T[:, start:stop], axis=1)

    def _check(self, start: int, stop: int) -> None:
        if min(start, stop) < 0:  # a slice would count it from the end of the table
            raise OutOfRange(f"a size is at least 0, got {min(start, stop)}")
        if stop - 1 > self.horizon:
            raise OutOfRange(f"the tables reach size {self.horizon}, not {stop - 1}")


def counting_sequence(grammar: Grammar, horizon: int) -> list[int]:
    """`|Der_n(s)|` for `n = 0, …, horizon` from the start: the number of derivations of each size, exact."""
    from ..sample import whole_number

    horizon = whole_number(horizon, "the horizon")
    return [int(d) for d in SizeStrata(grammar, [1] * len(grammar.productions), True, horizon).table(grammar.start)]
