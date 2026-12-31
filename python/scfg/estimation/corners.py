"""The visit box of a sampled environment and its corner operators (VI.D12, VI.11, VI.12).

`visit_box` builds the box `𝔹_R` around the frequencies of the production counts; `_Corners` holds the
per-row fractional knapsacks over it (`Φ^up`, `Φ^dn`, `M_up`, `M_dn`), and the outward-rounded readings
`decide` checks (`_upper_operator`, `_lower_operator`, `_corner_bound`). The mathematics, the protocols and
the certification are in the docstring of `estimation.decision`, which re-exports these names.

## Implements
VI.D12, VI.11 (the box), VI.12 (the corner operators and matrices); G43.

## Scope
As `estimation.decision`'s.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

import numpy as np
import scipy.sparse as sp

from ..certify import U, down, up
from ..certify import gamma as rounding_gamma
from ..errors import InvalidArgument
from ..grammar import Grammar
from ..moves.inputs import read_grammar, real_number, require_skeleton
from .sharemap import given_counts

RADIUS_ROUNDING = 64 * 2.0**-53  # the radius formula (log, sqrt, divisions) is within this, relatively


@dataclass(frozen=True, eq=False)
class Box:
    """The visit-level box: frequencies, per-rule radius, the per-production bounds `[low, high]`, and the grammar
    whose productions they are."""

    visits: np.ndarray
    frequency: np.ndarray
    radius: np.ndarray
    low: np.ndarray
    high: np.ndarray
    grammar: Grammar | None = field(default=None, repr=False)


def visit_box(grammar: Grammar, counts: Any, delta: float) -> Box:
    """The box `𝔹_R` of VI.D12 around the frequencies of the production counts, at confidence `1 − delta`.

    `counts` are numbers of expansions, whole numbers (VI.11's radius is stated in the visits of a rule); a
    production a mapping does not name was applied 0 times."""
    grammar = read_grammar(grammar)
    delta = real_number(delta, "the confidence level delta")
    if not 0.0 < delta < 1.0:
        raise InvalidArgument(f"the confidence level delta must be in (0, 1), got {delta}")
    cnt = _expansions(grammar, counts)
    r = grammar.prod_rule
    visits = np.bincount(r, cnt, minlength=len(grammar.rules))
    n_tot = float(grammar.n.sum())
    with np.errstate(divide="ignore", invalid="ignore"):
        radius = np.where(
            visits > 0,
            np.sqrt((np.log(2 * n_tot) + np.log(visits) + np.log(visits + 1) - np.log(delta)) / (2 * visits)),
            np.inf,
        )
        radius = up(radius * up(1.0 + RADIUS_ROUNDING))  # VI.13(i): outward-rounded radii
        frequency = np.where(visits[r] > 0, cnt / visits[r], np.nan)
    f = np.nan_to_num(frequency, nan=0.0)
    low = np.clip(down(down(f) - radius[r]), 0.0, 1.0)  # outward: the box only grows
    high = np.clip(up(up(np.nan_to_num(frequency, nan=1.0)) + radius[r]), 0.0, 1.0)
    return Box(visits, frequency, radius, low, high, grammar)


def require_box(grammar: Grammar, box: Box) -> None:
    """Raise unless `box` is one of `grammar`'s skeleton."""
    if box.grammar is not None:
        require_skeleton(grammar, box.grammar, "the box (build it with visit_box(grammar, counts, delta))")
    if len(box.visits) != len(grammar.rules) or len(box.low) != len(grammar.productions):
        raise InvalidArgument("the box is one of another grammar: build it with visit_box(grammar, counts, delta)")


def _expansions(grammar: Grammar, counts: Any) -> np.ndarray:
    cnt = given_counts(grammar, counts)
    whole = np.rint(cnt)
    bad = np.flatnonzero(np.abs(cnt - whole) > 1e-12 * cnt)  # a rounding of a whole number is that number
    if bad.size:
        k = int(bad[0])
        raise InvalidArgument(f"counts: production {grammar.productions[k].key} was applied {cnt[k]} times, but VI.11's "
                              "box reads whole numbers of expansions: give the unweighted counts of the sample")
    return whole


class _Corners:
    """`Φ^up`/`Φ^dn` and `M_up`/`M_dn`: per-row fractional knapsacks over the box, every row at once."""

    def __init__(self, grammar: Grammar, gamma: np.ndarray, box: Box, maximise: bool, cut: bool = False):
        self.g, self.gamma, self.box, self.maximise = grammar, gamma, box, maximise
        self.refs = grammar.references(cut)  # G_cut's at a component-supplied charge (VI.12)
        self.cap = box.high - box.low
        self.spare = 1.0 - np.bincount(grammar.prod_rule, box.low, minlength=len(grammar.rules))

    def row_extreme(self, weight: np.ndarray) -> np.ndarray:
        """`max` (or `min`) over `q ∈ 𝔹_R` of `Σ_p q_p weight(p)`, per rule: fill the best weights first."""
        r = self.g.prod_rule
        order = np.lexsort((-weight if self.maximise else weight, r))  # by rule, best weight first (stable)
        add = _fill(r[order], self.cap[order], self.spare)
        q = self.box.low[order] + add
        return np.bincount(r[order], q * weight[order], minlength=len(self.g.rules))

    def operator(self, x: np.ndarray) -> np.ndarray:
        """`F(x)(R) = extreme_q Σ_p q_p (γ(p) + Σ_S c_p(S) x(S))`."""
        return self.row_extreme(self.gamma + self.refs @ x)

    def matrix(self) -> sp.csr_matrix:
        """`M[R,S] = extreme_q Σ_p q_p c_p(S)`, sparse: one knapsack per pair `(R, S)` with `S` referenced.

        For the pair, the productions of `R` that reference `S` are filled in order of `c_p(S)`; the
        others weigh nothing, and come last when maximising, first when minimising (where they take
        `min(spare, their room)` of the spare before any weighted production is filled).
        """
        g = self.g
        C = sp.csr_matrix(self.refs, dtype=float).tocoo()
        rule = g.prod_rule[C.row]
        n_rules = len(g.rules)
        pair = rule * n_rules + C.col
        order = np.lexsort((C.row, -C.data if self.maximise else C.data, pair))  # by pair, best first
        pair, prod, c = pair[order], C.row[order], C.data[order]
        groups, first = np.unique(pair, return_index=True)
        R, S = groups // n_rules, groups % n_rules
        spare = self.spare[R].copy()
        if not self.maximise:  # the productions of R that do not reference S are filled first
            room = np.bincount(g.prod_rule, self.cap, minlength=n_rules)[R] - np.add.reduceat(self.cap[prod], first)
            zero_weight = g.n[R] - np.diff(np.append(first, len(pair))) > 0
            spare = np.where(zero_weight, np.where(spare < 0, 0.0, np.maximum(spare - room, 0.0)), spare)
        group_of = np.repeat(np.arange(len(groups)), np.diff(np.append(first, len(pair))))
        add = _fill(group_of, self.cap[prod], spare)
        value = np.bincount(group_of, (self.box.low[prod] + add) * c, minlength=len(groups))
        return sp.csr_matrix((value, (R, S)), shape=(n_rules, n_rules))

    def charge_row(self) -> np.ndarray:
        """`d(R) = extreme_q Σ_p q_p γ(p)`."""
        return self.row_extreme(self.gamma)


def _fill(group: np.ndarray, cap: np.ndarray, spare: np.ndarray) -> np.ndarray:
    """The greedy fill of a fractional knapsack per group: items in the order given (grouped, each
    group contiguous), item `j` takes `min(cap_j, what is left of its group's spare)`, in turn."""
    starts = np.searchsorted(group, np.arange(len(spare)))
    sizes = np.bincount(group, minlength=len(spare))
    by_size = np.argsort(-sizes, kind="stable")  # the groups still filling at step j are a prefix
    left = np.asarray(spare, dtype=float).copy()
    add = np.zeros(len(cap))
    for j in range(int(sizes.max(initial=0))):
        active = by_size[: int(np.searchsorted(-sizes[by_size], -j, side="left"))]
        pos = starts[active] + j
        took = np.minimum(cap[pos], left[active])
        add[pos] = took
        left[active] -= took
    return add


def _knapsack_slack(corners: _Corners) -> np.ndarray:
    """Per rule, a bound on how far the float greedy fill's `q` can sit from the exact vertex: each
    of the `n_R` running subtractions of the spare (≤ 1) is off by at most one rounding, so every
    `|q̃_p − q_p| ≤ (n_R + 2) u`; summed against weights it is at most `n_R (n_R + 2) u · max w`."""
    n = corners.g.n.astype(float)
    return n * (n + 2) * U


def _top_weight(corners: _Corners, x: np.ndarray) -> np.ndarray:
    """Per rule, the largest weight `γ_x(p)` among its productions."""
    top = np.zeros(len(corners.g.rules))
    np.maximum.at(top, corners.g.prod_rule, corners.gamma + corners.refs @ x)
    return top


def _dot_rounding(corners: _Corners) -> np.ndarray:
    """Per rule, the relative rounding of the dot products of a row of `n_R` productions."""
    return 2.0 * rounding_gamma(2 * corners.g.n.astype(float) + 4)


def _upper_operator(up_c: _Corners, x: np.ndarray) -> np.ndarray:
    """An upper bound of the exact `Φ^up(x)` (outward: the knapsack slack and the dot products' rounding)."""
    value = up_c.operator(x)
    return up(up(value + _knapsack_slack(up_c) * _top_weight(up_c, x)) * up(1.0 + _dot_rounding(up_c)))


def _lower_operator(dn: _Corners, x: np.ndarray) -> np.ndarray:
    """A lower bound of the exact `Φ^dn(x)` (outward: the knapsack slack and the dot products' rounding),
    at least zero."""
    value = dn.operator(x)
    return np.maximum(down(down(value - _knapsack_slack(dn) * _top_weight(dn, x)) * down(1.0 - _dot_rounding(dn))),
                      0.0)


def _corner_bound(corners: _Corners, M: sp.csr_matrix, upper: bool) -> sp.csr_matrix:
    """`M_up` rounded up (`upper`) or `M_dn` rounded down, entry by entry, by the knapsack slack and
    the rounding of the dot product (the corner matrices as VI.13 checks them, outward)."""
    C = sp.csr_matrix(corners.refs, dtype=float)
    cmax = float(C.data.max(initial=1.0))
    M = sp.csr_matrix(M, copy=True)
    rows = np.repeat(np.arange(M.shape[0]), np.diff(M.indptr))
    slack = _knapsack_slack(corners)[rows] * cmax
    rel = _dot_rounding(corners)[rows]
    if upper:
        M.data = up(up(M.data + slack) * up(1.0 + rel))
    else:
        M.data = np.maximum(down(down(M.data - slack) * down(1.0 - rel)), 0.0)
    return M
