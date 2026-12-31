"""The stage certificate `cert_Q(x)` (V.19, G24): a finite computation from row bounds, safe under rounding.

At a horizon `x > 1` the certificate reads the size-stratum sums `S_n(β) = Σ_{|τ|=n} P(τ)^β` from the start
on Chapter 4's widening grid (II.D11) and returns a number `c`, `0 ≤ c ≤ 1`, with `ν_Q(x) ≥ x^c` (`ν` the
counting function, II.D8) wherever some tuple of the grid qualifies at `x`; `c = 0` where no qualifying value is
positive, and where no tuple qualifies: the certificate then says nothing about `ν_Q(x)`, which can be zero.

**The grid** (`WideningGrid`, II.D11). At `x`: a growth-rate interval `[a_min(x), a_max(x)]` and a
refinement `K = K(x)`; `n_cert(x) := ⌊ln x / a_min(x)⌋`. A tuple `(n, β, u, u′, a, δ)` has `1 ≤ n ≤ n_cert(x)`,
`β = i/K ∈ (0, 1]`, `u = k/K ∈ (0, β)`, `u′, δ ∈ (0, K]` on `(1/K)ℤ`, `a ∈ [a_min, a_max] ∩ (1/K)ℤ`;
every parameter is held as an exact integer numerator over `K` (V.19(a′)(i)).

**The size strata** (V.19(a′)(ii), V.19(a′)′). Tables are filled by II.24's recursion in convolution form, size
by size to `n_cert(x)`: a production's offspring is folded in one reference at a time (the suffix series of
its children), a rule's size stratum at `n` is the sum over its productions of the row power times the
offspring's array at `n − 1`, and every array is `0` at size `0`. The LOWER arrays (orders `j/K`,
`1 ≤ j ≤ K`) read the lower rows `P̲`, the UPPER arrays (orders `j/K`, `1 ≤ j ≤ K(K+1)`) the upper
rows `P̄`, with `P̲ ≤ Q ≤ P̄` entrywise (`source="bracket"`: the row bounds of the solve's checked
bracket, II.34(c), `bracket.row_bounds`; `source="stored"`: both are the stored rows of the law). The
selector chooses which bounds are READ; nothing is installed or drawn from).
Only the start's array is kept (`(orders, N + 1)`); memory is `O(pairs · N)` for one order at a time.

**What is rounded, and how.** Every array entry is held as a natural logarithm. With `rounded=True`
each operation is followed by an a-priori bound on its float error and a `nextafter` step outward
(down for a lower array, up for an upper one), so the stored log of a lower entry is at most the log
of the exact recursion evaluated on the stored entries below it (and symmetrically above):
- a row power `β ln P` — `β = i/K` as a float times the row's log — moved by `4u|β ln P|`, then one ulp;
- a product (a sum of two logs) — one correctly rounded addition — moved one ulp;
- a sum `ln Σ_i e^{t_i}` (log-sum-exp from the largest term `m`) — moved by
  `E = 2(u(D + 2) + γ_{k+1} + k·2^-1074) + 2u(|l| + |r|)`, `D` the largest `|t_i − m|` among the terms
  that do not underflow (`≤ 750`), `k` the number of terms, `l` the log of the scaled sum and `r` the
  result (Higham's `γ_k` for the scaled sum; `exp`, `log` within one ulp), then one ulp.
A zero (`ln = −∞`) is exact and never moved. Underflow cannot occur in logs; an upper entry is never
read as zero unless the exact recursion is zero.

**The tuple scan** (V.19(a′)(iii), the safe-side reading). At a tuple with `ℓ := e^{L_n(β)}`
(lower array), `μ_+ := e^{U_n(β−u)}`, `μ_− := e^{U_n(β+u′)}` (upper arrays), the window test
`(a + δ)n ≤ ln x` is made with `(a + δ)n` rounded up and `ln x` down; `e_+ := e^{−u(a+δ)n} μ_+/ℓ` and
`e_− := e^{u′(a−δ)n} μ_−/ℓ` are evaluated in logs, every exponent rounded up (the integer numerators
`k(A + D)n` over `K²` are exact; one division), and their `exp` rounded up two ulps; the tuple
qualifies when `e_+ + e_−`, rounded up, is below `1`; its value is
`v := [ln(1 − e_+ − e_−) + ln ℓ + β(a − δ)n] / ln x` with the numerator rounded down and, when it
is positive, the quotient rounded down against `ln x` rounded up. By V.19(a′)(iii) every such `v`
satisfies `v ≤ cert_Q(x)` and `ν_Q(x) ≥ x^v`: the returned number is the largest such `v`, floored at
`0`, with the tuple that attains it; `ν_Q(x) ≥ x^0 = 1` holds as soon as one tuple qualifies (`qualifying > 0`). With `rounded=False` the same scan runs in plain floats: an
estimate of `cert_Q(x)`, not a certificate.

**Cost** (V.19(a′)(i), V.19(a′)′). The size strata: at most `2N²‖G‖` sums and products per order (`‖G‖` the
productions plus the reference occurrences), `K + K(K+1)` orders; vectorised over every
(production, child) pair per size, so `O(K² N²‖G‖)` float work with `O(K² N)` numpy calls. The
tuples: at most `N·K⁶·(⌊K(a_max − a_min)⌋ + 1)`, pruned by the window `(a + δ)n ≤ ln x` before
evaluation, vectorised per `(n, β)`. The default grid (`K(x) = max(2, ⌊ln ln x⌋ + 1)`,
`a_min = 1/K`, `a_max = K`) gives `K = 4` on `e^{20} < x ≤ e^{55}` (`x` up to about `10^{23}`): tens
of millions of tuples at most, seconds; on the default grid the tuple bound grows like `ln x · K⁹`
(`N = K ln x`, `K²` growth rates), so `K = 5` (`e^{55} < x ≤ e^{148}`) costs about 7 times more at
one horizon.
Pass a coarser grid for larger horizons. The size strata recursion is explicit in the size (each size
reads smaller sizes only), so no system is solved and no condensation is needed.

## Implements
V.19(a) (the counting bound read from a qualifying tuple), V.19(a′)(i)–(iii), V.19(a′)′ (the grid read only at
`n ≤ n_cert(x)`, orders `j/K`; the arrays rounded down / up from the bracket rows; the safe-side tuple
reading; the convolution recursion), II.D11 (the widening grid), II.24 (the recursion), II.34(b), (c)
(the interval form from the bracket's row bounds). Lean: the grid, tuples, error terms and value
`PricedGrammars.WideningGrid.gridTuples`, `PricedGrammars.WideningGrid.Qualifies`,
`PricedGrammars.WideningGrid.epsPlus`, `PricedGrammars.WideningGrid.epsMinus`,
`PricedGrammars.WideningGrid.value`, `PricedGrammars.WideningGrid.flooredCertExponent`;
the counting bound `PricedGrammars.WideningCertificate.certificate_bounds`; the reads and the
tuple count `PricedGrammars.WideningGrid.flooredCertExponent_congr_of_read`,
`PricedGrammars.WideningGrid.card_gridTuples_le`; the rounded arrays
`PricedGrammars.Skeleton.le_strataSum_of_roundedDown`,
`PricedGrammars.Skeleton.strataSum_le_of_roundedUp`; the bracket reading
`PricedGrammars.CertificateRounding.le_flooredCertExponent_of_bracket`; the recursion and its
cost `PricedGrammars.Skeleton.strataConv`,
`PricedGrammars.Skeleton.strataConv_eq_strataSum`,
`PricedGrammars.Skeleton.strataConvOps_le` (the book's V.19(a), V.19(a′)).

## Scope
A-priori error bounds in float64 (IEEE-754 round-to-nearest; `exp`, `log` within one ulp), as in
`certify`; no switched rounding modes. `source="bracket"` speaks for the EXACT pricing output (through
the checked bracket; `Undecided` when the solve found none); `source="stored"` for the law as its stored
rows hold it. The grid functions are the caller's: the counting bound at one horizon holds for any
`a_min > 0`, `a_max > a_min`, `K ≥ 1`; the tightness `liminf_x cert_Q(x) ≥ β*` (V.19(b)) needs
II.D11's monotone limits, which the default grid has, and is a statement about the EXACT floored `cert(x)`.
The returned value is `≤ cert(x)` (II.34(b), `PricedGrammars.Book.ChapterII.intervalCertExponent_bounds`) and tends to it at a
fixed `x` as the bracket closes (II.34(d),
`PricedGrammars.Book.ChapterII.tendsto_intervalCertExponent_bracket`). Tightness is not computed (it
is a limit).
"""

from __future__ import annotations

import math
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from functools import partial
from typing import Any

import numpy as np
import scipy.sparse as sp

from ..bracket import row_bounds
from ..certify import SUBNORMAL, U, down, gamma, up
from ..errors import InvalidArgument, WrongType
from . import common

_UNDERFLOW = 750.0  # a term more than this below the largest contributes below 2^-1074 relative


# ------------------------------------------------------------------------------------- the grid


def _default_K(x: float) -> int:
    """The default refinement `max(2, ⌊ln ln x⌋ + 1)`, and 2 up to `x = e`."""
    return max(2, int(math.floor(math.log(math.log(x)))) + 1) if x > math.e else 2


def _default_a_min(x: float) -> float:
    return 1.0 / _default_K(x)


def _default_a_max(x: float) -> float:
    return float(_default_K(x))


def _constant(value: Any, x: float) -> Any:
    return value


@dataclass(frozen=True)
class WideningGrid:
    """II.D11's grid: `a_min(x)`, `a_max(x)` (`0 < a_min < a_max`) and the refinement `K(x) ≥ 1`.

    The default: `K(x) = max(2, ⌊ln ln x⌋ + 1)`, `a_min = 1/K`, `a_max = K` — `a_min` nonincreasing to
    `0`, `a_max` and `K` nondecreasing to `∞`, as II.D11 asks of a widening grid."""

    K: Callable[[float], int] = _default_K
    a_min: Callable[[float], float] = _default_a_min
    a_max: Callable[[float], float] = _default_a_max

    def __post_init__(self) -> None:
        for name in ("K", "a_min", "a_max"):
            if not callable(getattr(self, name)):
                raise WrongType(f"WideningGrid({name}=...) is a function of the horizon x; one grid at every horizon is "
                                "WideningGrid.fixed(K, a_min, a_max)")

    @classmethod
    def fixed(cls, K: int, a_min: float, a_max: float) -> "WideningGrid":
        """One grid at every horizon (a reading at one `x`; not widening, so V.19(b) does not apply)."""
        K = common.whole(K, "a grid's K", 1)
        a_min, a_max = common.real(a_min, "a_min"), common.real(a_max, "a_max")
        return cls(partial(_constant, K), partial(_constant, a_min), partial(_constant, a_max))

    def at(self, x: float) -> tuple[int, Fraction, Fraction, int]:
        """`(K, a_min, a_max, N)` at `x`, the ends as exact fractions, `N = ⌊ln x / a_min⌋`."""
        K = common.whole(self.K(x), "a grid's K(x)")
        lo, hi = (Fraction(common.real(end(x), "a grid's end")) for end in (self.a_min, self.a_max))
        if K < 1 or not 0 < lo < hi:
            raise InvalidArgument(f"a grid needs K >= 1 and 0 < a_min < a_max; got K={K}, [{lo}, {hi}] at x={x}")
        N = int(math.floor(float(up(up(math.log(x)))) / float(lo)))
        return K, lo, hi, N

    def size(self, x: float) -> int:
        """V.19(a′)(i)'s bound on the number of tuples, `N·K⁶·(⌊K(a_max − a_min)⌋ + 1)`."""
        K, lo, hi, N = self.at(x)
        return N * K**6 * (math.floor((hi - lo) * K) + 1)


# ------------------------------------------------------------------------- rounded log arithmetic


class _Arith:
    """Log-domain sums and products, each moved outward to one side (`side = -1` down, `+1` up) by an
    a-priori bound on its float error, or exact float arithmetic when `rounded` is False."""

    def __init__(self, side: int, rounded: bool):
        self.side, self.rounded = side, rounded

    def step(self, a):
        if not self.rounded:
            return a
        return np.where(np.isneginf(a), a, up(a) if self.side > 0 else down(a))

    def move(self, a, err):
        if not self.rounded:
            return a
        with np.errstate(invalid="ignore"):
            return np.where(np.isneginf(a), a, up(a + err) if self.side > 0 else down(a - err))

    def times(self, a, b):
        """`ln(e^a e^b)`: one rounded addition."""
        with np.errstate(invalid="ignore"):
            return self.step(np.asarray(a) + np.asarray(b))

    def power(self, log_row, beta_num: int, K: int):
        """`(i/K) · ln P`, `ln P ≤ 0`, with `i/K` rounded once and the product once: `4u|·|` covers both."""
        b = beta_num / K
        with np.errstate(invalid="ignore"):
            t = b * np.asarray(log_row, dtype=float)
        return self.move(t, 4.0 * U * np.abs(np.where(np.isfinite(t), t, 0.0)))

    def _finish(self, top, scaled, D, k):
        with np.errstate(divide="ignore", invalid="ignore"):
            l = np.log(scaled)
            r = top + l
            err = 2.0 * (U * (D + 2.0) + gamma(k + 1) + k * SUBNORMAL) + 2.0 * U * (np.abs(l) + np.abs(r))
        out = self.move(r, err)
        return np.where(np.isfinite(top), out, -np.inf)

    def total(self, t, axis: int):
        """`ln Σ e^{t}` along `axis`."""
        t = np.asarray(t, dtype=float)
        k = float(t.shape[axis])
        with np.errstate(invalid="ignore", under="ignore", divide="ignore"):
            top = np.max(t, axis=axis, keepdims=True) if t.size else np.full(1, -np.inf)
            safe = np.where(np.isfinite(top), top, 0.0)
            d = t - safe
            scaled = np.sum(np.exp(d), axis=axis)
            live = np.where(d >= -_UNDERFLOW, np.abs(d), 0.0)
            D = np.max(live, axis=axis) if t.size else 0.0
        return self._finish(np.squeeze(top, axis=axis), scaled, D, k)

    def rule_total(self, t, rule_of, n_rules: int, indicator, counts):
        """`ln Σ_{p∈R} e^{t(p)}` per rule (sparse: `indicator` is the rules × productions 0/1 matrix)."""
        top = np.full(n_rules, -np.inf)
        np.maximum.at(top, rule_of, t)
        safe = np.where(np.isfinite(top), top, 0.0)
        with np.errstate(invalid="ignore", under="ignore"):
            d = t - safe[rule_of]
            scaled = indicator @ np.exp(d)
            D = np.zeros(n_rules)
            np.maximum.at(D, rule_of, np.where(d >= -_UNDERFLOW, np.abs(d), 0.0))
        return self._finish(top, scaled, D, counts)


# --------------------------------------------------------------------------------- the arrays


class _Skeleton:
    """The (production, child) pairs of II.24's convolution form, as in `counting.SizeStrata`."""

    def __init__(self, grammar):
        g = grammar
        children = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
        pair_child, pair_level = [], []
        self.first_pair = np.full(len(children), -1, dtype=np.int64)
        for p, kids in enumerate(children):
            if kids:
                self.first_pair[p] = len(pair_child)
            for j, child in enumerate(kids):
                pair_child.append(child)
                pair_level.append(len(kids) - 1 - j)
        self.pair_child = np.array(pair_child, dtype=np.int64)
        self.pair_level = np.array(pair_level, dtype=np.int64)
        self.pair_next = np.arange(1, len(pair_child) + 1, dtype=np.int64)
        self.levels = [np.flatnonzero(self.pair_level == v) for v in range(1, int(self.pair_level.max(initial=0)) + 1)]
        self.last = self.pair_level == 0
        self.leaf = np.array([not kids for kids in children], dtype=bool)
        self.rule_of = np.asarray(g.prod_rule, dtype=np.int64)
        self.n_rules = len(g.rules)
        P = len(children)
        self.indicator = sp.csr_matrix((np.ones(P), (self.rule_of, np.arange(P))), shape=(self.n_rules, P))
        self.counts = np.bincount(self.rule_of, minlength=self.n_rules).astype(float)
        self.size = P + len(pair_child)  # ‖G‖: one per production, one per reference occurrence


def size_strata_array(grammar, log_power: np.ndarray, N: int, start: int, side: int = -1,
                 rounded: bool = True, skeleton: _Skeleton | None = None) -> np.ndarray:
    """`ln S^s_n` for `n = 0, …, N` from the row powers `log_power` (one log per production), by II.24's
    convolution recursion (V.19(a′)′), every sum and product rounded to `side` (`-1` down: a lower
    array, `+1` up: an upper one) when `rounded`; `-inf` at size `0` and wherever the array is zero."""
    sk = skeleton or _Skeleton(grammar)
    ar = _Arith(side, rounded)
    T = np.full((sk.n_rules, N + 1), -np.inf)
    S = np.full((len(sk.pair_child), N + 1), -np.inf)
    coef = np.asarray(log_power, dtype=float)
    for n in range(1, N + 1):
        m = n - 1
        S[sk.last, m] = T[sk.pair_child[sk.last], m]
        a = np.arange(m + 1)
        for pairs in sk.levels:
            if len(pairs):
                A = T[sk.pair_child[pairs][:, None], a[None, :]]
                B = S[sk.pair_next[pairs][:, None], (m - a)[None, :]]
                S[pairs, m] = ar.total(ar.times(A, B), axis=1)
        kids = S[np.maximum(sk.first_pair, 0), m] if len(S) else np.full(len(coef), -np.inf)
        terms = np.where(sk.leaf, coef if m == 0 else -np.inf, ar.times(coef, kids))
        T[:, n] = ar.rule_total(terms, sk.rule_of, sk.n_rules, sk.indicator, sk.counts)
    return T[start]


# ----------------------------------------------------------------------------- the certificate


@dataclass(frozen=True)
class GridTuple:
    """A tuple of the grid, its parameters exact: `β = i/K`, `u = k/K`, `u′ = k′/K`, `a = A/K`, `δ = d/K`."""

    n: int
    beta: Fraction
    u: Fraction
    u_prime: Fraction
    a: Fraction
    delta: Fraction


@dataclass(frozen=True)
class StageCertificate:
    """`cert_Q(x)` with what it read.

    `value`: the certificate, in `[0, 1]`, a floor on `ln ν_Q(x)/ln x` when `qualifying > 0` and no statement when no
    tuple qualified; `tuple`: the grid tuple attaining it (None when it is `0`
    because no tuple qualifies or none is positive); `eps_plus`, `eps_minus`: the rounded-up error
    terms `e_±` at that tuple; `qualifying`: how many tuples qualified; `evaluated`: tuples past the
    window test; `grid_bound`: V.19(a′)(i)'s bound on the grid's size; `K`, `N`, `a_min`, `a_max`: the
    grid at `x`; `orders`: the size strata arrays filled; `size_strata_ops`: V.19(a′)′'s bound `2N²‖G‖` times
    the orders; `source`, `rounded`: how it was read (`rounded=False` is an estimate, not a certificate)."""

    x: float
    value: float
    tuple: GridTuple | None
    eps_plus: float
    eps_minus: float
    qualifying: int
    evaluated: int
    grid_bound: int
    K: int
    N: int
    a_min: Fraction
    a_max: Fraction
    orders: int
    size_strata_ops: int
    source: str
    rounded: bool


def _bounds(priced: Any, source: str) -> tuple[np.ndarray, np.ndarray]:
    if source == "bracket":
        rb = row_bounds(priced)
        return np.asarray(rb.log_lo, dtype=float), np.asarray(rb.log_hi, dtype=float)
    if source == "stored":
        log = np.asarray(priced.probabilities.log, dtype=float) if hasattr(priced.probabilities, "log") \
            else np.log(np.asarray(priced.probabilities.array, dtype=float))
        return log, log
    raise InvalidArgument(f"source must be 'bracket' or 'stored', not {source!r}")


def stage_certificate(priced: Any, x: float, grid: WideningGrid | None = None, *, source: str = "bracket",
                      rounded: bool = True, start: str | None = None) -> StageCertificate:
    """`cert_Q(x)` of V.19 at the horizon `x > 1`: the largest safe-side value of a qualifying grid
    tuple, floored at `0`, with `ν_Q(x) ≥ x^{value}` when some tuple qualifies (`qualifying > 0`; see the module
    docstring for the rounding).

    `source="bracket"` (default) reads the row bounds of the solve's checked bracket (II.34(c)), so the
    bound speaks for the exact pricing output; `source="stored"` reads the stored rows. Either way the
    rows are only read, never installed or drawn from. `rounded=False`
    evaluates in plain floats (an estimate, for comparison)."""
    x = common.real(x, "x")
    if not x > 1.0:
        raise InvalidArgument(f"the horizon must be a finite x > 1, not {x}")
    if grid is None:
        grid = WideningGrid()
    if not isinstance(grid, WideningGrid):
        raise WrongType(f"the grid is a WideningGrid (WideningGrid.fixed(K, a_min, a_max) for one of your own), got {grid!r}")
    K, a_lo, a_hi, N = grid.at(x)
    g = priced.grammar
    s = common.start_index(g, start)
    log_lo, log_hi = _bounds(priced, source)
    sk = _Skeleton(g)
    n_up = K * (K + 1)
    lower = np.stack([size_strata_array(g, _Arith(-1, rounded).power(log_lo, i, K), N, s, -1, rounded, sk)
                      for i in range(1, K + 1)])  # lower[i-1, n] = ln S_n(i/K), rounded down
    upper = np.stack([size_strata_array(g, _Arith(+1, rounded).power(log_hi, j, K), N, s, +1, rounded, sk)
                      for j in range(1, n_up + 1)])  # upper[j-1, n] = ln S_n(j/K), rounded up
    best = _tuple_scan(lower, upper, x, K, a_lo, a_hi, N, rounded)
    value, tup, ep, em, qualifying, evaluated = best
    return StageCertificate(
        x=x, value=value, tuple=tup, eps_plus=ep, eps_minus=em, qualifying=qualifying, evaluated=evaluated,
        grid_bound=grid.size(x), K=K, N=N, a_min=a_lo, a_max=a_hi, orders=K + n_up,
        size_strata_ops=(K + n_up) * 2 * N * N * sk.size, source=source, rounded=rounded)


def _over_K2(num: np.ndarray, K: int, side: int, rounded: bool) -> np.ndarray:
    """`num / K²` for exact integer numerators (`|num| < 2^53`): one correctly rounded division."""
    q = num.astype(float) / float(K * K)
    if not rounded:
        return q
    return up(q) if side > 0 else down(q)


def _tuple_scan(lower, upper, x, K, a_lo, a_hi, N, rounded):
    if rounded:
        lnx = math.log(x)
        lnx_lo, lnx_hi = float(down(down(lnx))), float(up(up(lnx)))
    else:
        lnx_lo = lnx_hi = math.log(x)
    A_lo, A_hi = math.ceil(a_lo * K), math.floor(a_hi * K)
    As = np.arange(A_lo, A_hi + 1, dtype=np.int64)
    ds = np.arange(1, K * K + 1, dtype=np.int64)  # δ = d/K ∈ (0, K]
    k2s = np.arange(1, K * K + 1, dtype=np.int64)  # u′ = k′/K ∈ (0, K]
    best_v, best = 0.0, None
    qualifying = evaluated = 0
    for n in range(1, N + 1):
        # the window (a + δ)n ≤ ln x, (a + δ)n = (A + d)n/K rounded up
        AA, DD = np.meshgrid(As, ds, indexing="ij")
        win = (AA + DD) * n
        w = win.astype(float) / K
        w = up(w) if rounded else w
        ok = w <= lnx_lo
        if not ok.any():
            continue
        Ak, Dk = AA[ok], DD[ok]
        for i in range(1, K + 1):  # β = i/K
            lnl = lower[i - 1, n]
            if not np.isfinite(lnl):
                continue
            k1 = np.arange(1, i, dtype=np.int64)  # u = k1/K ∈ (0, β)
            if not len(k1):
                continue
            # e_+ = exp(−k1(A+d)n/K² + U_n((i−k1)/K) − L_n(i/K)), shape (k1, pairs)
            ep_exp = _sum_up([-_over_K2(k1[:, None] * (Ak + Dk)[None, :] * n, K, -1, rounded),
                              upper[i - k1 - 1, n][:, None], np.full((1, 1), -lnl)], rounded)
            # e_− = exp(k2(A−d)n/K² + U_n((i+k2)/K) − L_n(i/K)), shape (k2, pairs)
            em_exp = _sum_up([_over_K2(k2s[:, None] * (Ak - Dk)[None, :] * n, K, +1, rounded),
                              upper[i + k2s - 1, n][:, None], np.full((1, 1), -lnl)], rounded)
            ep, em = _exp_up(ep_exp, rounded), _exp_up(em_exp, rounded)
            tot = ep[:, None, :] + em[None, :, :]  # (k1, k2, pairs)
            tot = up(tot) if rounded else tot
            evaluated += tot.size
            q = tot < 1.0
            nq = int(q.sum())
            if not nq:
                continue
            qualifying += nq
            # numerator ln(1 − e) + L_n(β) + i(A−d)n/K², rounded down
            with np.errstate(divide="ignore", invalid="ignore"):
                one_minus = 1.0 - tot
                if rounded:
                    one_minus = down(one_minus)
                lg = np.log(one_minus)
                lg = down(down(lg)) if rounded else lg
            lin = _over_K2(i * (Ak - Dk) * n, K, -1, rounded)[None, None, :]
            num = _sum_down([lg, np.full((1, 1, 1), lnl), lin], rounded)
            num = np.where(q, num, -np.inf)
            j = int(np.argmax(num))
            top = float(num.flat[j])
            if top <= 0:
                continue
            v = top / lnx_hi
            v = float(down(v)) if rounded else v
            if v > best_v:
                a1, a2, a3 = np.unravel_index(j, num.shape)
                best_v = v
                best = (GridTuple(n, Fraction(i, K), Fraction(int(k1[a1]), K), Fraction(int(k2s[a2]), K),
                                  Fraction(int(Ak[a3]), K), Fraction(int(Dk[a3]), K)),
                        float(ep[a1, a3]), float(em[a2, a3]))
    if best is None:
        return 0.0, None, math.nan, math.nan, qualifying, evaluated
    return best_v, best[0], best[1], best[2], qualifying, evaluated


def _sum_up(parts, rounded):
    out = parts[0]
    with np.errstate(invalid="ignore"):
        for p in parts[1:]:
            out = out + p
            out = up(out) if rounded else out
    return out


def _sum_down(parts, rounded):
    out = parts[0]
    with np.errstate(invalid="ignore"):
        for p in parts[1:]:
            out = out + p
            out = down(out) if rounded else out
    return out


def _exp_up(t, rounded):
    with np.errstate(over="ignore", under="ignore"):
        e = np.exp(t)
    return up(up(e)) if rounded else e
