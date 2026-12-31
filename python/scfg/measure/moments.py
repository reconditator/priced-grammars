"""Moments and cumulants of an additive statistic of a derivation.

A *statistic* is a real `f_p` per production; `X^f_R(τ) = Σ_{u∈τ} f_{p_u}` over the nodes of a
derivation from `R` (II.D3). The accumulated charge is `f = γ`, the size `f ≡ 1`. Every moment is one
linear solve in `I − M` against a row source (II.5, II.7):

    φ^f      = (I − M)^{-1} ⟨f⟩,                 y^f_p = f_p + Σ_S c_p(S) φ^f(S),
    Var X^f  = (I − M)^{-1} Var_R(y^f),          Cov(X^f, X^g) = (I − M)^{-1} Cov_R(y^f, y^g),
    cum_k    = (I − M)^{-1} b_k                   (every k ≥ 2, the sources of II.7),

the row averages taken under `P(p|R) = m_p Γ̄(R)/(n_R Γ̄(p))`. For the accumulated charge `y^γ = Γ̄(·)`,
so the mean is `Γ̄` itself (II.1) and the row variance has the pricing form (II.6(c))

    d_V(R) = Γ̄(R) (mom^m(R) − Γ̄(R)),        mom^m(R) = n_R^{-1} Σ_p m_p Γ̄(p):

the share-weighted harmonic mean `Γ̄(R)` times its gap to the share-weighted arithmetic mean of the
solved charges through the productions (at equal shares, the plain harmonic and arithmetic means).

**Enclosures (II.44(e)).** From the solve's checked bracket `Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi` and the row bounds it
gives (`bracket.row_bounds`), never from the float law:
- `statistic_mean_bracket`: the visit-weighted ends of II.44(b) at the row ends
  `Σ_p (P_lo f⁺ − P_hi f⁻) ≤ ⟨f⟩_R ≤ Σ_p (P_hi f⁺ − P_lo f⁻)` and the visitation enclosure;
- `statistic_variance_bracket`, `statistic_covariance_bracket`: the means at every rule enclosed
  (`bracket.mean_bounds`), the conditional means `y^f` between those at the two mean bounds, the
  row spread `Var_R(y^f)` (co-spread `Cov_R(y^f, y^g)`) between the interval ends of Lean
  `BracketRowSpread`, then the visit-weighted ends again.

## Implements
G12: II.5 (mean, variance, covariance by one linear solve),
II.6(c), (e) (the row variance identity and the variance system), II.7 at every order (the
source `b_k` as the sum over the set partitions of `{1, …, k}` into at least two blocks, grouped by the
generating function; the universal `b_2, b_3, b_4` and the accumulated-charge share-gap forms of `b_3`,
`b_4` are checked in the tests, with `PricedGrammars.Book.ChapterII.partitionSource_five_eq_pricedCov_of_const`, II.7′ and II.8(e));
II.44(e) (the mean, variance and covariance under a bracket; Lean `statMean_bracket_rows_total`,
`variance_bracket_rows_total`, `covariance_bracket_rows_total`, each also at a cut pricing, II.44(f)). The mean as visit-weighted row
means is Lean `PricedGrammars.LawVisitation.statMean_eq_sum_visits` (at a cut pricing's cut law rows
`PricedGrammars.LawVisitation.drawn_statMean_eq_sum_visits`); at the charge it is
`PricedGrammars.LawVisitation.solvedCharge_eq_sum_visits_chargePerNode`.

## Scope
Cumulants of every order; past order three no source is gap-shaped (W-II.7: on II.8(c)'s rule the
sources of orders four through twelve are nonzero where every share gap vanishes), so past it only the
universal set-partition form is computed. The generating-function reading is floating point: its
digits fall with the order as the row moments cancel (the tests read orders up to twelve). No
enclosure is given past the second order. Every reading is of the pricing's own rows. At a cut pricing
(II.D13) these are the cut law's rows on the full skeleton: every mean, variance, covariance and cumulant is
that of the WHOLE derivation, `charge_mean` and `charge_variance` included, while the solved charge `Γ̄` of
a cut pricing is the mean over the PIECE of the derivation in the root's component (II.27(a)), and
`row_variance` the row variance of II.6(c) at the cut's own solved charges. The row spreads are taken from
centred values, so a statistic whose values are large and close together keeps the digits of its
differences; a moment past the largest double is refused (`Unrepresentable`), and so is one that the unit of the
statistic carries below the smallest normal double, where it would read as zero. The mean bounds the spread ends need
are checked affine vectors of the mean system (an implementation choice; `bracket`), not clause (b) at every
start.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from typing import Any

import numpy as np

from .. import bracket
from ..errors import InvalidArgument, Unrepresentable
from ..grammar import NamedArray
from . import common

SMALL_UNIT = -300.0  # the logarithm of a moment's unit (the product of its statistics' sizes) that can carry it below a double


def statistic_mean(priced: Any, statistic: Any = None) -> NamedArray:
    """`φ^f = 𝔼[X^f_R]` at every rule: the solution of `φ = ⟨f⟩ + Mφ` (II.1(e), II.5).

    The expected sum of the statistic over the nodes; at `f = γ` (the default) it is `Γ̄` (G3), except at a cut
    pricing, where `Γ̄` is the mean over the piece in the root's component (`charge_mean`). Lean:
    `PricedGrammars.LawVisitation.statMean_eq_sum_visits` (integrable, and
    `𝔼[X^f_s] = Σ_R v_s(R) ⟨f⟩_R` at a proper subcritical law; the solve here is the same sum read through
    `(I − M)^{-1}`).
    """
    return _moment(priced, lambda f: common.solved(priced, common.row_mean(priced, f)), "the mean",
                   common.statistic(priced, statistic))


def statistic_variance(priced: Any, statistic: Any = None) -> NamedArray:
    """`Var X^f_R = ((I − M)^{-1} d_V)(R)`, `d_V(R) = Var_R(y^f)` (II.5).

    Each node adds the spread of its conditional mean `y^f_p = f_p + Σ_S c_p(S) φ^f(S)` over its row.
    """
    return statistic_covariance(priced, statistic, statistic)


def statistic_covariance(priced: Any, first: Any = None, second: Any = None) -> NamedArray:
    """`Cov(X^f_R, X^g_R) = ((I − M)^{-1} d_C)(R)`, `d_C(R) = Cov_R(y^f, y^g)` (II.5).

    The joint spread of two statistics, one row covariance per visit.
    """
    def covariance(f: np.ndarray, h: np.ndarray) -> np.ndarray:
        y = _conditional_mean(priced, f)
        spread = common.row_covariance(priced, y, y if h is f else _conditional_mean(priced, h))
        return common.solved(priced, common.representable(spread, what))

    f = common.statistic(priced, first)
    what = "the variance" if second is first else "the covariance"
    return _moment(priced, covariance, what, f, f if second is first else common.statistic(priced, second))


def _moment(priced: Any, compute: Callable[..., np.ndarray], what: str, *statistics: np.ndarray,
            own_row: bool = False) -> NamedArray:
    """`compute(*statistics)` per rule, linear in each of them. Refused (`Unrepresentable`) where it is past the largest
    double, and where the unit of small statistics carries it below the smallest normal one, where it would read as
    zero: a value that small is computed again with the largest value of the productions it reads (those its rule
    reaches, or its `own_row`) brought to one."""
    g = priced.grammar
    with np.errstate(over="ignore", invalid="ignore", under="ignore"):
        values = common.representable(compute(*statistics), what)
        for R in np.flatnonzero(np.abs(values) < common.TINY):
            below = g.prod_rule == R if own_row else common.reach(g, R)[g.prod_rule]
            sizes = [float(np.max(np.abs(f), where=below, initial=0.0)) for f in statistics]
            if 0.0 in sizes or sum(map(math.log, sizes)) > SMALL_UNIT:
                continue
            units = {id(f): np.where(below, np.where(below, f, 0.0) / size, 0.0) for f, size in zip(statistics, sizes)}
            if abs(compute(*(units[id(f)] for f in statistics))[R]) >= common.TINY:
                raise Unrepresentable(
                    f"{what} at the rule {g.rules[R]!r} lies below the smallest normal double (2.2e-308) and would "
                    "read as zero: give the statistic, or the charge, in a smaller unit (multiply every value by one "
                    "constant)", target=0.0, reached=common.TINY, parameter=math.nan, refused_at=math.nan)
    return g.rule_map(values)


def _order(k: Any, least: int) -> int:
    """An order of a cumulant: an int, not a float that is whole."""
    if isinstance(k, (float, np.floating)):
        raise InvalidArgument(f"the order k: an integer at least {least}, got {k!r}")
    return common.whole(k, "the order k", least)


def cumulant(priced: Any, k: int, statistic: Any = None) -> NamedArray:
    """`cum_k(X^f_R)` at every rule, for every order `k ≥ 1`: `(I − M) cum_k = b_k` (II.7).

    `cum_1 = φ^f`; past it each order is one linear solve against its source `b_k`
    (`cumulant_source`), whose terms read only the cumulants of lower orders. At `k = 2, 3, 4` the
    sources are II.7's universal forms `b_2 = Var_R(y)`, `b_3 = μ_3(y) + 3 Cov_R(y, br_2)`,
    `b_4 = cum_4(y) + 6 cum_3(y, y, br_2) + 3 Var_R(br_2) + 4 Cov_R(y, br_3)`.
    """
    k = _order(k, 1)
    if k == 1:
        return statistic_mean(priced, statistic)
    f = common.statistic(priced, statistic)
    return _moment(priced, lambda f, *_: _cumulants(priced, f, k)[k], f"the cumulant of order {k}", *[f] * k)


def cumulant_source(priced: Any, k: int, statistic: Any = None) -> NamedArray:
    """The source `b_k(R)` of the cumulant system `(I − M) cum_k = b_k`, at every order `k ≥ 2` (II.7).

    The law of total cumulance over the production chosen at the root: `b_k(R)` is the sum, over the
    set partitions of `{1, …, k}` into at least two blocks, of the row joint cumulant (under
    `P(·|R)`) of one block quantity per block — the conditional mean `y = f_p + Σ_S c_p(S) φ^f(S)`
    for a singleton, the offspring aggregate `br_j(p) = Σ_S c_p(S) cum_j(S)` for a block of size
    `j ≥ 2` (the one-block partition is the term `⟨br_k⟩_R = (M cum_k)(R)` moved to the left).
    Computed as `k!` times the `t^k` coefficient of `ln Σ_p P(p|R) exp(t y_p + Σ_{2≤j<k} br_j(p) t^j/j!)`,
    the same sum grouped by the generating function (II.7(b), the joint-moment clause `PricedGrammars.Book.ChapterII.partitionTerm_congr_of_bigBlockCount_moments`).
    """
    k = _order(k, 2)
    f = common.statistic(priced, statistic)
    return _moment(priced, lambda f, *_: _source(priced, f, _cumulants(priced, f, k - 1), k),
                   f"the source of the cumulant of order {k}", *[f] * k)


def _cumulants(priced: Any, f: np.ndarray, k: int) -> dict[int, np.ndarray]:
    """`{j: cum_j}` for `j = 1 … k`, each order solved from the source its lower orders give."""
    cums = {1: common.solved(priced, common.row_mean(priced, f))}
    with np.errstate(over="ignore", invalid="ignore"):
        for j in range(2, k + 1):
            source = common.representable(_source(priced, f, cums, j), f"the source of the cumulant of order {j}")
            cums[j] = common.representable(common.solved(priced, source), f"the cumulant of order {j}")
    return cums


def _source(priced: Any, f: np.ndarray, cums: dict[int, np.ndarray], k: int) -> np.ndarray:
    """`b_k` from `cum_1 … cum_{k−1}`: `k! [t^k] ln Σ_p P(p|R) e^{g_p(t)}` with
    `g_p(t) = t (y_p − ⟨y⟩_R) + Σ_{2≤j<k} br_j(p) t^j/j!` (centring `y` changes no order `≥ 2`)."""
    g = priced.grammar
    C = g.C_sparse
    y = f + C @ cums[1]
    series = np.zeros((len(y), k + 1))  # g_p(t), coefficient of t^j in column j
    series[:, 1] = common.centred(g, common.output(priced), y)
    for j in range(2, k):
        series[:, j] = (C @ cums[j]) / math.factorial(j)
    expo = np.zeros_like(series)  # exp(g_p(t)): e_0 = 1, n e_n = Σ_{i=1}^n i g_i e_{n−i}
    expo[:, 0] = 1.0
    for n in range(1, k + 1):
        i = np.arange(1, n + 1)
        expo[:, n] = (series[:, i] * i * expo[:, n - i]).sum(axis=1) / n
    rows = np.stack([common.row_mean(priced, expo[:, n]) for n in range(k + 1)], axis=1)
    logs = np.zeros_like(rows)  # ln of the row series (a_0 = 1): n l_n = n a_n − Σ_{i=1}^{n−1} i l_i a_{n−i}
    for n in range(1, k + 1):
        i = np.arange(1, n)
        logs[:, n] = rows[:, n] - (logs[:, i] * i * rows[:, n - i]).sum(axis=1) / n
    return math.factorial(k) * logs[:, k]


def row_variance(priced: Any) -> NamedArray:
    """`d_V(R) = Γ̄(R) (mom^m(R) − Γ̄(R))`, `mom^m(R) = n_R^{-1} Σ_p m_p Γ̄(p)` (II.6(c)).

    The variance over a row of the solved charge through the chosen production: the
    share-weighted harmonic mean of the `Γ̄(p)` times its gap to their share-weighted arithmetic mean;
    zero exactly when the solved charges through the row's productions are equal. Computed as that
    variance, `Σ_p P(p|R) (Γ̄(p) − Γ̄(R))²`, where the gap would subtract two nearly equal means. At a cut
    pricing it reads the cut's own solved charges: the spread of the piece's charge at one node, not the
    source of `charge_variance`.
    """
    through = priced.solved_charge_through.array
    return _moment(priced, lambda y, _: common.row_covariance(priced, y, y), "the row variance", through, through,
                   own_row=True)


def charge_mean(priced: Any) -> NamedArray:
    """`𝔼[X^γ_R] = ((I − M)^{-1} ⟨γ⟩)(R)` at every rule: the expected charge of a derivation (II.1).

    One linear solve; on the full skeleton it equals the solved `Γ̄` (G3), which is what the tests check. At
    a cut pricing (II.D13; the Diversity charge) it is the mean over the whole derivation, and
    `priced.solved_charge` the smaller mean over the piece in the root's component (II.27(a)). Lean:
    `PricedGrammars.LawVisitation.solvedCharge_eq_sum_visits_chargePerNode` (`Γ̄(s) = Σ_R v_s(R) ⟨γ⟩_R`).
    """
    return statistic_mean(priced, None)


def charge_variance(priced: Any) -> NamedArray:
    """`Var X^γ_R = ((I − M)^{-1} d_V)(R)` with the pricing-form `d_V` of `row_variance` (II.6(e)).

    The variance of the accumulated charge of a derivation: each visit adds its row's harmonic-to-arithmetic
    gap. At a cut pricing the solved charges through the productions are those of the piece, so II.6(e) does
    not apply and the variance of the whole derivation is read as `statistic_variance`, beside `charge_mean`.
    """
    if getattr(priced, "cut", False):
        return statistic_variance(priced)
    through = priced.solved_charge_through.array
    return _moment(priced, lambda y, _: common.solved(priced, common.representable(
        common.row_covariance(priced, y, y), "the variance of the charge")), "the variance of the charge", through, through)


def _conditional_mean(priced: Any, f: np.ndarray) -> np.ndarray:
    """`y^f_p = f_p + Σ_S c_p(S) φ^f(S)` (II.D3)."""
    return f + priced.grammar.C_sparse @ common.solved(priced, common.row_mean(priced, f))


def statistic_mean_bracket(priced: Any, statistic: Any = None, start: str | None = None) -> tuple[float, float]:
    """`(lower, upper)` around `𝔼[X^f_s]` for the exact pricing output (II.43(b), II.44(e)).

    The row ends `Σ_p (P_lo f⁺ − P_hi f⁻)`, `Σ_p (P_hi f⁺ − P_lo f⁻)` weighted by the visitation
    enclosure with clause (b)'s min/max ends; a statistic of either sign. Raises `Undecided` when a
    check fails.
    """
    g = priced.grammar
    f = common.statistic(priced, statistic)
    return bracket.visit_weighted(priced, bracket.SignedRowMean(f), common.start_index(g, start))


def statistic_variance_bracket(priced: Any, statistic: Any = None, start: str | None = None) -> tuple[float, float]:
    """`(lower, upper)` around `Var X^f_s` for the exact pricing output (II.5, II.44(e)).

    The means at every rule enclosed, the conditional means `y^f_p = f_p + Σ_S c_p(S) φ^f(S)` between
    those read at the two mean bounds, the row spread between `Σ_p P_lo·gap²` and
    `Σ_p P_hi·max((y_lo − c)², (y_hi − c)²)` (`bracket.RowSpread`), then the visit-weighted ends.
    """
    g = priced.grammar
    f = common.statistic(priced, statistic)
    return bracket.visit_weighted(priced, bracket.RowSpread(f), common.start_index(g, start))


def statistic_covariance_bracket(priced: Any, first: Any = None, second: Any = None,
                                 start: str | None = None) -> tuple[float, float]:
    """`(lower, upper)` around `Cov(X^f_s, X^g_s)` for the exact pricing output (II.5, II.44(e)).

    As `statistic_variance_bracket`, with the row co-spread between the least and greatest products of
    `[y_lo − μ_hi, y_hi − μ_lo]` and `[z_lo − c′, z_hi − c′]` weighted by `P_lo` or `P_hi`
    (`bracket.RowCoSpread`).
    """
    g = priced.grammar
    reading = bracket.RowCoSpread(common.statistic(priced, first), common.statistic(priced, second))
    return bracket.visit_weighted(priced, reading, common.start_index(g, start))
