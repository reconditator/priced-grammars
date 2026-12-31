"""THE DIAL: a caller's law read at every share scale — the discounted expected charge, the chart at a
share scale, the thinned skeleton, Perron vectors, the size-biased production law and the wall shares.

The *share scale* of unnormalised shares `m` at a rule is `ms_R(m) = Σ_{p∈R} m_p / n_R` (I.D22): a share
vector has share scale one everywhere. Shares and one share scale coordinatise every proper strictly
positive law (I.43): the *dial* is that scale `𝔰`, and a law's phase is where its spectral radius
`ρ = ρ(M_Q)` sits on it (I.42, I.44). For a proper law `Q`, a charge `γ` and `𝔰 > ρ`:

- the *discounted expected charge* `Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)^{-1} d^γ_Q = Σ_k 𝔰^{−(k+1)} M_Q^k d^γ_Q`, with
  `d^γ_Q(R) = Σ_p Q(p|R) γ(p)` the charge per node, and through a production
  `Γ̄^{γ,𝔰}_Q(p) = γ(p) + Σ_S c_p(S) Γ̄^{γ,𝔰}_Q(S)` (`discounted_expected_charge`, `_through`; I.D22);
- the *read-off at share scale `𝔰`*, `m′(𝔰)_p = n_R Q(p|R) Γ̄^{γ,𝔰}_Q(p) / (𝔰 Γ̄^{γ,𝔰}_Q(R))`, a share vector
  (`read_off_at_scale`), inverse of the *chart at share scale `𝔰`*, `m′ ↦ P_{γ,𝔰m′}`, the pricing output at
  the unnormalised shares `𝔰m′` (`chart_at_scale`; I.D23, I.43(c)); at `𝔰 = 1` they are the chart's;
- the *family of a law*, `m^y_p = n_R Q(p|R) y(p)/y(R)` for `y > 0`, unnormalised shares pricing `Q` with
  fixed point `y` (`law_family_shares`, I.43(a)), and the bounds on `ρ` read off any unnormalised shares
  (`growth_rate_bounds`, I.43(e));
- the *two ends* of the path `𝔰 ↦ m′(𝔰)` (I.44(e)): `far_end_shares` (`𝔰 → ∞`: `n_R Q(p|R) γ(p)/d^γ_Q(R)`) and
  `near_end_shares` (`𝔰 ↓ ρ`: the block formulas of I.44(e)(ii) through `pole_order` and
  `leading_coefficient`; at `ρ = 0`, no cyclic component, I.44(e)(iii)'s limit by heights);
- the *Perron vectors* of a cyclic component `C` (`perron_vectors`), the *size-biased production law*
  `Q^sb_C(p|R) = Q(p|R)(Σ_{S∈C} c_p(S) v_C(S))/(ρ_C v_C(R))` and its share vector `m^sb_C = n_R Q^sb_C`
  (`size_biased_law`, `size_biased_shares`; I.D25), a point of the wall (I.44(a), VI.38(a));
- the *wall share* in a direction `y ≥ 0`, `n_R Q(p|R)(Σ_S c_p(S) y(S))/y(R)` where `y(R) > 0`
  (`wall_shares`; VI.37(a), VI.38(b)(ii));
- the *thinned skeleton* `G^thin` (one production `(p, A)` per set `A` of reference positions of `p`, with
  `p`'s tokens, cost and the kept references) and the *thinned law at retention `1/𝔰`*,
  `Q^thin_𝔰((p, A)|R) = Q(p|R) 𝔰^{−|A|}(1 − 1/𝔰)^{k_p − |A|}` (`thinned_skeleton`, `thinned_law`; I.D24). For
  `𝔰 > max(1, ρ)` it is safe on `G^thin` with mean matrix `M_Q/𝔰` (I.44(c)), and the chart's read-off on `G^thin`
  (`chart.read_off` at the charge `ThinnedSkeleton.lift(γ)`) summed over the kept sets is `m′(𝔰)`: a reading of `Q`,
  never installed, on `G` or on `G^thin` (I.D24).

## Implements
I.D22, I.D23, I.D24, I.D25 (with I.44(e)(ii)'s `ord` and `lc`: `pole_order`, `leading_coefficient`); the
readings of I.43(a), (b), (c), (e) and I.44(a)–(e); VI.37(a)'s wall share; G105's dial.

## Scope
Every function READS a caller's law, which may be safe, critical or supercritical: it returns numbers or
arrays and installs nothing; unnormalised shares reach only the hand-built system of `chart_at_scale` and
`growth_rate_bounds` (`operator.global_system`, `solve.solve_system`), never a grammar. No function
edits a probability row: the thinned law is a reading of `Q` on another skeleton, never installed (I.D24).
The charge goes through `charge.resolve`; I.43 and I.44 state no cut arm, so a component family's frozen charge is read on the full grammar. Floating point, sparse: `ρ < 𝔰` is certified (`linear.below_one`, `Undecided` within rounding), the resolvent's
conditioning grows like `(𝔰 − ρ)^{−ord}` as `𝔰` falls to `ρ`; a block's radius ties `ρ` (I.44(e)(ii)'s
bracket) when within a relative `RADIUS_TIE`. `thinned_skeleton` refuses past `MAX_THINNED` productions
(`n^thin_R = Σ_p 2^{k_p}`).
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Any

import numpy as np

from . import linear
from .charge import resolve
from .errors import InvalidArgument, Refused
from .grammar import Grammar, Ref
from .linear import component_radius, perron
from .maps import refuse_nan
from .operator import global_system, through

ROW_TOLERANCE = 1e-9  # a row of a law sums to one within this
RADIUS_TIE = 1e-9  # a component's radius within this relative distance of ρ(M_Q) has the bracket one
MAX_THINNED = 200_000  # the largest thinned skeleton built (productions)


# -- inputs ---------------------------------------------------------------------------------------


def _law(grammar: Grammar, law: Any, positive: bool = True) -> np.ndarray:
    """A proper law as an array over productions: rows nonnegative (positive with `positive`), summing to one."""
    from .chart import per_production  # the chart sits above this module's imports; a reader only

    Q = per_production(grammar, law, "law")
    if not np.all(np.isfinite(Q)) or np.any(Q < 0) or (positive and np.any(Q <= 0)):
        raise InvalidArgument("law: every row entry must be finite and " + ("> 0" if positive else ">= 0"))
    sums = np.bincount(grammar.prod_rule, Q, minlength=len(grammar.rules))
    if np.any(np.abs(sums - 1) > ROW_TOLERANCE):
        raise InvalidArgument(f"law: every row must sum to one, got row sums {sums}")
    return Q


def _shares(grammar: Grammar, shares: Any) -> np.ndarray:
    """Unnormalised shares as an array over productions, from any form a pricing takes; every entry is given."""
    from .chart import per_production

    m = per_production(grammar, shares, "shares")
    if not np.all(np.isfinite(m)):
        raise InvalidArgument("shares: one finite value per production")
    return m


def _gamma(grammar: Grammar, charge: Any) -> np.ndarray:
    """The charge per production (`charge.resolve`; a component family's frozen charge, on the full grammar)."""
    return np.asarray(resolve(charge, grammar).values, dtype=float)


def _scale(scale: Any) -> float:
    s = float(scale)
    if not (np.isfinite(s) and s > 0):
        raise InvalidArgument(f"a share scale is positive and finite, got {scale!r}")
    return s


def _rule_set(grammar: Grammar, component: Any) -> np.ndarray:
    """The rule indices of a cyclic component, named by one of its rules (a name or an index)."""
    if isinstance(component, str):
        k = grammar.rule_index(component)
    else:
        k = component
        if isinstance(k, (bool, np.bool_)) or not (isinstance(k, (int, np.integer)) and 0 <= k < len(grammar.rules)):
            raise InvalidArgument(f"a component is named by one of its rules, a name or an index from 0 to "
                                  f"{len(grammar.rules) - 1}, not {component!r}")
    comp = grammar.condensation[grammar.component_of[k]]
    if not comp.cyclic:
        raise InvalidArgument(f"rule {grammar.rules[k]!r} is on no cycle: Perron vectors and the size-biased "
                              "law are read at a cyclic component (I.D25)")
    return np.array(comp.rules, dtype=np.int64)


def charge_per_node(grammar: Grammar, law: Any, charge: Any = None) -> np.ndarray:
    """`d^γ_Q(R) = Σ_{p∈R} Q(p|R) γ(p)`, per rule."""
    Q = _law(grammar, law, positive=False)
    return np.bincount(grammar.prod_rule, Q * _gamma(grammar, charge), minlength=len(grammar.rules))


def radius(grammar: Grammar, law: Any) -> float:
    """`ρ(M_Q)`, the largest over the components of the condensation (floating point)."""
    return float(component_radii(grammar, _law(grammar, law, positive=False)).max(initial=0.0))


# -- I.D22: share scales and the discounted expected charge ---------------------------------------


def share_scale(grammar: Grammar, shares: Any) -> np.ndarray:
    """`ms_R(m) = Σ_{p∈R} m_p / n_R` per rule, for unnormalised shares `m` (I.D22)."""
    m = _shares(grammar, shares)
    return np.bincount(grammar.prod_rule, m, minlength=len(grammar.rules)) / grammar.n


def discounted_expected_charge(grammar: Grammar, law: Any, scale: float, charge: Any = None) -> np.ndarray:
    """`Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)^{-1} d^γ_Q` per rule, for a proper law and `𝔰 > ρ(M_Q)` (I.D22).

    `ρ(M_Q) < 𝔰` is certified first (`linear.below_one`): refused otherwise, `Undecided` within rounding.
    """
    Q = _law(grammar, law, positive=False)
    s = _scale(scale)
    M = linear.mean_matrix(grammar, Q, sparse=True)
    if not linear.below_one(M, scale=s):
        raise Refused(f"the discounted expected charge is read at a share scale above ρ(M_Q); 𝔰 = {s:.12g} is not "
                      f"(ρ ≈ {float(component_radii(grammar, Q).max(initial=0.0)):.12g})")
    d = np.bincount(grammar.prod_rule, Q * _gamma(grammar, charge), minlength=len(grammar.rules))
    return linear.resolvent_solve(M / s, d / s, parts=linear.blocks(grammar))


def discounted_expected_charge_through(grammar: Grammar, law: Any, scale: float, charge: Any = None) -> np.ndarray:
    """`Γ̄^{γ,𝔰}_Q(p) = γ(p) + Σ_S c_p(S) Γ̄^{γ,𝔰}_Q(S)` per production (I.D22)."""
    y = discounted_expected_charge(grammar, law, scale, charge)
    return _gamma(grammar, charge) + grammar.C_sparse @ y


# -- I.D23, I.43: the chart at a share scale and the family of a law ------------------------------


def read_off_at_scale(grammar: Grammar, law: Any, scale: float, charge: Any = None) -> np.ndarray:
    """`m′(𝔰)_p = n_R Q(p|R) Γ̄^{γ,𝔰}_Q(p) / (𝔰 Γ̄^{γ,𝔰}_Q(R))`, the share vector of `Q` at share scale `𝔰` (I.D23).

    The denominator is read as the row's own total `Σ_q Q(q|R) Γ̄^{γ,𝔰}_Q(q)`, which is `𝔰 Γ̄^{γ,𝔰}_Q(R)` at the
    resolvent's solution (as `chart.read_off` does at `𝔰 = 1`), so every row sums to `n_R` up to rounding.
    """
    Q = _law(grammar, law)
    work = Q * discounted_expected_charge_through(grammar, Q, scale, charge)
    r = grammar.prod_rule
    return grammar.n[r] * work / np.bincount(r, work, minlength=len(grammar.rules))[r]


def _price_unnormalised(grammar: Grammar, shares: np.ndarray, gamma: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`(P_{γ,m}, Γ̄_{γ,m})` at unnormalised shares `m > 0`, on the hand-built system (I.12(a)): the fixed point by
    `solve.solve_system`, the rows `P(p|R) = m_p x(R)/(n_R γ_x(p))`. Nothing is installed."""
    from .solve import solve_system  # the solve sits above this module's imports

    if not (shares.shape == (len(grammar.productions),) and np.all(shares > 0) and np.all(np.isfinite(shares))):
        raise InvalidArgument("unnormalised shares: one positive finite value per production")
    sys = global_system(grammar, gamma, shares)
    x, _, _ = solve_system(sys)
    x = np.asarray(x, dtype=float)
    r = grammar.prod_rule
    return shares * x[r] / (grammar.n[r] * through(sys, x)), x


def chart_at_scale(grammar: Grammar, shares: Any, scale: float, charge: Any = None) -> np.ndarray:
    """`χ^𝔰_γ(m′) = P_{γ,𝔰m′}`: the pricing output at the unnormalised shares `𝔰m′`, a proper strictly positive
    law with `ρ < 𝔰` (I.D23, I.43(c)). A reading on a hand-built system: nothing is installed."""
    m = _shares(grammar, shares)
    return _price_unnormalised(grammar, _scale(scale) * m, _gamma(grammar, charge))[0]


def law_family_shares(grammar: Grammar, law: Any, y: Any, charge: Any = None) -> np.ndarray:
    """`m^y_p = n_R Q(p|R) y(p)/y(R)` with `y(p) = γ(p) + Σ_S c_p(S) y(S)`, for `y > 0` per rule: unnormalised
    shares pricing `Q` with fixed point `y` (I.43(a)); their share scale is `(d^γ_Q + M_Q y)/y` (I.43(b))."""
    Q = _law(grammar, law)
    y = np.asarray(y, dtype=float)
    if y.shape != (len(grammar.rules),) or not np.all(np.isfinite(y) & (y > 0)):
        raise InvalidArgument("y: one positive finite value per rule")
    r = grammar.prod_rule
    return grammar.n[r] * Q * (_gamma(grammar, charge) + grammar.C_sparse @ y) / y[r]


@dataclass(frozen=True, eq=False)
class GrowthBounds:
    """I.43(e) at unnormalised shares `m`: `law = P_{γ,m}`, `fixed_point = Γ̄_{γ,m}`, `scale = ms(m)`, and
    `lower ≤ ρ(M_Q) ≤ upper` with `lower = min_R(ms_R − d/Γ̄)`, `upper = max_R(ms_R − d/Γ̄)`."""

    law: np.ndarray
    fixed_point: np.ndarray
    scale: np.ndarray
    lower: float
    upper: float


def growth_rate_bounds(grammar: Grammar, shares: Any, charge: Any = None) -> GrowthBounds:
    """The growth rate read off any unnormalised shares (I.43(e)): `d^γ_Q + M_Q Γ̄ = ms(m) ⊙ Γ̄`, so
    `ρ(M_Q)` lies between the least and the largest `ms_R(m) − d^γ_Q(R)/Γ̄(R)`."""
    m = _shares(grammar, shares)
    gamma = _gamma(grammar, charge)
    Q, x = _price_unnormalised(grammar, m, gamma)
    d = np.bincount(grammar.prod_rule, Q * gamma, minlength=len(grammar.rules))
    ms = share_scale(grammar, m)
    rate = ms - d / x
    return GrowthBounds(Q, x, ms, float(rate.min()), float(rate.max()))


# -- I.D25: Perron vectors, the size-biased production law, the wall share ------------------------


@dataclass(frozen=True, eq=False)
class PerronVectors:
    """The Perron data of `M_Q` on a cyclic component `C` (I.D25): `rules` its rule indices, `radius`
    `ρ(M_Q|_C) > 0`, `right` (`M_Q|_C v = ρ_C v`, normalised `Σ_C v = 1`) and `left` (`uᵀ M_Q|_C = ρ_C uᵀ`,
    normalised `u·v = 1`), both strictly positive on `C` and zero off it (arrays over every rule)."""

    rules: np.ndarray
    radius: float
    right: np.ndarray
    left: np.ndarray


def component_radii(grammar: Grammar, Q: np.ndarray) -> np.ndarray:
    """`ρ(M_Q|_C)` per component `C` of the condensation, bottom-up (0 for an acyclic one)."""
    parts = [np.array(c.rules, dtype=np.int64) for c in grammar.condensation]
    blocks = linear.diagonal_blocks(linear.mean_matrix(grammar, Q, sparse=True), parts)
    return np.array([component_radius(B) if c.cyclic else 0.0 for c, B in zip(grammar.condensation, blocks)])


def perron_vectors(grammar: Grammar, law: Any, component: Any) -> PerronVectors:
    """The right and left Perron vectors of `M_Q` on the cyclic component of the rule `component` (I.D25)."""
    Q = _law(grammar, law)
    C = _rule_set(grammar, component)
    (B,) = linear.diagonal_blocks(linear.mean_matrix(grammar, Q, sparse=True), [C])
    rho, v = perron(B)
    _, u = perron(B.T)
    v = v / v.sum()
    u = u / (u @ v)
    right, left = np.zeros(len(grammar.rules)), np.zeros(len(grammar.rules))
    right[C], left[C] = v, u
    return PerronVectors(C, rho, right, left)


def size_biased_law(grammar: Grammar, law: Any, component: Any) -> np.ndarray:
    """`Q^sb_C(p|R) = Q(p|R)(Σ_{S∈C} c_p(S) v_C(S))/(ρ_C v_C(R))` at the productions of the rules of the cyclic
    component `C` of `component`; NaN at every other production (I.D25). A proper row at every `R ∈ C`, zero
    exactly at its exits, free of the charge (I.44(a))."""
    Q = _law(grammar, law)
    pf = perron_vectors(grammar, Q, component)
    r = grammar.prod_rule
    out = Q * (grammar.C_sparse @ pf.right) / (pf.radius * np.where(pf.right[r] > 0, pf.right[r], 1.0))
    return np.where(np.isin(r, pf.rules), out, np.nan)


def size_biased_shares(grammar: Grammar, law: Any, component: Any) -> np.ndarray:
    """`m^sb_C(Q)_p = n_R Q^sb_C(p|R)` on the rules of `C` (NaN elsewhere): a closed share vector of the rules of
    `C` whose support is not productive, a point of the wall (I.D25, I.44(a), VI.38(a))."""
    return grammar.n[grammar.prod_rule] * size_biased_law(grammar, law, component)


def wall_shares(grammar: Grammar, law: Any, direction: Any) -> np.ndarray:
    """`n_R Q(p|R)(Σ_S c_p(S) y(S))/y(R)` at the rules with `y(R) > 0`, NaN elsewhere: the share vector of `Q`'s
    size-biased production law in the direction `y ≥ 0` (VI.37(a)); at `y = v_C` on `C` it is `m^sb_C(Q)`."""
    Q = _law(grammar, law, positive=False)
    y = np.asarray(direction, dtype=float)
    if y.shape != (len(grammar.rules),) or not np.all(np.isfinite(y) & (y >= 0)):
        raise InvalidArgument("direction: one nonnegative finite value per rule")
    r = grammar.prod_rule
    out = grammar.n[r] * Q * (grammar.C_sparse @ y) / np.where(y[r] > 0, y[r], 1.0)
    return np.where(y[r] > 0, out, np.nan)


# -- I.44(e): the two ends of the dial ------------------------------------------------------------


def far_end_shares(grammar: Grammar, law: Any, charge: Any = None) -> np.ndarray:
    """`lim_{𝔰→∞} m′(𝔰)_p = n_R Q(p|R) γ(p) / d^γ_Q(R)`: the share of the charge per node paid at the node (I.44(e)(i))."""
    Q = _law(grammar, law)
    work = Q * _gamma(grammar, charge)
    r = grammar.prod_rule
    return grammar.n[r] * work / np.bincount(r, work, minlength=len(grammar.rules))[r]


def _brackets(grammar: Grammar, Q: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
    """`(ρ, the radius of each component, its bracket [X] = [ρ(M_Q|_X) = ρ])`, in bottom-up order."""
    radii = component_radii(grammar, Q)
    rho = float(radii.max(initial=0.0))
    return rho, radii, (rho > 0) & (radii >= rho * (1 - RADIUS_TIE))


def pole_order(grammar: Grammar, law: Any) -> np.ndarray:
    """`ord(R)`: the largest number of components of spectral radius `ρ(M_Q)` met along a chain of components,
    each reachable from the one before, starting at the component of `R` (I.44(e)(ii)); per rule."""
    Q = _law(grammar, law)
    _, _, bracket = _brackets(grammar, Q)
    return _orders(grammar, bracket)[grammar.component_of]


def _orders(grammar: Grammar, bracket: np.ndarray) -> np.ndarray:
    """`ord` per component, bottom-up: its bracket plus the largest `ord` of a component it references."""
    comp, C = grammar.component_of, grammar.C_sparse.tocoo()
    below: list[set[int]] = [set() for _ in grammar.condensation]
    for p, S in zip(C.row, C.col):
        a, b = comp[grammar.prod_rule[p]], comp[S]
        if a != b:
            below[a].add(int(b))
    order = np.zeros(len(grammar.condensation), dtype=np.int64)
    for k in range(len(grammar.condensation)):  # bottom-up: every referenced component comes first
        order[k] = int(bracket[k]) + max((order[j] for j in below[k]), default=0)
    return order


def leading_coefficient(grammar: Grammar, law: Any, charge: Any = None) -> np.ndarray:
    """`lc(R) = lim_{𝔰↓ρ} (𝔰 − ρ)^{ord(R)} Γ̄^{γ,𝔰}_Q(R) ∈ (0, ∞)`, by I.44(e)(ii)'s block formulas, component by
    component up the condensation (`ρ > 0`): with `fd_X = [ord(X) = [X]] d^γ_Q + Σ_{S below X, ord(S) = ord(X) −
    [X]} M_Q(·, S) lc(S)`, `lc|_X = v_X ⟨u_X, fd_X⟩/⟨u_X, v_X⟩` when `[X] = 1`, else `(ρI − M_Q|_X)^{-1} fd_X`."""
    Q = _law(grammar, law)
    rho, _, bracket = _brackets(grammar, Q)
    if not rho > 0:
        raise InvalidArgument("the leading coefficient is read at ρ(M_Q) > 0 (a cyclic component); at ρ = 0 the "
                              "near end is read by heights (near_end_shares)")
    M = linear.mean_matrix(grammar, Q, sparse=True)
    d = np.bincount(grammar.prod_rule, Q * _gamma(grammar, charge), minlength=len(grammar.rules))
    order = _orders(grammar, bracket)
    rule_order = order[grammar.component_of]
    lc = np.zeros(len(grammar.rules))
    done = np.zeros(len(grammar.rules), dtype=bool)
    for k, c in enumerate(grammar.condensation):
        X = np.array(c.rules, dtype=np.int64)
        target = order[k] - int(bracket[k])
        fd = (d[X] if order[k] == int(bracket[k]) else 0.0) + M[X] @ np.where(done & (rule_order == target), lc, 0.0)
        B = M[X][:, X]
        if bracket[k]:
            _, v = perron(B)
            _, u = perron(B.T)
            lc[X] = v * (u @ fd) / (u @ v)
        else:
            lc[X] = linear.resolvent_solve(B / rho, fd / rho)
        done[X] = True
    return lc


def _heights(grammar: Grammar) -> np.ndarray:
    """The greatest height of a derivation from each rule (no cyclic component): a terminal production has one."""
    h = np.zeros(len(grammar.rules), dtype=np.int64)
    C = grammar.C_sparse
    for c in grammar.condensation:  # bottom-up
        R = c.rules[0]
        for p in np.flatnonzero(grammar.prod_rule == R):
            refs = C.indices[C.indptr[p]:C.indptr[p + 1]]
            h[R] = max(h[R], 1 + (int(h[refs].max()) if len(refs) else 0))
    return h


def near_end_shares(grammar: Grammar, law: Any, charge: Any = None) -> np.ndarray:
    """`lim_{𝔰↓ρ} m′(𝔰)`, the near end of the dial (I.44(e)(ii), (iii)).

    At `ρ > 0`: `n_R Q(p|R)(Σ_{S: ord(S) = ord(R)} c_p(S) lc(S) + [ord(R) = 0] γ(p)) / (ρ lc(R))` — the size-biased
    shares `m^sb_C(Q)` at a rule of a component `C` of radius `ρ`, free of the charge. At `ρ = 0` (no cyclic
    component; `𝔰 ↓ 0`): the closed share vector `n_R Q(p|R) A_p / Σ_q Q(q|R) A_q`, where `A_p` collects the
    leading coefficients of the references of `p` of greatest height (`γ(p)` at a rule of height one), positive
    exactly at the productions that begin a derivation of greatest height from `R`.
    """
    Q = _law(grammar, law)
    gamma = _gamma(grammar, charge)
    r, C = grammar.prod_rule, grammar.C_sparse
    if not any(c.cyclic for c in grammar.condensation):
        h = _heights(grammar)
        a = np.zeros(len(grammar.rules))
        A = np.zeros(len(grammar.productions))
        for c in grammar.condensation:  # bottom-up
            R = c.rules[0]
            ps = np.flatnonzero(r == R)
            if h[R] == 1:
                A[ps] = gamma[ps]
            else:
                top = (h == h[R] - 1).astype(float)
                A[ps] = C[ps] @ (top * a)
            a[R] = Q[ps] @ A[ps]
        work = Q * A
    else:
        rho, _, bracket = _brackets(grammar, Q)
        lc = leading_coefficient(grammar, Q, gamma)
        order = _orders(grammar, bracket)[grammar.component_of]
        refs = C.tocoo()
        same = order[refs.col] == order[r[refs.row]]  # the references with ord(S) = ord(R)
        through_same = np.bincount(refs.row, refs.data * lc[refs.col] * same, minlength=len(r))
        work = Q * (through_same + np.where(order[r] == 0, gamma, 0.0))
        return grammar.n[r] * work / (rho * lc[r])
    return grammar.n[r] * work / np.bincount(r, work, minlength=len(grammar.rules))[r]


# -- I.D24: the thinned skeleton and the thinned law ----------------------------------------------


@dataclass(frozen=True, eq=False)
class ThinnedSkeleton:
    """`G^thin` (I.D24): `grammar` its skeleton, `origin` the production `p` of `G` behind each production
    `(p, A)` (forgetting the thinning), `kept` the positions `A` of the references of `p` it keeps, and
    `dropped` the number `k_p − |A|` it drops; `source` is `G`."""

    source: Grammar
    grammar: Grammar
    origin: np.ndarray
    kept: tuple[tuple[int, ...], ...]
    dropped: np.ndarray

    def lift(self, values: Any) -> np.ndarray:
        """A per-production value of `G` read on `G^thin` through forgetting (`values[origin]`): the charge of
        `G^thin` is `γ(p)` at every `(p, A)`, given as this fixed charge."""
        refuse_nan(values, "the per-production values")
        return np.asarray(values, dtype=float)[self.origin]

    def forget(self, values: Any) -> np.ndarray:
        """A per-production value of `G^thin` summed over the kept sets: one value per production of `G`."""
        refuse_nan(values, "the per-production values")
        return np.bincount(self.origin, np.asarray(values, dtype=float), minlength=len(self.source.productions))


def thinned_skeleton(grammar: Grammar, max_productions: int = MAX_THINNED) -> ThinnedSkeleton:
    """`G^thin`: the rules of `G` and, for every production `p` and every set `A` of its reference positions
    (`A = ∅` included), one production `(p, A)` with `p`'s tokens and cost and the references at `A` (I.D24)."""
    refs_of = [[j for j, s in enumerate(p.body) if isinstance(s, Ref)] for p in grammar.productions]
    total = sum(2 ** len(js) for js in refs_of)
    if total > max_productions:
        raise Refused(f"the thinned skeleton has {total} productions (Σ_p 2^(references of p)), above {max_productions}")
    rules: dict[str, list[Any]] = {name: [] for name in grammar.rules}
    made: dict[tuple[str, int], tuple[int, tuple[int, ...]]] = {}
    for k, p in enumerate(grammar.productions):
        js = refs_of[k]
        for size in range(len(js) + 1):
            for A in itertools.combinations(range(len(js)), size):
                keep = {js[a] for a in A}
                body = [s for j, s in enumerate(p.body) if not isinstance(s, Ref) or j in keep]
                made[(p.rule, len(rules[p.rule]))] = (k, A)
                rules[p.rule].append((body, {"cost": p.cost}))
    G = Grammar(rules, start=grammar.start)
    pairs = [made[(q.rule, q.index)] for q in G.productions]
    origin = np.array([k for k, _ in pairs], dtype=np.int64)
    kept = tuple(A for _, A in pairs)
    dropped = np.array([len(refs_of[k]) - len(A) for k, A in pairs], dtype=np.int64)
    return ThinnedSkeleton(grammar, G, origin, kept, dropped)


def thinned_law(thin: ThinnedSkeleton, law: Any, scale: float) -> np.ndarray:
    """`Q^thin_𝔰((p, A)|R) = Q(p|R) 𝔰^{−|A|}(1 − 1/𝔰)^{k_p − |A|}` on `G^thin`, for `𝔰 ≥ 1`: each reference kept
    independently with probability `1/𝔰` (I.D24). A reading of `Q`; for `𝔰 > max(1, ρ)` it is safe (I.44(c))."""
    Q = _law(thin.source, law, positive=False)
    s = _scale(scale)
    if s < 1:
        raise InvalidArgument(f"the thinned law is read at a share scale of at least one, got {s:.12g}")
    size = np.array([len(A) for A in thin.kept], dtype=float)
    return Q[thin.origin] * s ** (-size) * (1 - 1 / s) ** thin.dropped
