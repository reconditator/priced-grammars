"""The charged operator of one fixed-point system, its tangent and the Newton–policy step.

At shares `m` and a state `x ≥ 0` (I.D7): `γ_x(p) = γ(p) + Σ_S c_p(S) x(S)` and
`Φ(x)(R) = n_R / Σ_{p∈R} m_p / γ_x(p)`. `System` is one such system (the whole grammar, `global_system`, or one
component's priced-in system, `solve.py`); here are `Φ`, its residual, its tangent `D_x, Φ^lin_x(0)`
(I.D7, III.D3) and the scaled tangent, the Newton–policy step `x⁺ = (I − D_x)^{-1} Φ^lin_x(0)` (III.D6),
the supersolution test (I.11(a)), the factor a near-supersolution certifies (I.9(c)), and the
structural bound `B` over witness productions (I.D9). `solve` re-exports every name.

`operator_bounds` is `Φ` under outward rounding: `lo ≤ Φ(x) ≤ hi` in exact arithmetic for the stored
charge, counts and shares, from a-priori error bounds of each float operation followed by `nextafter`
outward (`certify`). On it rest the CHECKED tests of a bracket (I.11): `is_subsolution` (`Φ(y) ≥ y`,
so `y ≤ Γ̄`, I.11(b)) and `is_checked_supersolution` (`Φ(y) ≤ y`, so `Γ̄ ≤ y`, I.11(a)).

Also the remainder and the error source of a trial state (`remainder`, `error_source`; III.D5, III.4),
and the mean-shape operators of I.D17 (`mean_shape_operator`: the operator, its induced law, its own share
vector and its derivative) with the rung axis's fixed point (`rung_fixed_point`, I.17), measurements
that install nothing.

## Implements
I.D7, I.D9, I.9(c), I.11(a), (b), III.D3, III.D6 (the pieces `solve.py` iterates); III.D5, III.4;
I.D17, I.17(a)–(h) (I.17).

## Scope
Floating point; only `operator_bounds`, the two checked tests and `upper_bound_factor` count rounding
(IEEE-754 round-to-nearest assumed, as in `certify`). `is_supersolution` is the float test with a relative slack
and certifies nothing by itself. The tangent is aggregated from the sparse references, dense for a
system within `DENSE_BLOCK` rules and sparse past it.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp

from . import graph
from .certify import SUBNORMAL, down, mulvec_bounds, up
from .certify import gamma as dot_error
from .errors import InvalidArgument, SolveFailed
from .grammar import Grammar
from .linear import DENSE_BLOCK, resolvent_solve
from .maps import refuse_nan

SUPERSOLUTION_SLACK = 1e-12


@dataclass(frozen=True, eq=False)
class System:
    """One fixed-point system `x = Φ(x)`: the whole grammar, or a component's priced-in system.

    `C[p, S]` counts the references of production `p` to the system's rules (a sparse matrix, or a
    dense array built by hand); `rule_of[p]` is the system rule of `p`;
    `gamma` is the (effective) charge, `m` the shares, `n` the production counts.
    """

    gamma: np.ndarray
    C: np.ndarray
    m: np.ndarray
    n: np.ndarray
    rule_of: np.ndarray

    @property
    def size(self) -> int:
        """The number of rules of the system."""
        return len(self.n)


def global_system(grammar: Grammar, gamma: np.ndarray, m: np.ndarray, cut: bool = False) -> System:
    """The undecomposed system of the whole grammar, or of its cut skeleton when `cut` (I.D14). A
    charge or share that is NaN is refused."""
    if not len(gamma) == len(m) == len(grammar.productions):
        raise InvalidArgument(f"a system reads one charge and one share per production ({len(grammar.productions)}), "
                              f"got {len(gamma)} and {len(m)}")
    keys = tuple(p.key for p in grammar.productions) if np.isnan(gamma).any() or np.isnan(m).any() else ()
    refuse_nan(gamma, "the charge", keys)
    refuse_nan(m, "the shares", keys)
    C = grammar.references(cut)
    return System(gamma, C.astype(float), m, grammar.n.astype(float), grammar.prod_rule)


# -- the operator and its tangent ---------------------------------------------------------------


def through(sys: System, x: np.ndarray) -> np.ndarray:
    """`γ_x(p) = γ(p) + Σ_S c_p(S) x(S)`, the production charge at state `x`."""
    return sys.gamma + sys.C @ x


def operator(sys: System, x: np.ndarray) -> np.ndarray:
    """`Φ(x)(R) = n_R / Σ_{p∈R} m_p / γ_x(p)`."""
    return sys.n / np.bincount(sys.rule_of, sys.m / through(sys, x), minlength=sys.size)


def residual(sys: System, x: np.ndarray) -> float:
    """`max_R |Φ(x)(R) − x(R)| / x(R)`, the relative residual of a state."""
    return float(np.max(np.abs(operator(sys, x) - x) / x)) if sys.size else 0.0


def tangent(sys: System, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """The tangent map and its affine part at `x` (I.D7, III.D3):

    `D_x(R,S) = (Φ(x)(R)²/n_R) Σ_{p∈R} m_p c_p(S)/γ_x(p)²`,
    `Φ^lin_x(0)(R)   = (Φ(x)(R)²/n_R) Σ_{p∈R} m_p γ(p)/γ_x(p)²`.
    Computed through the ratios `Φ(x)(R)/γ_x(p)`, so no square of a charge is ever formed.
    """
    a = operator(sys, x)[sys.rule_of] / through(sys, x)
    coef = sys.m * a**2 / sys.n[sys.rule_of]
    return _by_rule(sys, coef), np.bincount(sys.rule_of, coef * sys.gamma, minlength=sys.size)


def scaled_tangent(sys: System, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """The tangent in `x`-scaled coordinates: `D̃(R,S) = D_x(R,S) x(S)/x(R)`, `k̃(R) = Φ^lin_x(0)(R)/x(R)`.

    Each term is a product of bounded ratios, `(m_p/n_R) · (Φ(x)(R)/γ_x(p)) · (Φ(x)(R)/x(R)) ·
    (c_p(S) x(S)/γ_x(p))`, so the scaled system is free of the charge scale. At a supersolution its
    row sums `(Φ(x) − Φ^lin_x(0))/x` are below one.
    """
    gamma_x = through(sys, x)
    phi = operator(sys, x)
    r = sys.rule_of
    coef = (sys.m / sys.n[r]) * (phi[r] / gamma_x) * (phi[r] / x[r]) / gamma_x
    return _by_rule(sys, coef, x), np.bincount(r, coef * sys.gamma, minlength=sys.size)


def _by_rule(sys: System, coef: np.ndarray, x: np.ndarray | None = None):
    """`D(R, S) = Σ_{p∈R} coef(p) c_p(S) [x(S)]`, `size × size`: aggregated from the sparse `C`, dense
    for a system within `DENSE_BLOCK` rules and sparse past it (the solves read either)."""
    C = sp.csr_matrix(sys.C)
    agg = sp.csr_matrix((coef, (sys.rule_of, np.arange(len(coef)))), shape=(sys.size, len(coef)))
    D = (agg @ C).tocsr()
    if x is not None:
        D.data *= x[D.indices]
    return D.toarray() if sys.size <= DENSE_BLOCK else D


def newton_step(sys: System, x: np.ndarray) -> np.ndarray | None:
    """The Newton–policy step `x⁺ = (I − D_x)^{-1} Φ^lin_x(0)` (III.D6), solved as `x · (I − D̃)^{-1} k̃`.

    None when the scaled system has no positive finite solution (then `ρ(D_x) ≥ 1`, III.9(f)).
    """
    if not np.all(x > 0):
        return None
    D, k = scaled_tangent(sys, x)
    try:
        u = resolvent_solve(D, k)
    except np.linalg.LinAlgError:
        return None
    z = u * x
    return z if np.all(np.isfinite(z)) and np.all(z > 0) else None


def is_supersolution(sys: System, y: np.ndarray, slack: float = SUPERSOLUTION_SLACK) -> bool:
    """`Φ(y) ≤ (1 + slack)·y`, checked by one evaluation of `Φ` (I.11(a) when `slack = 0`)."""
    y = np.asarray(y, dtype=float)
    if not (np.all(np.isfinite(y)) and np.all(y > 0)):
        return False
    return bool(np.all(operator(sys, y) <= y * (1 + slack)))


def operator_bounds(sys: System, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`(lo, hi)` with `lo ≤ Φ(x) ≤ hi` in exact arithmetic, for a state `x ≥ 0` (outward rounding).

    `γ_x(p) = γ(p) + Σ_S c_p(S) x(S)` is bounded by `certify.mulvec_bounds` (the counts and the
    state taken as exact inputs) and one addition moved one ulp outward; each `m_p/γ_x(p)` one ulp
    outward; each row sum of `k` nonnegative terms by `γ_{k+1}` of itself and `k` subnormals; the
    quotient `n_R/Σ` one ulp outward. A row whose lower sum is zero has `hi = inf`.
    """
    x = np.asarray(x, dtype=float)
    C = sys.C if sp.isspmatrix_csr(sys.C) and sys.C.dtype == float else sp.csr_matrix(sys.C, dtype=float)
    with np.errstate(over="ignore", under="ignore", divide="ignore", invalid="ignore"):
        if C.nnz:
            a_lo, a_hi = mulvec_bounds(C, x, entry_error=0.0)
            gamma_x_lo = np.maximum(down(sys.gamma + a_lo), 0.0)
            gamma_x_hi = up(sys.gamma + a_hi)
        else:  # no reference into the system: Γ̄(·) = γ exactly
            gamma_x_lo = gamma_x_hi = np.asarray(sys.gamma, dtype=float)
        t_lo = np.maximum(down(sys.m / gamma_x_hi), 0.0)
        t_hi = up(sys.m / gamma_x_lo)
        k = np.bincount(sys.rule_of, minlength=sys.size).astype(float)
        rel = 2.0 * dot_error(k + 1)
        s_lo = np.bincount(sys.rule_of, t_lo, minlength=sys.size)
        s_hi = np.bincount(sys.rule_of, t_hi, minlength=sys.size)
        s_lo = np.maximum(down(down(s_lo - k * SUBNORMAL) * down(1.0 - rel)), 0.0)
        s_hi = up(up(s_hi + k * SUBNORMAL) * up(1.0 + rel))
        lo = np.maximum(down(sys.n / s_hi), 0.0)
        hi = np.where(s_lo > 0, up(sys.n / s_lo), np.inf)
    return np.where(np.isnan(lo), 0.0, lo), np.where(np.isnan(hi), np.inf, hi)


def is_subsolution(sys: System, y: np.ndarray) -> bool:
    """`Φ(y) ≥ y` for a state `y ≥ 0`, CHECKED under outward rounding (`operator_bounds`): then
    `y ≤ Γ̄` (I.11(b))."""
    y = np.asarray(y, dtype=float)
    if not (np.all(np.isfinite(y)) and np.all(y >= 0)):
        return False
    return bool(np.all(operator_bounds(sys, y)[0] >= y))


def is_checked_supersolution(sys: System, y: np.ndarray) -> bool:
    """`Φ(y) ≤ y` for a state `y > 0`, CHECKED under outward rounding (`operator_bounds`): then
    `Γ̄ ≤ y` (I.11(a))."""
    y = np.asarray(y, dtype=float)
    if not (np.all(np.isfinite(y)) and np.all(y > 0)):
        return False
    return bool(np.all(operator_bounds(sys, y)[1] <= y))


def upper_bound_factor(sys: System, y: np.ndarray) -> float:
    """A `κ ≥ 1` with `Γ̄ ≤ κ·y`, CHECKED under outward rounding (`operator_bounds`); inf when this
    argument certifies none.

    With `s = max(0, max_R (Φ(y)(R) − y(R))/y(R))`, concavity through zero (I.9(c)) gives
    `Φ(κy) ≤ κΦ(y) − (κ − 1)Φ(0) ≤ κy` once `1/κ ≤ 1 − s·max_R y(R)/Φ(0)(R)`; then `κy` is a
    supersolution and bounds `Γ̄` (I.11(a)). `Φ(y)` is read at its upper end, `Φ(0)` at its lower, and
    `κ` is rounded up, so at `y = Γ̄` in floats it is a few roundings above one; it is one where `Φ(y) ≤ y`
    is checked.
    """
    y = np.asarray(y, dtype=float)
    if not (np.all(np.isfinite(y)) and np.all(y > 0)):
        return float("inf")
    phi = operator_bounds(sys, y)[1]
    if np.all(phi <= y):
        return 1.0
    phi0 = operator_bounds(sys, np.zeros(sys.size))[0]
    with np.errstate(over="ignore", divide="ignore"):
        return concavity_factor(float(np.max(up(up(phi - y) / y))), float(np.max(up(y / phi0))))


def concavity_factor(excess: float, ratio: float) -> float:
    """`1/(1 − s·t)` rounded up, for upper bounds `s` of `max_R (Φ(y)(R) − y(R))/y(R)` and `t` of
    `max_R y(R)/Φ(0)(R)` (`upper_bound_factor`); inf where `s·t` is not below one."""
    gap = float(down(1.0 - up(excess * ratio)))
    return float(up(1.0 / gap)) if gap > 0 else float("inf")


def _bound(
    C: np.ndarray, rule_of: np.ndarray, n_rules: int, gamma: np.ndarray, m: np.ndarray, n: np.ndarray
) -> np.ndarray:
    C = sp.csr_matrix(C, dtype=float)
    depth, witness = graph.productivity(C, rule_of, n_rules)
    B = np.zeros(n_rules)
    with np.errstate(over="ignore", invalid="ignore", divide="ignore"):  # a share below 1e-308: B is inf
        for r in np.argsort(depth, kind="stable"):
            p = witness[r]
            lo, hi = C.indptr[p], C.indptr[p + 1]  # the witness's references, read off the CSR arrays
            B[r] = n[r] / m[p] * (gamma[p] + C.data[lo:hi] @ B[C.indices[lo:hi]])
    return B


# -- the remainder and the error source of a trial state (III.D5, III.4) ----------------------------


def _gap_terms(sys: System, x: np.ndarray, gbar: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """`(γ_x(p), γ_Γ̄(p), (Φ(x)(R)/γ_x(p) − Γ̄(R)/γ_Γ̄(p))²)` over the productions."""
    refuse_nan(x, "the state")
    refuse_nan(gbar, "the solved charges")
    x, gbar = np.asarray(x, dtype=float), np.asarray(gbar, dtype=float)
    gamma_x, gamma_g = through(sys, x), through(sys, gbar)
    r = sys.rule_of
    gap = (operator(sys, x)[r] / gamma_x - gbar[r] / gamma_g) ** 2
    return gamma_x, gamma_g, gap


def remainder(sys: System, x: np.ndarray, gbar: np.ndarray) -> np.ndarray:
    """The remainder of the trial state `x` against `Γ̄` (III.D5; III.4):

    `rem_x(R) = (1/n_R) Σ_{p∈R} m_p γ_x(p) (Φ(x)(R)/γ_x(p) − Γ̄(R)/Γ̄(p))²`, `Γ̄(p) = γ_Γ̄(p)`.

    At the fixed point `Γ̄` it is the exact gap of the tangent: `Φ(x) = Γ̄ + J(x − Γ̄) − rem_x` with
    `rem_x ≥ 0` at every trial state, and `e_x = (I − J)ξ + rem_x` (III.4, first and second clauses).
    """
    gamma_x, _, gap = _gap_terms(sys, x, gbar)
    return np.bincount(sys.rule_of, sys.m * gamma_x * gap, minlength=sys.size) / sys.n


def error_source(sys: System, x: np.ndarray, gbar: np.ndarray) -> np.ndarray:
    """The fixed-point-weighted error source of `x` against `Γ̄` (III.D5; III.4):

    `src_x(R) = (1/n_R) Σ_{p∈R} m_p Γ̄(p) (Φ(x)(R)/γ_x(p) − Γ̄(R)/Γ̄(p))²`
    `= Γ̄(R)·⟨(υ_R t − 1)²⟩_R` (`υ_R = Φ(x)(R)/Γ̄(R)`, `t_p = Γ̄(p)/γ_x(p)`, the average under the pricing
    output). At a supersolution `src_x ≤ rem_x ≤ (1 + ξ^rel_∞) src_x` and
    `‖src_x‖_{Γ̄} ≤ (ξ^rel_∞)²/(1 + ξ^rel_∞)` (III.4).
    """
    _, gamma_g, gap = _gap_terms(sys, x, gbar)
    return np.bincount(sys.rule_of, sys.m * gamma_g * gap, minlength=sys.size) / sys.n


# -- mean shapes and the rung axis (I.D17, I.17) ---------------------------------------------------

RUNG_TOLERANCE = 1e-10  # the largest relative residual a returned rung fixed point may have
RUNG_REACH = 1e-6  # and how far, relative, that residual may place it from a fixed point, to first order


@dataclass(frozen=True, eq=False)
class MeanShape:
    """The mean-shape operator `Φ_φ` of one system at its shares (I.D17; I.17):

    `Φ_φ(x)(R) = Σ_{p∈R} m_p u_p φ(u_p) / Σ_{p∈R} m_p φ(u_p)`, `u_p = γ_x(p)`.

    `phi` is the shape, positive on the positive reals (a callable on arrays), or a number `r` for the
    rung `φ(u) = u^r`, evaluated in logarithms so no power over- or underflows. `φ = 1/u` (`r = −1`)
    is the charged operator `operator(sys, ·)`. A measurement: nothing here is installed.
    """

    system: System
    phi: Any

    @property
    def rung(self) -> float | None:
        """`r` when the shape is the rung `u^r`, else None."""
        return None if callable(self.phi) else float(self.phi)

    def _weights(self, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`(u_p, w_p)` with `w_p ∝ m_p φ(u_p)` normalised per rule to sum to one (the induced law)."""
        sys = self.system
        u = through(sys, np.asarray(x, dtype=float))
        r = sys.rule_of
        if self.rung is not None:
            logw = np.log(sys.m) + self.rung * np.log(u)
            top = np.full(sys.size, -np.inf)
            np.maximum.at(top, r, logw)
            w = np.exp(logw - top[r])
        else:
            shape = np.asarray(self.phi(u), dtype=float)
            if not np.all(np.isfinite(shape) & (shape > 0)):
                raise InvalidArgument("a mean shape is positive and finite at every production's charge; this one is not "
                                      f"at u = {u[np.argmin(np.isfinite(shape) & (shape > 0))]:.6g} (I.D17)")
            w = sys.m * shape
        return u, w / np.bincount(r, w, minlength=sys.size)[r]

    def __call__(self, x: np.ndarray) -> np.ndarray:
        """`Φ_φ(x)`, the `Q_x`-average of the production charges `u_p` at every rule."""
        u, q = self._weights(x)
        return np.bincount(self.system.rule_of, q * u, minlength=self.system.size)

    def law(self, x: np.ndarray) -> np.ndarray:
        """The law the shape induces at `x`, `Q_x(p|R) = m_p φ(u_p)/Σ_q m_q φ(u_q)` (I.17(a)).

        It is the pricing output read at the shares `shares(x)` and the state `Φ_φ(x)`:
        `Q_x(p|R) = m^φ_p Φ_φ(x)(R)/(n_R u_p)`. At a fixed point it is coherent with `x`: proper,
        strictly positive, subcritical, and its expected charge is `x` (I.17(a)).
        A measurement, never installed.
        """
        return self._weights(x)[1]

    def shares(self, x: np.ndarray) -> np.ndarray:
        """The operator's own share vector at `x` (I.17(d), every shape):
        `m^φ_p = n_R m_p h(u_p) / Σ_{q∈R} m_q h(u_q)`, `h(u) = u φ(u)`; then
        `Φ_φ(x) = Φ_{γ,m^φ(x)}(x)`. At the rung `u^r` these are the rung shares
        `n_R m_p u_p^{r+1}/Σ_q m_q u_q^{r+1}`, equal to `m` at `r = −1`. Handed back as a share vector
        (read as itself by `price(shares=…)`)."""
        u, q = self._weights(x)
        sys = self.system
        h = q * u
        return sys.n[sys.rule_of] * h / np.bincount(sys.rule_of, h, minlength=sys.size)[sys.rule_of]

    def tangent(self, x: np.ndarray):
        """`∂Φ_φ(x)(R)/∂x(S) = Σ_{p∈R} Q_x(p|R) (1 + ε_p (u_p − Φ_φ(x)(R))/u_p) c_p(S)` with
        `ε_p = u φ′(u)/φ(u)` at `u_p`: the rung's `ε = r`; for a callable shape by a central difference."""
        sys = self.system
        u, q = self._weights(x)
        value = np.bincount(sys.rule_of, q * u, minlength=sys.size)
        if self.rung is not None:
            eps = np.full(len(u), self.rung)
        else:
            step = 1e-6 * u
            hi = np.log(np.asarray(self.phi(u + step), dtype=float))
            lo = np.log(np.asarray(self.phi(u - step), dtype=float))
            eps = (hi - lo) / (np.log(u + step) - np.log(u - step))
        coef = q * (1.0 + eps * (u - value[sys.rule_of]) / u)
        return _by_rule(sys, coef)


def mean_shape_operator(sys: System, phi: Any) -> MeanShape:
    """The mean-shape operator `Φ_φ` of `sys` (I.D17): a callable `x ↦ Φ_φ(x)` with the induced law
    `Q_x` (`.law`), its own share vector (`.shares`, I.17(d)) and its derivative (`.tangent`).
    `phi` is a shape positive on `(0, ∞)` or a number `r` (the rung `u^r`). Mirrors I.17(a)–(f)."""
    if not callable(phi):
        phi = float(phi)
        if not np.isfinite(phi):
            raise InvalidArgument(f"a rung is a finite number, got {phi}")
    return MeanShape(sys, phi)


@dataclass(frozen=True, eq=False)
class RungFixedPoint:
    """A fixed point `x = Φ_{u^r}(x) ≥ 0` of the rung operator (I.17(d), (g), (h)); a measurement.

    - `expected_charge` is `x`; by I.17(a) it is the expected charge of the law the rung
      induces there (`law`), which is coherent with it.
    - `shares` is the rung share vector `m^r_p = n_R m_p x_p^{r+1}/Σ_q m_q x_q^{r+1}` (`x_p = γ_x(p)`),
      at which the charged operator equals the rung operator (I.17(d)): pricing at it re-solves
      to `x`. It is handed back, never installed; SHARES takes it back in (`price(shares=…)`).
    - `residual` is `max_R |Φ_{u^r}(x)(R) − x(R)|/x(R)`; `steps` the Newton steps spent.
    """

    rung: float
    expected_charge: np.ndarray
    shares: np.ndarray
    law: np.ndarray
    residual: float
    steps: int


def rung_fixed_point(sys: System, r: float, max_steps: int = 500) -> RungFixedPoint:
    """A nonnegative fixed point of the rung operator `Φ_{u^r}` of `sys` (I.17(h), I.17(h)′, I.17(h)″; I.17(g), (d)).

    It exists on every productive skeleton at every `r < 0`, at equal shares and at any other positive shares
    (I.17(h), `PricedGrammars.Book.ChapterI.exists_rungOp_fixedPoint_of_neg_shares`); the theorem gives no way to find it, and the
    function reports what the continuation finds. At `r ≥ 0` both cases occur at equal shares: on
    the witness skeleton `R → t | ⟨R⟩⟨R⟩` there is none (I.17(h)), while other skeletons have one
    (`R → t | u | v | ⟨R⟩⟨R⟩` at the unit charge has `x = 2` at `r = 0`). Where no fixed point is
    found, `SolveFailed` is raised, naming the rung asked for and the last rung reached. The run: the fixed
    point `Γ̄` of the charged operator (`r = −1`), then continuation in `r` with damped Newton steps on
    `Φ_{u^r}(x) − x` (`MeanShape.tangent`), verified to a relative residual of `RUNG_TOLERANCE` that places the
    state within `RUNG_REACH` of a fixed point. The continuation moves `r` one way: where the curve of fixed
    points turns back before the rung asked for (seen near `r = 0`), it stops there. At `r ≥ −1` the
    fixed point lies above `Γ̄`, at `r ≤ −1` below (I.17(g)). A measurement: it installs nothing and
    edits no law.
    """
    from .solve import solve_system  # upward, inside the function (ARCHITECTURE §3)

    r = float(r)
    if not np.isfinite(r):
        raise InvalidArgument(f"a rung is a finite number, got {r}")
    x, _, _ = solve_system(sys)
    steps, at, stride = 0, -1.0, 0.05
    while at != r:  # continuation in r, the stride halved where a Newton run does not converge
        nxt = r if abs(r - at) <= stride else at + np.sign(r - at) * stride
        try:
            x_next, used = _rung_newton(mean_shape_operator(sys, nxt), x, max_steps)
        except SolveFailed as err:
            stride = min(stride, abs(nxt - at)) / 4.0
            if stride < 1e-6:
                exists = ("a fixed point exists at every r < 0 (I.17(h)), and this continuation did not find it"
                          if r < 0 else "at r ≥ 0 a skeleton can have no fixed point at all (I.17(h))")
                raise SolveFailed(f"no rung fixed point found at r = {r:g}: followed from r = -1 to r = {at:.6g} and no "
                                  f"further ({err}); {exists}", err.residual) from err
            continue
        # the rung enters through `u^r`: a step of a fixed share of `|r|` moves the operator about as much
        x, at, steps, stride = x_next, nxt, steps + used, min(2.0 * stride, 0.25 * max(1.0, abs(nxt)))
    shape = mean_shape_operator(sys, r)
    found = float(np.max(np.abs(shape(x) - x) / x)) if sys.size else 0.0
    if not found <= RUNG_TOLERANCE:
        raise SolveFailed(f"no rung fixed point verified at r = {r} (relative residual {found:.3g})", found)
    return RungFixedPoint(r, x, shape.shares(x), shape.law(x), found, steps)


def _rung_newton(shape: MeanShape, x: np.ndarray, max_steps: int) -> tuple[np.ndarray, int]:
    """Damped Newton on `F(x) = Φ_φ(x) − x` from `x > 0`: `x ← x + t (I − Φ_φ′(x))^{-1} F(x)`, halving `t`
    until the state stays positive and the relative residual falls."""
    def size(z: np.ndarray) -> float:
        with np.errstate(over="ignore", invalid="ignore", divide="ignore"):  # a trial step past the floats: nan
            return float(np.max(np.abs(shape(z) - z) / z))

    now, steps = size(x), 0
    while now > 0.1 * RUNG_TOLERANCE and steps < max_steps:
        steps += 1
        delta = _rung_solve(shape, x, shape(x) - x)
        t = 1.0
        while t > 1e-12:
            with np.errstate(over="ignore", invalid="ignore"):
                z = x + t * delta
            if np.all(np.isfinite(z)) and np.all(z > 0):
                new = size(z)
                if new < now or new <= 0.1 * RUNG_TOLERANCE:
                    break
            t /= 2.0
        else:
            raise SolveFailed(f"Newton's method stalls at r = {shape.rung:.6g}, relative residual {now:.3g}", now)
        x, now = z, new
    if not now <= RUNG_TOLERANCE:
        raise SolveFailed(f"no convergence at r = {shape.rung:.6g} within {max_steps} steps, relative residual "
                          f"{now:.3g}", now)
    # Φ_φ(x) − x stays bounded along a state that runs off to infinity, so its relative residual falls there with
    # no fixed point near: the residual counts only as `(I − Φ_φ′)^{-1}` carries it, at a rounding at least
    reach = float(np.max(np.abs(_rung_solve(shape, x, x) / x)))
    if not reach * (now + np.finfo(float).eps) <= RUNG_REACH:
        raise SolveFailed(f"the state runs off to infinity at r = {shape.rung:.6g} (about {float(np.max(x)):.3g})", now)
    return x, steps


def _rung_solve(shape: MeanShape, x: np.ndarray, source: np.ndarray) -> np.ndarray:
    """`(I − Φ_φ′(x))^{-1} source`."""
    try:
        return resolvent_solve(shape.tangent(x), source)
    except np.linalg.LinAlgError as exc:
        raise SolveFailed(f"the Newton system is singular at r = {shape.rung:.6g}") from exc
