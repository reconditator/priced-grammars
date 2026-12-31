"""Readings at a solved fixed point: the share step, the solve sensitivity, the rate constant, the output law.

A piece of `solve` (its module docstring is the mathematics of the fixed point; `solve` re-exports every
public name here). Each function reads a system at its solved `Γ̄` and installs nothing:

- `share_step`, `ShareStep`, `tangent_margin`: the warm start across a share step `m → m′` at a fixed
  charge (III.19(e), III.19(e)′): the tangent margin `θ`, the first-order predictor and the explicit
  radius `(θ/8)·√(a/(1 + a))` within which the inflated predictor passes the supersolution test.
- `sensitivity`: the derivative of the solution map, `dΓ̄ = (I − J)^{-1}(∂_γΦ·dγ + ∂_mΦ·dm)` (III.20, III.D15).
- `rate_constant`: `υ_min = min_R Φ(0)(R)/Γ̄(R)` (III.D8, III.6).
- `output_at`, `OutputReading`: the output law at unnormalised shares, read off a hand-built system
  (I.12(a), (b)).

## Implements
III.19(e), III.19(e)′ (G36's warm start), III.20, III.D15, III.D8, III.6, I.12(a), (b).

## Scope
Float readings (each docstring says what is checked: `ShareStep.start` alone is checked under outward
rounding).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np

from .certify import certify_radius
from .errors import InvalidArgument, Undecided
from .grammar import Grammar
from .linear import resolvent_solve
from .maps import float_array, refuse_nan
from .operator import System, global_system, is_checked_supersolution, operator, residual, scaled_tangent, through

# -- the warm start across a share step (III.19(e)) ------------------------------------------------


@dataclass(frozen=True, eq=False)
class ShareStep:
    """A share step `m → m′` at a fixed charge, read at the solved `Γ̄` of `(γ, m)` (III.19(e)).

    - `tangent_margin` is `θ = min_R k(R)/Γ̄(R) ∈ (0, 1]`, `k = Γ̄ − JΓ̄ = Φ^lin_{Γ̄}(0)` the tangent constant
      (III.2): `θ = 1 − ‖J‖` in the `Γ̄`-weighted sup norm, and `θ ≥ υ_min`. A float reading.
    - `predictor` is the first-order predictor `x_pred = Γ̄ + dΓ̄`, `dΓ̄ = (I − J)^{-1} ∂_mΦ(Γ̄)·dm` along
      `dm = m′ − m` (III.20, III.D15; one linear solve with `I − J`). It needs no certificate to be
      proposed; `start(a)` offers it to the supersolution test.
    - `step` is `r = max_p |m′_p − m_p|/m_p`, the largest fractional change of a share.
    - `radius(a) = (θ/8)·√(a/(1 + a))`: whenever `r ≤ radius(a)` (i.e. `64 (1 + a) r² ≤ a θ²`) the
      inflated predictor `(1 + a)·x_pred` passes the supersolution test `Φ_{γ,m′}(x) ≤ x` (III.19(e)′, the
      explicit radius). `within(a)` says whether this step is inside it.
    """

    tangent_margin: float
    predictor: np.ndarray
    step: float
    system: System

    def radius(self, a: float) -> float:
        """`(θ/8)·√(a/(1 + a))`, the share step within which `(1 + a)·x_pred` passes the check."""
        if not a > 0:
            raise InvalidArgument("the inflation a must be positive (III.19(e)′)")
        return self.tangent_margin / 8.0 * float(np.sqrt(a / (1.0 + a)))

    def within(self, a: float) -> bool:
        """Whether this step lies within `radius(a)` (`64 (1 + a) r² ≤ a θ²`)."""
        return self.step <= self.radius(a)

    def start(self, a: float = 0.0) -> np.ndarray | None:
        """The inflated predictor `(1 + a)·x_pred` when it passes the supersolution test at `(γ, m′)`,
        CHECKED under outward rounding (`is_checked_supersolution`): then it is a certified start
        (III.19(c), I.11(a)). None when it fails; the start is then `bnd′` or the from-below bracket
        (III.19(e), `certified_start`)."""
        y = (1.0 + a) * self.predictor
        return y if is_checked_supersolution(self.system, y) else None


def tangent_margin(sys: System, solved_charge: np.ndarray) -> float:
    """`θ = min_R k(R)/Γ̄(R)`, `k = Φ^lin_{Γ̄}(0)` the tangent constant at the fixed point (III.2,
    III.19(e)′); read in `Γ̄`-scaled coordinates (`scaled_tangent`), so no charge scale enters."""
    refuse_nan(solved_charge, "the solved charges")
    _, k = scaled_tangent(sys, np.asarray(solved_charge, dtype=float))
    return float(np.min(k))


def share_step(grammar: Grammar, gamma: np.ndarray, m: np.ndarray, solved_charge: np.ndarray,
               new_shares: np.ndarray, cut: bool = False) -> ShareStep:
    """The share step `m → new_shares` at the charge `γ` from the solved `Γ̄` of `(γ, m)` (III.19(e)).

    In `Γ̄`-scaled coordinates `z = dΓ̄/Γ̄` the predictor solves `(I − D̃) z = b̃` with
    `b̃(R) = ∂_mΦ(Γ̄)·dm / Γ̄(R) = −Σ_{p∈R} P(p|R)·dm_p/m_p` (III.D15: `∂_{m_p}Φ(Γ̄)(R) = −Γ̄(R)²/(n_R Γ̄(p))`).
    `cut` reads the cut skeleton (a cut pricing at a frozen charge, II.D13). The vector `solved_charge` must
    be positive and finite in floats (a float reader: at a charge below the smallest double, read
    the step per component in logs instead).
    """
    keys = tuple(grammar.production_positions)
    gamma, m, new_shares = (float_array(v, what) for v, what in
                            ((gamma, "the charge"), (m, "the shares"), (new_shares, "the new shares")))
    for values, what in ((gamma, "the charge"), (m, "the shares"), (new_shares, "the new shares")):
        if values.shape != (len(keys),):
            raise InvalidArgument(f"share_step: {what} holds one value per production ({len(keys)}), "
                                  f"got shape {values.shape}")
        refuse_nan(values, what, keys)
    x = np.asarray(solved_charge, dtype=float)
    if not (np.all(np.isfinite(x)) and np.all(x > 0)):
        raise InvalidArgument("share_step reads a positive finite vector (III.19(e))")
    if not (np.all(m > 0) and np.all(new_shares > 0)):
        raise InvalidArgument("share_step reads strictly positive share vectors (III.19(e))")
    sys = global_system(grammar, gamma, m, cut)
    D, k = scaled_tangent(sys, x)
    gamma_x = through(sys, x)
    r = sys.rule_of
    P = m * x[r] / (sys.n[r] * gamma_x)
    rel = (new_shares - m) / m
    b = -np.bincount(r, P * rel, minlength=sys.size)
    z = resolvent_solve(D, b)
    return ShareStep(float(np.min(k)), x * (1.0 + z), float(np.max(np.abs(rel), initial=0.0)),
                     global_system(grammar, gamma, new_shares, cut))


# -- the rate constant (III.D8) and the solve sensitivity (III.20) ------------------------


def rate_constant(sys: System, solved_charge: np.ndarray) -> float:
    """The rate constant `υ_min = min_R Φ(0)(R)/Γ̄(R)` (III.D8; III.6(a)).

    On an admissible grammar `υ_min ∈ (0, 1]`, `υ_min ≥ γ_min/Γ̄_max` and `υ_min ≥ γ_min/max_R B(R)`
    (`structural_bound`, computable before solving); fair iteration from `0` and from `aΓ̄` closes
    the gap at the rate `(1 − υ_min)^j` per epoch (III.6(b)–(d)). A float reading.
    """
    refuse_nan(solved_charge, "the solved charges")
    x = np.asarray(solved_charge, dtype=float)
    if not sys.size:
        return 0.0
    return float(np.min(operator(sys, np.zeros(sys.size)) / x))


def sensitivity(priced: Any, dgamma: Any = None, dm: Any = None) -> Any:
    """The sensitivity of the solved charges, `dΓ̄ = (I − J)^{-1}(∂_γΦ(Γ̄)·dγ + ∂_mΦ(Γ̄)·dm)` (III.20,
    III.D15): the derivative of the solution map `(γ, m) ↦ Γ̄_{γ,m}` along `(dγ, dm)`.

    `dgamma` and `dm` are directions over the productions (an array, `{rule: [...]}` or
    `{(rule, i): v}`; a production not named moves by zero; omitted, zero). `dm` is any direction of
    the unnormalised shares (rows need not sum to zero). The partials at the fixed point are
    `∂_{γ_p}Φ(Γ̄)(R) = Γ̄(R)² m_p/(n_R Γ̄(p)²)` and `∂_{m_p}Φ(Γ̄)(R) = −Γ̄(R)²/(n_R Γ̄(p))`; `J` is the
    tangent map at `Γ̄`. The solve is one linear system in `Γ̄`-scaled coordinates (`z = dΓ̄/Γ̄`):
    `(I − D̃) z = Σ_p P(p|R)(dγ_p/Γ̄(p) − dm_p/m_p)`. Consequences (III.20): `Γ̄` is nondecreasing
    in every charge coordinate and nonincreasing in every share coordinate, and `Γ̄ + dΓ̄` along
    `dm = m′ − m` is the predictor of III.19(e) (`share_step`). At a cut pricing the solution map
    is that of the cut skeleton at the frozen charge (II.D13). Returns `dΓ̄` by rule (a `NamedArray`).
    A measurement: nothing is installed. A pricing whose charges lie below the smallest double (a component
    family over many components) has no `dΓ̄` a float can hold, and is refused.
    """
    from .chart import per_production  # upward, inside the function (ARCHITECTURE §3)
    from .priced import pricing_of

    priced = pricing_of(priced, "sensitivity")
    grammar = priced.grammar
    x = np.asarray(priced.solved_charge.array, dtype=float)
    gamma = np.asarray(priced.charge.array, dtype=float)
    m = np.asarray(priced.shares.array, dtype=float)
    if not (np.all(np.isfinite(x)) and np.all(x > 0) and np.all(gamma > 0) and np.all(m > 0)):
        raise InvalidArgument(
            "sensitivity: a charge, a solved charge or a share of this pricing lies outside the range of a double, and "
            "so would dΓ̄; at a cut pricing the solved charges of a component scale with its charge alone, so price the "
            "same shares with each component's charge multiplied by a number of its own (cut=True) and read dΓ̄/Γ̄ there")

    def direction(values: Any, what: str) -> np.ndarray:
        if values is None:
            return np.zeros(len(m))
        refuse_nan(values, what, tuple(grammar.production_positions))
        d = per_production(grammar, values, what, whole_rows=False)
        d = np.where(np.isnan(d), 0.0, d)
        if not np.all(np.isfinite(d)):
            raise InvalidArgument(f"{what}: a direction is finite")
        return d

    d_gamma, d_m = direction(dgamma, "dgamma"), direction(dm, "dm")
    sys = global_system(grammar, gamma, m, priced.cut)
    D, _ = scaled_tangent(sys, x)
    through_x = through(sys, x)
    r = sys.rule_of
    P = m * x[r] / (sys.n[r] * through_x)
    b = np.bincount(r, P * (d_gamma / through_x - d_m / m), minlength=sys.size)
    return grammar.rule_map(x * resolvent_solve(D, b))


# -- the output law at unnormalised shares (I.12(a), (b)) ------------------------------------


@dataclass(frozen=True, eq=False)
class OutputReading:
    """The pricing output read off a fixed point of a hand-built system (`output_at`; I.12(a), (b)).

    - `fixed_point`: the fixed point `x` read (`Γ̄`), one value per rule of the system;
    - `rows`: `P(p|R) = m_p x(R)/(n_R γ_x(p))` per production, `γ_x(p) = γ(p) + Σ_S c_p(S) x(S)`;
    - `row_sums`: `Σ_{p∈R} P(p|R) = x(R)/Φ(x)(R)` per rule: one at every rule exactly when `x` is a fixed
      point, whatever the shares sum to (the rows are a proper law at every fixed point);
    - `share_sums`: `Σ_{p∈R} m_p` per rule, against `n_R` (`production_counts`);
    - `mean_matrix`: `M(R, S) = Σ_{p∈R} P(p|R) c_p(S)`, and `spectral_radius` its `ρ(M)`;
    - `accumulated`: the expected charge of the output, `(I − M)^{-1} d` with
      `d(R) = Σ_p P(p|R) γ(p)` (I.D11 read at the output), where `ρ(M) < 1`; None where it is not
      (the output is then not subcritical and the sum diverges);
    - `residual`: the relative residual `max_R |Φ(x)(R) − x(R)|/x(R)` of the state read.
    """

    fixed_point: np.ndarray
    rows: np.ndarray
    row_sums: np.ndarray
    share_sums: np.ndarray
    production_counts: np.ndarray
    mean_matrix: np.ndarray
    spectral_radius: float
    accumulated: np.ndarray | None
    residual: float

    @property
    def subcritical(self) -> bool:
        """`ρ(M) < 1` (a float reading)."""
        return self.spectral_radius < 1.0

    @property
    def normalised(self) -> bool:
        """`Σ_{p∈R} m_p = n_R` at every rule (to rounding): the shares form a share vector."""
        return bool(np.allclose(self.share_sums, self.production_counts, rtol=1e-12, atol=0.0))


def output_at(sys: System, x: np.ndarray | None = None) -> OutputReading:
    """The pricing output of a hand-built system at its fixed point, at shares that need not sum to `n_R`
    (I.12(a), (b)).

    Unnormalised shares `m > 0` are no share vector, so no grammar is priced at them: they reach only a
    `System` built by hand (`System(...)`, `global_system`). This reads, at the fixed point `x` (solved by
    `solve_system` when omitted; a given `x` is read as it is), the rows `P(p|R) = m_p x(R)/(n_R γ_x(p))`,
    the mean matrix `M`, its radius, and the expected charge `(I − M)^{-1} d` of those rows.
    I.12(b): when `Σ_{p∈R} m_p ≤ n_R` at every rule the rows are subcritical, the accumulated charge is
    at most `x`, with equality at every rule iff the shares sum to `n_R` everywhere. I.12(c): above `n_R` the
    rows can be supercritical (`ρ(M) > 1`; `accumulated` is then None).
    The expected charge is solved only where `ρ(M) < 1` is certified under outward rounding (`certify_radius`);
    where the floats read `ρ(M) < 1` but no certificate confirms it (the output within rounding of critical, as at
    the pricing output of a critical law's shares at a share scale above one), `Undecided` is raised, never a
    number from a near-singular solve. A float reading `ρ(M) ≥ 1` gives None.
    A reading: nothing is installed and no row enters a grammar.
    """
    if x is None:
        from .solve import solve_system  # the solve sits above this module (it re-exports this one)

        x, _, _ = solve_system(sys)
    x = np.array(x, dtype=float)
    if x.shape != (sys.size,) or not (np.all(np.isfinite(x)) and np.all(x >= 0)):
        raise InvalidArgument(f"output_at reads a finite nonnegative state, one value per rule ({sys.size})")
    r = sys.rule_of
    gx = through(sys, x)
    if np.any(gx <= 0):
        raise InvalidArgument("output_at: a production charge at this state is not positive")
    P = sys.m * x[r] / (sys.n[r] * gx)
    C = sys.C.toarray() if hasattr(sys.C, "toarray") else np.asarray(sys.C, dtype=float)
    M = np.zeros((sys.size, sys.size))
    np.add.at(M, r, P[:, None] * C)
    rho = float(np.max(np.abs(np.linalg.eigvals(M)))) if sys.size else 0.0
    accumulated = None
    if rho < 1.0:  # a number is returned only on a certified `ρ(M) < 1`
        verdict = certify_radius(M)
        if not verdict.finite:
            raise Undecided(
                f"output_at: the output's mean matrix reads rho = {rho:.17g} < 1 in floats, but no certificate "
                f"under outward rounding confirms it ({verdict.describe()}): the output is within rounding of "
                "critical, where its expected charge is finite or infinite and the floats cannot tell which",
                certificate=verdict, spectral_radius=rho)
        d = np.bincount(r, P * sys.gamma, minlength=sys.size)
        accumulated = np.linalg.solve(np.eye(sys.size) - M, d)
    return OutputReading(
        fixed_point=x,
        rows=P,
        row_sums=np.bincount(r, P, minlength=sys.size),
        share_sums=np.bincount(r, sys.m, minlength=sys.size),
        production_counts=np.array(sys.n, dtype=float),
        mean_matrix=M,
        spectral_radius=rho,
        accumulated=accumulated,
        residual=residual(sys, x),
    )


__all__ = ["OutputReading", "ShareStep", "output_at", "rate_constant", "sensitivity", "share_step", "tangent_margin"]
