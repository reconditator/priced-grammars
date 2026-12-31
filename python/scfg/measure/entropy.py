"""Entropy, diversity and the Rényi entropies of a row, in pricing form.

The Shannon entropy of the pricing row of `R`, written through its inputs (II.D6, II.9(a)):

    H_R = ln(n_R / Γ̄(R)) + Σ_p P(p|R) ln Γ̄(p) − Σ_p P(p|R) ln m_p,

computed as `−Σ_p P(p|R) ln P(p|R)` with `ln P` from the pricing form (`common.log_output`): the
two forms are equal, and the second does not cancel at large solved charges.

The entropy of the derivation law from `s` is the visit-weighted sum `H(s) = Σ_R v_s(R) H_R`, the
start entry of the ledger `H(·) = Σ_k M^k H` (II.9(b), (c)); the diversity is `eff(s) = exp H(s)`.

The Rényi entropies of a row are power means of the solved charges through its productions
(II.D16, II.29(a)): with `pm^m_{−α}(R) = (n_R^{-1} Σ_p m_p^α Γ̄(p)^{−α})^{−1/α}` and
`pm^m_{−1}(R) = Γ̄(R)` (the fixed-point equation),

    H_α(R) = ln n_R + (α/(1−α)) ln(pm^m_{−1}(R) / pm^m_{−α}(R))      (α > 0, α ≠ 1),

`H_0 = ln n_R`, `H_1 = H_R`, `H_∞ = ln n_R − ln(Γ̄(R) / min_p (Γ̄(p)/m_p))`.

The surprisal (code length) of a derivation is `s_P(τ) = Σ_{u∈τ} ln(n_R Γ̄(p_u)/(m_{p_u} Γ̄(R_u)))`
(II.D14), and its variance (the varentropy, II.12(b)) is one linear solve of II.5 at that statistic.

`entropy_bracket` encloses `H(s)` of the EXACT pricing output from the solve's checked bracket (II.44(e)):
per production `−t ln t` between its smaller end value on `[P_lo, P_hi]` and its value at the point of
that interval nearest `1/e` (no positive lower row bound needed), weighted by the visitation enclosure
with clause (b)'s ends.

The ROW FAMILY of the solved charges (II.14; `row_family`): the members
`ρ_ξ(p|R) = m_p Γ̄(p)^ξ / Σ_q m_q Γ̄(q)^ξ`, an exponential family in `ln Γ̄(·)` whose log-normaliser is the
row generating function `ψ^m_R(ξ) = ln mom^m_ξ(R)` (plus `ln n_R`). The pricing row is the member at
`ξ = −1`, the share row `m/n_R` the member at `0`; the two divergences between them are the tangent gaps of
`ψ^m_R` at the ends of `[−1, 0]` (`row_share_divergences`), the divergence between any two members a Bregman
gap (`row_member_divergence`), the Rényi divergence of the pricing row from the share row a chord of `ψ^m_R`
(`row_share_renyi`), and the power sums of the row `ψ^m_R` at `−k` (`row_power_sum`).

## Implements
II.D6 (entropy, diversity); II.14(a)–(e) (the row family), II.9 (the ledger in pricing form), II.29(a) (the Rényi
ladder of a row as power means), II.12(b) (the varentropy); II.D14 (surprisal); II.44(e), (f) (the
entropy under a bracket; Lean `derivationEntropy_bracket_rows_total` and its cut form). The visit-weighted
form of II.9(b) is Lean `PricedGrammars.LawVisitation.statMean_eq_sum_visits` with its entropy instance
`PricedGrammars.LawVisitation.tsum_negMulLog_prob_eq_sum_visits`.

## Scope
The Rényi diversities of the whole law, `eff_k = Y_k^{1/(1−k)}`, read the powered system and live in
`powered.py`. The compounding of the ladder over a derivation holds at the Shannon order (II.9(c),
II.10(a)); at every other order it fails on W-II.10's grammar (II.10(a)), and nothing here compounds
another order. At a cut pricing (II.D13) every reading here is a
row identity and holds verbatim at the cut law (II.D13(i)).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import numpy as np

from .. import bracket, systems
from ..errors import InvalidArgument
from ..grammar import NamedArray
from . import common
from .moments import statistic_variance


def row_entropy(priced: Any) -> NamedArray:
    """`H_R = ln(n_R/Γ̄(R)) + Σ_p P(p|R) ln Γ̄(p) − Σ_p P(p|R) ln m_p` (II.D6).

    The Shannon entropy of the rule's pricing row, read from the shares and solved charges.
    """
    g = priced.grammar
    rows = -common.row_average(g, common.output(priced), common.log_output(priced))
    return g.rule_map(np.maximum(rows, 0.0) + 0.0)  # `+ 0.0`: a rule of one production has entropy zero, not minus zero


def entropy_ledger(priced: Any) -> NamedArray:
    """`H(·) = Σ_k M^k H`, the solution of `H(·) = H + Mℓ` (II.9(c)): `ℓ(R)` is the entropy from `R`.

    Each node adds the entropy of its row, and its children add theirs.
    """
    g = priced.grammar
    return g.rule_map(systems.neumann(g, common.output(priced), row_entropy(priced).array))


def entropy(priced: Any, start: str | None = None) -> float:
    """`H(s) = Σ_R v_s(R) H_R` (II.9(b)), in nats: the Shannon entropy of the law from `start`.

    The row entropies weighted by how often a derivation visits each rule. Lean: the general additive reading
    `PricedGrammars.LawVisitation.statMean_eq_sum_visits` at the code-length statistic, whose row
    expectation is the row entropy (`PricedGrammars.LawVisitation.pricedAvg_codeStat`); the entropy
    instance is `PricedGrammars.LawVisitation.tsum_negMulLog_prob_eq_sum_visits` (the derivation
    entropy as the visit-weighted row entropies).
    """
    g = priced.grammar
    v = systems.visitation(g, common.output(priced), common.start_index(g, start))
    return float(v @ row_entropy(priced).array)


def entropy_bracket(priced: Any, start: str | None = None) -> tuple[float, float]:
    """`(lower, upper)` around `H(s)` for the exact pricing output (II.9(b), II.44(e)), in nats.

    Each row's entropy between `Σ_p negMulLogLo(P_lo, P_hi)` and `Σ_p negMulLogHi(P_lo, P_hi)`, weighted
    by the visitation enclosure. Raises `Undecided` when a check fails.
    """
    g = priced.grammar
    return bracket.visit_weighted(priced, bracket.RowEntropy(), common.start_index(g, start))


def diversity(priced: Any, start: str | None = None) -> float:
    """`eff(s) = exp H(s)` (II.D6): the number of equally likely derivations with the same entropy.

    Refused (`Unrepresentable`) past the largest double, where `entropy` still reads its logarithm."""
    return common.exponential(entropy(priced, start), "the diversity", "entropy(priced, start)")


def surprisal(priced: Any, derivation: Any) -> float:
    """`s_P(τ) = −ln P(τ) = Σ_{u∈τ} ln(n_R Γ̄(p_u) / (m_{p_u} Γ̄(R_u)))` (II.D14), in nats.

    The code length of one derivation: the sum over its nodes of minus the log pricing output.
    """
    return max(0.0 - math.fsum(common.log_output_at(priced, derivation)), 0.0)


def derivation_probability(priced: Any, derivation: Any) -> float:
    """`P(τ) = Π_{u∈τ} m_{p_u} Γ̄(R_u) / (n_R Γ̄(p_u))` (II.D2): the mass of one derivation."""
    return math.exp(-surprisal(priced, derivation))


def varentropy(priced: Any) -> NamedArray:
    """`varent(R) = Var(−ln P(τ_R))` (II.12(b)): II.5 at the statistic `cl_p = −ln P(p|R)`.

    How much the code length of a derivation from `R` spreads around the entropy.
    """
    return statistic_variance(priced, -common.log_output(priced))


def power_mean(priced: Any, alpha: float) -> NamedArray:
    """`pm^m_{−α}(R) = (n_R^{-1} Σ_p m_p^α Γ̄(p)^{−α})^{−1/α}` for `α ≠ 0` (II.D16).

    At equal shares, the power mean of order `−α` of the solved charges through the productions;
    at `α = 1` it is `Γ̄(R)`, the fixed-point equation. At a cut pricing (II.D13) it reads the cut's own
    solved charges, those of the piece in the root's component.
    """
    alpha = common.real(alpha, "alpha")
    if alpha == 0:
        raise InvalidArgument("the power mean is read at a finite alpha != 0, got 0")
    g = priced.grammar
    log_ratio = common.logs(priced.shares) - common.logs(priced.solved_charge_through)  # ln(m_p / Γ̄(p))
    log_mean = common.log_mean_exp(g, -np.log(g.n[g.prod_rule].astype(float)), alpha * log_ratio)
    return g.rule_map(np.exp(-log_mean / alpha))


def renyi_row_entropy(priced: Any, alpha: float) -> NamedArray:
    """`H_α(R)` of the pricing row, as power means (II.D16, II.29(a)).

    `H_α(R) = ln n_R + (α/(1−α)) ln(Γ̄(R)/pm^m_{−α}(R))` for `α > 0, α ≠ 1`; `H_0 = ln n_R`,
    `H_1 = H_R` and `H_∞ = ln n_R − ln(Γ̄(R)/min_p(Γ̄(p)/m_p))`. Nonincreasing in `α`; every rung is at
    most `ln n_R`, with equality exactly when `Γ̄(p)/m_p` is constant on the rule. Computed as
    `ln(Σ_p P(p|R) P(p|R)^{α−1})/(1−α)`, the same number, in the form that keeps its digits as `α → 1`
    (`common.log_mean_exp`).
    """
    alpha = common.number(alpha, "alpha")
    if not alpha >= 0:
        raise InvalidArgument(f"Renyi entropies are read at alpha >= 0, got {alpha!r}")
    g = priced.grammar
    if alpha == 0:
        return g.rule_map(np.log(g.n.astype(float)))
    if alpha == 1:
        return row_entropy(priced)
    log_P = common.log_output(priced)
    if math.isinf(alpha):
        largest = np.full(len(g.rules), -np.inf)
        np.maximum.at(largest, g.prod_rule, log_P)
        return g.rule_map(0.0 - largest)
    return g.rule_map(common.log_mean_exp(g, log_P, (alpha - 1) * log_P) / (1 - alpha) + 0.0)  # no minus zero


# -- the row family of the solved charges (II.14) -----------------------------------------------------


@dataclass(frozen=True, eq=False)
class RowFamily:
    """The member `ξ` of the row family at every rule (II.14): `xi`; `psi`, the row generating function
    `ψ^m_R(ξ) = ln mom^m_ξ(R)`, `mom^m_ξ(R) = n_R^{-1} Σ_p m_p Γ̄(p)^ξ`; `slope`, its derivative
    `ψ^m_R′(ξ)`, the member's mean of `ln Γ̄(·)`; `lehmer`, the share Lehmer mean
    `L^m_ξ(R) = mom^m_ξ(R)/mom^m_{ξ−1}(R)`; `log_member`, the member's row
    `ln(m_p Γ̄(p)^ξ / Σ_q m_q Γ̄(q)^ξ)` at every production (at `ξ = −1` the pricing row)."""

    xi: float
    psi: NamedArray
    slope: NamedArray
    lehmer: NamedArray
    log_member: np.ndarray


@dataclass(frozen=True, eq=False)
class RowShareDivergences:
    """The two divergences of the pricing row from the share row `m/n_R` (II.14(c)): `forward`,
    `KL(P(·|R) ‖ m/n_R) = ln Γ̄(R) − ⟨ln Γ̄(·)⟩_R`; `reverse`, `KL(m/n_R ‖ P(·|R)) = ū^m_R(ln Γ̄(·)) − ln Γ̄(R)`.
    The tangent gaps of `ψ^m_R` at the ends of `[−1, 0]`; both zero exactly at the rules whose solved
    charges through the productions are equal."""

    forward: NamedArray
    reverse: NamedArray


def row_family(priced: Any, xi: float) -> RowFamily:
    """The member `ξ` of the exponential family `m_p Γ̄(p)^ξ / Σ_q m_q Γ̄(q)^ξ` at every rule (II.14(a), (b)).

    Its log-normaliser is `ψ^m_R(ξ) + ln n_R`; `ψ^m_R(0) = 0`, `ψ^m_R(−1) = −ln Γ̄(R)` (the fixed-point
    equation), and the member at `ξ = −1` is the pricing row. `ψ^m_R` is convex with slope the member's
    mean of `ln Γ̄(·)`, and the Lehmer mean `L^m_ξ` is nondecreasing in `ξ`. Read from the shares and the
    solved charges through the productions alone (at a cut pricing, II.D13, the cut's own: those of the
    piece in the root's component; the member at `ξ = −1` is the cut law's row).
    """
    xi = common.real(xi, "xi")
    g = priced.grammar
    log_m, log_through = common.logs(priced.shares), common.logs(priced.solved_charge_through)
    log_member, log_norm = _member(g, log_m, log_through, xi)
    _, log_norm_below = _member(g, log_m, log_through, xi - 1.0)
    log_n = np.log(g.n.astype(float))
    slope = common.row_sum(g, np.exp(log_member) * log_through)
    return RowFamily(xi, g.rule_map(log_norm - log_n), g.rule_map(slope),
                     g.rule_map(np.exp(log_norm - log_norm_below)), log_member)


def row_share_divergences(priced: Any) -> RowShareDivergences:
    """Both divergences between the pricing row and the share row `m/n_R` (II.14(c)).

    `KL(P ‖ m/n_R) = ln Γ̄(R) − ⟨ln Γ̄(·)⟩_R` and `KL(m/n_R ‖ P) = ū^m_R(ln Γ̄(·)) − ln Γ̄(R)`: how far the
    harmonic weighting of the solved charges sits from the share weighting, in each direction. Both are
    nonnegative (Jensen), and read as sums of nonnegative terms.
    """
    g = priced.grammar
    log_P, log_share = common.log_output(priced), common.logs(priced.shares) - np.log(g.n[g.prod_rule].astype(float))
    return RowShareDivergences(g.rule_map(common.row_divergence(g, log_P, log_share)),
                               g.rule_map(common.row_divergence(g, log_share, log_P)))


def row_member_divergence(priced: Any, xi: float, xi_prime: float) -> NamedArray:
    """`KL(ρ_ξ ‖ ρ_{ξ′}) = ψ^m_R(ξ′) − ψ^m_R(ξ) − (ξ′ − ξ) ψ^m_R′(ξ)` between two members (II.14(c)).

    The Bregman gap of the row generating function: at `(ξ, ξ′) = (−1, 0)` the forward divergence of
    `row_share_divergences`, at `(0, −1)` the reverse one.
    """
    xi, xi_prime = common.real(xi, "xi"), common.real(xi_prime, "xi_prime")
    g = priced.grammar
    here, there = row_family(priced, xi), row_family(priced, xi_prime)
    return g.rule_map(common.row_divergence(g, here.log_member, there.log_member))


def row_share_renyi(priced: Any, k: float) -> NamedArray:
    """The Rényi divergence of order `k ≠ 1` of the pricing row from the share row (II.14(d)):
    `ln Σ_p P(p|R)^k (m_p/n_R)^{1−k} / (k − 1) = [ψ^m_R(−k) − k ψ^m_R(−1)]/(k − 1)`.

    At `k = 1` the limit, `KL(P ‖ m/n_R)` (the forward divergence of `row_share_divergences`); near it the
    row sum is read as `Σ_p P(p|R) (n_R P(p|R)/m_p)^{k−1}`, which keeps its digits (`common.log_mean_exp`).
    """
    k = common.real(k, "k")
    if k == 1.0:
        return row_share_divergences(priced).forward
    g = priced.grammar
    log_P = common.log_output(priced)
    log_ratio = log_P - common.logs(priced.shares) + np.log(g.n[g.prod_rule].astype(float))
    forward = row_share_divergences(priced).forward.array
    value = common.log_mean_exp(g, log_P, (k - 1.0) * log_ratio, (k - 1.0) * forward) / (k - 1.0)
    return g.rule_map(np.maximum(value, 0.0) if k >= 0 else np.minimum(value, 0.0))  # its sign, past the rounding


def row_power_sum(priced: Any, k: float) -> NamedArray:
    """`Σ_p P(p|R)^k = (Γ̄(R)/n_R)^k Σ_p m_p^k Γ̄(p)^{−k}` at every rule (II.14(e)).

    At equal shares and `k = 2`, `n_R Σ_p P(p|R)² = L_0(R)/L_{−1}(R)`. The result keeps the logarithms (`.log`)
    of the sums a double cannot hold.
    """
    k = common.real(k, "k")
    g = priced.grammar
    log_terms = k * (common.logs(priced.shares) - common.logs(priced.solved_charge_through))
    log_sum = _log_row_sum(g, log_terms)
    return g.log_rule_map(k * (common.logs(priced.solved_charge) - np.log(g.n.astype(float))) + log_sum)


def _log_row_sum(g: Any, log_terms: np.ndarray) -> np.ndarray:
    """`ln Σ_{p∈R} e^{log_terms(p)}` at every rule, without overflow."""
    top = np.full(len(g.rules), -np.inf)
    np.maximum.at(top, g.prod_rule, log_terms)
    return top + np.log(common.row_sum(g, np.exp(log_terms - top[g.prod_rule])))


def _member(g: Any, log_m: np.ndarray, log_through: np.ndarray, xi: float) -> tuple[np.ndarray, np.ndarray]:
    """`(ln ρ_ξ(p), ln Σ_q m_q Γ̄(q)^ξ)`: the member's log row and its log normaliser per rule."""
    log_terms = log_m + xi * log_through
    log_norm = _log_row_sum(g, log_terms)
    return log_terms - log_norm[g.prod_rule], log_norm
