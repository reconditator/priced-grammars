"""The log-likelihood in share logits, and the Jacobian determinants of the three maps (G47).

**The log-likelihood gradient (VI.42).** For a count vector `cnt` on the productions (any real numbers: a
corpus's counts, the expected counts of an E-step; flow conservation is not assumed) the count
log-likelihood of a pricing at the share logits `η` (shares `σ(η)`, VI.D8) is

    LL_cnt(η) = Σ_R Σ_{p∈R} cnt(p) ln P_{γ,σ(η)}(p|R).

Since `ln P(p|R) = ln σ(η)_p − ln n_R + ln Γ̄(R) − ln Γ̄(p)`, its gradient is the observed count less the
share-predicted count, plus ONE adjoint solve (VI.42(a)):

    ∂LL_cnt/∂η_q = [cnt(q) − cnt(R)·σ(η)_q/n_R] + P(q|R)(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹ ld)(R),   q ∈ out(R),
    ld(S) = cnt(S)/Γ̄(S) − Σ_p cnt(p) c_p(S)/Γ̄(p),

with `cnt(R) = Σ_{p∈R} cnt(p)` and `J` the solver Jacobian (I.D7); the sum over each rule is zero (the
gauge). The adjoint part is `moves.gradient.charge_gradient` at the coefficients `ld`. At the expected
counts of an E-step given observation data it is the gradient of the fit `ln L` (Fisher's identity in
shares, VI.42(b)): `fit_gradient` takes the count function `em` takes. Every logit vector is a share vector
whose law is safe (VI.42(c), VI.18), so every step rule in `η` lands on a safe pricing; a short enough
gradient step raises the fit where the gradient is not zero, but no step length fixed in advance is given and
convergence is not claimed. For a model `ι ↦ η(ι)` the parameter gradient is the model's
Jacobian, transposed, applied to the logit gradient (VI.42(d)), and the rows move by `rows_jacobian`
composed with the model's Jacobian.

**The Jacobian determinants (VI.44).** In witness-pivot coordinates (VI.D19: at every rule the pivot is a
witness production, every reference of which has smaller productive depth; a share vector is written by
its ratios `m_p/n_R`, rows by their entries, expected uses by their values, at the other productions),
with `M` the mean matrix, `J` the solver Jacobian and `v_s` the visitation of the pricing:

    |det Dχ_γ|      = Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · det(I − M)/det(I − J),
    |det Dt|        = Π_R v_s(R)^{n_R − 1} / det(I − M)          (the expected uses, at Q = P),
    |det D(t∘χ_γ)|  = Π_R Π_{p∈out(R)} (Γ̄(R)/Γ̄(p)) · Π_R v_s(R)^{n_R − 1} / det(I − J),

every factor positive, `Γ̄(R)/Γ̄(p) = n_R P(p|R)/m_p`; the chart's determinant is the same at every choice of
pivots. `jacobian_determinants` returns the three, in logs and as numbers, with their factors: the
density factor a caller reads when carrying a density on shares to rows or to expected uses (the chart's
change of variables).

| function | computes | clause |
|---|---|---|
| `count_log_likelihood` | `LL_cnt` at the pricing given | VI.42 |
| `loglik_gradient` | `∂LL_cnt/∂η` by one adjoint solve | VI.42(a) |
| `fit_gradient` | the same at the E-step counts of a count function | VI.42(b) |
| `rows_jacobian` | `∂P(q|R)/∂η_p`, the derivative of the rows in the logits | VI.42(d) |
| `model_gradient` | `Dη(ι)ᵀ ∂LL_cnt/∂η` for a model's Jacobian `Dη(ι)` | VI.42(d) |
| `witness_pivots` | the pivot production of every rule (VI.D19) | VI.D19 |
| `jacobian_determinants` | the three Jacobian determinants and their factors | VI.44(a)–(d) |

## Implements
G47: VI.42(a), (b), (d) (the gradients; (c) is VI.18's
softmax, `moves.softmax`), VI.D19's witness pivots and VI.44(a)–(d)'s closed forms.

## Scope
Every quantity is read at the pricing given, in floats (the charge, shares, rows and solved charges must
be positive and finite doubles); nothing is installed, and no probability row is edited: a caller who
steps in the logits prices the new shares with `moves.from_logits`. At a cut pricing (a
component-supplied charge, II.D13) the log-likelihood and its gradients are read on the cut skeleton at
the frozen charge, with the drawn rows, as the setting of Chapter 10 reads them; the Jacobian determinants
are stated for the chart of the full grammar (VI.44) and are refused at a cut pricing (price at the
frozen charge as a fixed charge to read them). The counts carry no sign condition (the gradient is linear
in them). A count function's counts must be over the productions of the pricing it is handed. The
determinants are dense (`det(I − M)`, `det(I − J)` by `slogdet`): objects for grammars of moderate size.
Only the chart's determinant is pivot-free; the expected-uses and composite determinants are those of
the witness pivots. Smoothness of every order (VI.42(d)'s first sentence) is a property of the maps, not a
number, and is not computed.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import Any

import numpy as np

from .. import chart, graph, solve
from ..errors import InvalidArgument, WrongType
from ..grammar import Grammar, ProductionMap
from ..measure.common import start_index
from ..priced import PricedGrammar
from ..systems import mean_matrix, visitation
from .frame import read_pricing
from .gradient import charge_gradient, charge_jacobian
from .inputs import kind_of, number_array, read_grammar

# -- VI.42: the log-likelihood in share logits ----------------------------------------------------------------


def count_log_likelihood(priced: PricedGrammar, counts: Any) -> float:
    """`LL_cnt = Σ_R Σ_{p∈R} cnt(p) ln P(p|R)` at the pricing given (VI.42).

    `counts` is an array over productions, `{rule: [c…]}` or `{(rule, i): c}` (every production given); any
    finite reals. At a cut pricing `P` is its drawn rows.
    """
    priced = read_pricing(priced)
    cnt = _counts(priced.grammar, counts)
    return float(cnt @ np.asarray(priced.probabilities.log, dtype=float))


def loglik_gradient(priced: PricedGrammar, counts: Any) -> ProductionMap:
    """`∂LL_cnt/∂η_q` at the pricing's share logits, by ONE adjoint solve (VI.42(a)).

    `[cnt(q) − cnt(R)·m_q/n_R] + P(q|R)(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹ ld)(R)` with
    `ld(S) = cnt(S)/Γ̄(S) − Σ_p cnt(p) c_p(S)/Γ̄(p)`; the components of each rule sum to zero (the gauge).
    Lean: `PricedGrammars.Book.ChapterVI.cutIf_countLogLik_logitGradient`.
    """
    priced = read_pricing(priced)
    g = priced.grammar
    cnt = _counts(g, counts)
    _require_positive(priced)
    r = g.prod_rule
    rule_mass = np.bincount(r, cnt, minlength=len(g.rules))
    observed = cnt - rule_mass[r] * priced.shares.array / g.n[r]
    ld = _adjoint_source(priced, cnt, rule_mass)
    adjoint = charge_gradient(priced, ld, wrt="logits").array
    return g.production_map(observed + adjoint)


def fit_gradient(priced: PricedGrammar, expected_counts: Callable[[PricedGrammar], Any]) -> ProductionMap:
    """The gradient of the fit `ln L` in the share logits: (a) at the E-step counts `N = expected_counts(priced)`
    (Fisher's identity in shares, VI.42(b)).

    `expected_counts` is a count function as `estimation.em` takes it (`parse_by_theorem.sentence_counts`,
    `parse_by_theorem.AutomatonCounts`, or the caller's): the expected production counts given the observations,
    under the pricing it is handed, over that pricing's productions.
    Lean: `PricedGrammars.Book.ChapterVI.hasDerivAt_log_emLikelihoodAt_logitGradient`.
    """
    priced = read_pricing(priced)
    if not callable(expected_counts):
        raise WrongType("expected_counts is a count function f(priced) -> counts over the productions, got "
                        + kind_of(expected_counts))
    return loglik_gradient(priced, expected_counts(priced))


def rows_jacobian(priced: PricedGrammar) -> np.ndarray:
    """`∂P(q|R)/∂η_p` as an array `[q, p]` over productions (the derivative of the rows in the share logits).

    Through `ln P(q|R) = ln m_q − ln n_R + ln Γ̄(R) − ln Γ̄(q)`: the softmax part `[R_q = R_p](δ_qp − m_p/n_R)`
    plus the solved charges' columns (VI.19(a), one solve per production). Composed with a model's Jacobian
    `Dη(ι)` it is the derivative of `ι ↦ P_{γ,σ(η(ι))}` (VI.42(d)).
    Lean: `PricedGrammars.Book.ChapterVI.contDiff_drawnChart_softmaxShare_comp`.
    """
    priced = read_pricing(priced)
    _require_positive(priced)
    g = priced.grammar
    r = g.prod_rule
    dG = charge_jacobian(priced, "logits")  # [rule, production]
    w = priced.shares.array / g.n[r]
    own = (r[:, None] == r[None, :]) * (np.eye(len(r)) - w[None, :])
    through = g.references(priced.cut).astype(float) @ dG
    dlog = own + dG[r] / priced.solved_charge.array[r, None] - through / priced.solved_charge_through.array[:, None]
    return priced.probabilities.array[:, None] * dlog


def model_gradient(priced: PricedGrammar, counts: Any, model_jacobian: Any) -> np.ndarray:
    """The parameter gradient of `ι ↦ LL_cnt(η(ι))`: `Dη(ι)ᵀ ∂LL_cnt/∂η` (VI.42(d)).

    `priced` is the pricing at `σ(η(ι))`; `model_jacobian` is the model's Jacobian at `ι`, an array
    `[production, parameter]` with entry `∂η_q/∂ι_j`. Returns one value per parameter.
    Lean: `PricedGrammars.Book.ChapterVI.fderiv_sum_mul_log_drawnChart_comp`.
    """
    priced = read_pricing(priced)
    D = number_array(model_jacobian, "model_jacobian")
    nP = len(priced.grammar.productions)
    if D.ndim == 1:
        D = D[:, None]
    if D.ndim != 2 or D.shape[0] != nP:
        raise InvalidArgument(f"model_jacobian: expected an array [production, parameter] with {nP} rows")
    if not np.all(np.isfinite(D)):
        raise InvalidArgument("model_jacobian: every entry must be finite")
    return D.T @ loglik_gradient(priced, counts).array


# -- VI.D19, VI.44: witness pivots and the Jacobian determinants ---------------------------------------------


def witness_pivots(grammar: Grammar) -> tuple[tuple[str, int], ...]:
    """The pivot of every rule (VI.D19): a witness production, every reference of which has a smaller
    productive depth than its rule (the gate's witness, `graph.productivity`). In the grammar's rule order."""
    grammar = read_grammar(grammar)
    _, witness = graph.productivity(grammar.C_sparse, grammar.prod_rule, len(grammar.rules))
    return tuple(grammar.productions[int(p)].key for p in witness)


@dataclass(frozen=True)
class JacobianDeterminants:
    """The Jacobian determinants of the three maps in witness-pivot coordinates (VI.44), with their factors.

    `log_chart`, `log_uses`, `log_composite` are `ln|det Dχ_γ|`, `ln|det Dt|` (at `Q = P`) and `ln|det D(t∘χ_γ)|`;
    `log_ratio_product = Σ_R Σ_{p∈out(R)} ln(Γ̄(R)/Γ̄(p))`, `log_visitation_product = Σ_R (n_R − 1) ln v_s(R)`,
    `det_mean = det(I − M)`, `det_solver = det(I − J)` (both positive, VI.44(d)); `pivots` the witness pivots;
    `dimension = Σ_R (n_R − 1)`, the number of coordinates. The properties give the determinants as numbers
    (`inf` or `0.0` past the doubles).
    """

    log_chart: float
    log_uses: float
    log_composite: float
    log_ratio_product: float
    log_visitation_product: float
    det_mean: float
    det_solver: float
    pivots: tuple[tuple[str, int], ...]
    dimension: int
    start: str

    @property
    def chart(self) -> float:
        """`|det Dχ_γ|`."""
        return float(np.exp(self.log_chart))

    @property
    def uses(self) -> float:
        """`|det Dt|` at `Q = P`."""
        return float(np.exp(self.log_uses))

    @property
    def composite(self) -> float:
        """`|det D(t∘χ_γ)|`."""
        return float(np.exp(self.log_composite))


def jacobian_determinants(priced: PricedGrammar, start: str | None = None) -> JacobianDeterminants:
    """`|det Dχ_γ|`, `|det Dt|` and `|det D(t∘χ_γ)|` at the pricing given, in witness-pivot coordinates, by the
    closed forms of VI.44(a)–(c); the expected uses from `start` (the grammar's start by default).

    Refused (`InvalidArgument`) at a cut pricing: VI.44 states the chart of the full grammar.
    Lean: `PricedGrammars.Book.ChapterVI.abs_witnessChartJacDet_eq_prod_div_det`,
    `PricedGrammars.Book.ChapterVI.abs_witnessUsesJacDet`, `PricedGrammars.Book.ChapterVI.abs_witnessSharesUsesJacDet`,
    `PricedGrammars.Book.ChapterVI.chargedLfp_div_prodChargeFun_pos_and_det_pos`.
    """
    priced = read_pricing(priced)
    if priced.cut:
        raise InvalidArgument("the Jacobian determinants (VI.44) are stated for the chart of the full grammar; this is "
                              "a cut pricing: price at its frozen charge as a fixed charge to read them")
    _require_positive(priced)
    g = priced.grammar
    s = start_index(g, start)
    r = g.prod_rule
    P = priced.probabilities.array
    nR = len(g.rules)
    log_ratio = float(np.sum(np.log(priced.solved_charge.array[r]) - np.log(priced.solved_charge_through.array)))
    sign_m, logdet_m = np.linalg.slogdet(np.eye(nR) - mean_matrix(g, P))
    system = solve.global_system(g, priced.charge.array, priced.shares.array)
    J = solve.tangent(system, priced.solved_charge.array)[0]
    sign_j, logdet_j = np.linalg.slogdet(np.eye(nR) - (J.toarray() if hasattr(J, "toarray") else np.asarray(J)))
    v = visitation(g, P, s)
    exponent = (g.n - 1).astype(float)
    with np.errstate(divide="ignore"):
        log_v = np.where(exponent > 0, np.log(v), 0.0)
    log_vis = float(np.sum(exponent * log_v))
    return JacobianDeterminants(
        log_chart=log_ratio + float(logdet_m) - float(logdet_j),
        log_uses=log_vis - float(logdet_m),
        log_composite=log_ratio + log_vis - float(logdet_j),
        log_ratio_product=log_ratio,
        log_visitation_product=log_vis,
        det_mean=float(sign_m * np.exp(logdet_m)),
        det_solver=float(sign_j * np.exp(logdet_j)),
        pivots=witness_pivots(g),
        dimension=int(np.sum(g.n - 1)),
        start=g.rules[s],
    )


# -- helpers --------------------------------------------------------------------------------------------------


def _counts(g: Grammar, counts: Any) -> np.ndarray:
    cnt = chart.per_production(g, counts, "counts")
    bad = np.flatnonzero(~np.isfinite(cnt))
    if bad.size:
        raise InvalidArgument(f"counts: give a finite value for every production; that of "
                              f"{g.productions[int(bad[0])].key} is {cnt[bad[0]]}")
    return cnt


def _adjoint_source(priced: PricedGrammar, cnt: np.ndarray, rule_mass: np.ndarray) -> np.ndarray:
    """`ld(S) = cnt(S)/Γ̄(S) − Σ_p cnt(p) c_p(S)/Γ̄(p)` on the priced skeleton (the cut skeleton at a cut pricing)."""
    g = priced.grammar
    C = g.references(priced.cut).astype(float)
    return rule_mass / priced.solved_charge.array - C.T @ (cnt / priced.solved_charge_through.array)


def _require_positive(priced: PricedGrammar) -> None:
    values = (priced.charge.array, priced.shares.array, priced.probabilities.array,
              priced.solved_charge.array, priced.solved_charge_through.array)
    if not all(np.all(np.isfinite(x)) and np.all(x > 0) for x in values):
        raise InvalidArgument("the likelihood derivatives read positive finite doubles: the charge, the shares, the "
                              "rows and the solved charges of this pricing must all be representable")
