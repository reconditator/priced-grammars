"""Derivatives of the pricing in share and emphasis coordinates (G47).

At the fixed point `Γ̄` with solver Jacobian `J` (the tangent map at `Γ̄`, I.D7), differentiating
`Γ̄ = Φ(Γ̄; γ, m)` gives `dΓ̄ = (I − J)⁻¹ (∂_γΦ(Γ̄)·dγ + ∂_mΦ(Γ̄)·dm)` (III.20). The partials of the operator are

    ∂Φ(Γ̄)(R)/∂m_q = −(Γ̄(R)²/n_R) / Γ̄(q),        ∂Φ(Γ̄)(R)/∂γ_q = Γ̄(R) P(q|R)/Γ̄(q)        (q ∈ R),

and along share logits (`dm = Dσ(η) dη`) the share partial reduces to `P(q|R)(Γ̄(q) − Γ̄(R))` (VI.19(a));
along an emphasis (`dγ = γ̃·dh`, `γ̃ = γ e^h` the charge in force) the charge partial is
`Γ̄(R) P(q|R) γ̃(q)/Γ̄(q)` (III.23). For a weighted sum `g = Σ_R a(R) Γ̄(R)` ONE adjoint solve
`u = (I − Jᵀ)⁻¹ a` (the solver visitation `u_s` when `a = 𝟙_s`, VI.D9) gives every component of the
gradient. With `a = Γ̄ − Γ̄^tgt` this is `∇_η ½‖Γ̄(η) − Γ̄^tgt‖²` of VI.20(a).

| function | computes | clause |
|---|---|---|
| `charge_jacobian`, `charge_gradient` | `∂Γ̄/∂θ`, `θ` the logits, the shares or the emphasis | VI.19(a), III.23 |
| `statistic_jacobian`, `statistic_gradient` | `∂φ^f/∂η` of a signed statistic's mean (two linear solves) | VI.19(b) |
| `emphasis_gradient` | `∂φ^f(s)/∂h`, `∂H(s)/∂h`, `∂Γ̄(s)/∂h` | VI.27(a), (b); III.23 |
| `null_emphasis` | `γ^m_dir/γ̃`: an emphasis that leaves the law unmoved to first order | III.23, VI.27(c) |
| `fisher_metric` | `Dχᵀ F_out Dχ` in logits, local share coordinates or emphasis | VI.20(b), VI.27(c) |
| `moment_hessian`, `charge_hessian` | `Σ_R a(R) ∇²Γ̄(R)`; `∇²Obj = J_resᵀJ_res + Σ_R e(R)∇²Γ̄(R)` | VI.20(a) |
| `jacobian_conditioning` | rank, `cond(J_res)` on the gauge quotient, its factors and their bounds | VI.23, VI.23′, VI.23″ |

The second-order step that reads these objects is `moves.tune` (VI.21, VI.22, VI.28).

**Second derivatives.** Writing `w_p = m_p/n_R` and `1/Γ̄(R) = Σ_{p∈R} w_p/Γ̄(p)`, the second derivative
`X = ∂²Γ̄/∂η_a∂η_b` solves `(I − J) X = src` with

    src(R) = −Γ̄(R)² Σ_{p∈R} [∂²w_p/Γ̄(p) − (∂_a w_p ∂_bΓ̄(p) + ∂_b w_p ∂_aΓ̄(p))/Γ̄(p)² + 2 w_p ∂_aΓ̄(p)∂_bΓ̄(p)/Γ̄(p)³]
             + 2 ∂_aΓ̄(R) ∂_bΓ̄(R)/Γ̄(R),

so `Σ_R a(R) X(R) = λᵀ src` with the same adjoint `λ = (I − Jᵀ)⁻¹ a`: one more adjoint solve per
weighting, never a tensor.

**The Fisher metric.** In output coordinates the Fisher information of the derivation law from `s` is
`F_out = ⊕_R v_s(R)·diag(1/P(·|R))` (the mean visitation `v_s` of the rows on the grammar), block-diagonal
over rules; pulled back through the chart differential `Dχ` (the derivative of the rows in the chosen
coordinates) it is `Dχᵀ F_out Dχ`, which couples rules through `(I − J)⁻¹` (VI.20(b)). In emphasis
coordinates its kernel is `{γ^m_dir/γ̃ : dir ∈ ℝ^V}`, one dimension per rule reachable from the start
(VI.27(c), `PricedGrammars.Book.ChapterVI.emphasisFisher_eq_transpose_mul_and_rank`; the rank is `Σ (n_R − 1)` over the reachable rules), which
is every rule on a preconditioned grammar.

## Implements
G47: VI.19(a), (b), VI.20(a) with the full
Hessian, VI.20(b), VI.23, VI.23′, VI.23″, VI.27(a)–(c), III.23.

## Scope
Every derivative is read at the pricing given, in floats: the charge, the shares and the solved charges
must be positive and finite doubles. The share gradient treats the shares as free coordinates (the
row-sum constraint is not imposed); the logit gradient is the constrained one and sums to zero within
each rule (the gauge); the local share coordinates of the Fisher metric are the shares of every
production but the first of its rule (the pivot). The emphasis derivatives are taken at the charge in
force (`γ̃ = priced.charge`): an emphasis already applied by `recharge` is part of `γ̃`, and `dh` is a
further one. A cut pricing (a component-supplied charge, II.D13) is differentiated on its cut skeleton
at its frozen charge: every object (the solved charges, the rows, the statistic's mean and the mean
visitation of the statistic clauses) is read on the cut skeleton, as the setting of Chapter 10 reads them;
the Fisher metric's output weight `v_s` is the mean visitation of the drawn rows on the grammar
(VI.20(b)). The derivative of the family's re-basing is not taken. Matrices are dense: these are
objects for tuning grammars of moderate size, not for the real-grammar battery.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np

from .. import solve
from ..errors import InvalidArgument
from ..grammar import Grammar, NamedArray, ProductionMap
from ..measure.common import start_index
from ..measure.common import statistic as read_statistic
from ..priced import PricedGrammar, priced_of
from ..systems import blocks, mean_matrix, resolvent_solve, visitation
from .frame import read_pricing
from .inputs import number_array, real_number, require_finite, require_skeleton, rule_vector

COORDINATES = ("logits", "shares")
EMPHASIS = "emphasis"
METRIC_COORDINATES = ("logits", "shares", "emphasis")
RANK_TOLERANCE = 1e-9


# -- first order: the solved charges (VI.19(a), III.23) -------------------------------------------------


def charge_gradient(priced: PricedGrammar, coefficients: Any = None, wrt: str = "logits") -> ProductionMap:
    """The gradient of `Σ_R a(R) Γ̄(R)` with respect to the logits (default), the shares or the emphasis.

    `coefficients` is None (the start rule's `Γ̄`), a rule name, `{rule: a}` or an array over rules.
    In logits the component at `p ∈ R` is `u(R) P(p|R) (Γ̄(p) − Γ̄(R))` with `u = (I − Jᵀ)⁻¹ a`, the solver
    visitation at `a = 𝟙_s` (VI.19(a)); in emphasis coordinates (`wrt="emphasis"`, the
    charge becoming `γ̃·e^{dh}`) it is `u(R) Γ̄(R) P(p|R) γ̃(p)/Γ̄(p) ≥ 0` (III.23).
    """
    priced = read_pricing(priced)
    g = priced.grammar
    a = _rule_coefficients(g, coefficients)
    u = resolvent_solve(_solver_jacobian(priced), a, transpose=True, parts=blocks(g))
    return g.production_map(u[g.prod_rule] * _partial(priced, wrt))


def charge_jacobian(priced: PricedGrammar, wrt: str = "logits") -> np.ndarray:
    """`∂Γ̄(R)/∂θ_q` as an array `[rule, production]` (rules and productions in the grammar's order).

    `wrt` is "logits" (VI.19(a)'s `J_res`: column `(I − J)⁻¹ 𝟙_R · P(p|R)(Γ̄(p) − Γ̄(R))`),
    "shares" (the unnormalised shares, III.20) or "emphasis" (III.23: column
    `(I − J)⁻¹ 𝟙_R · Γ̄(R) P(p|R) γ̃(p)/Γ̄(p)`, every entry nonnegative).
    """
    priced = read_pricing(priced)
    g = priced.grammar
    inverse = _resolvent(priced)
    return inverse[:, g.prod_rule] * _partial(priced, wrt)[None, :]


# -- first order: a signed statistic's mean (VI.19(b), VI.27(a), (b)) --------------------------------------


def statistic_jacobian(priced: PricedGrammar, statistic: Any = None, wrt: str = "logits") -> np.ndarray:
    """`∂φ^f(R)/∂θ_p` at every rule, as an array `[rule, production]`: two linear solves (VI.19(b), VI.27(a)).

    `φ^f = (I − M)⁻¹⟨f⟩` is the mean of the statistic `f` (II.D3) and `y^f_p = f_p + Σ_S c_p(S) φ^f(S)` its
    conditional mean. Differentiating `φ^f = ⟨f⟩ + Mφ^f` through `P(p|R) = m_p Γ̄(R)/(n_R Γ̄(p))`:

        ∂φ^f = (I − M)⁻¹ (B_f + W ∂Γ̄),
        W(R, S) = φ^f(R)/Γ̄(R)·[R = S] − Σ_{q∈R} P(q|R) y^f_q c_q(S)/Γ̄(q),

    with the source `B_f(R, p) = P(p|R)(y^f_p − φ^f(R) Γ̄(p)/Γ̄(R))` in logits (VI.19(b)),
    `−P(p|R) y^f_p γ̃(p)/Γ̄(p)` in emphasis coordinates (VI.27(a)) and `P(p|R) y^f_p/m_p` in
    unnormalised shares, for `p ∈ R`. Row `s` of `v_sᵀ(B_f + W ∂Γ̄)` is the formula of VI.19(b) and VI.27(a), `g_s = Wᵀv_s`.

    `statistic` is None (the charge in force, held fixed: then in logits this is `charge_jacobian`, the
    reduction of VI.19(b) to (a)), "size", "entropy" (the surprisal `−ln P(p|R)` of the current rows,
    frozen: `φ^f` is then the entropy `H`, and since the rows sum to one the surprisal's own variation
    contributes nothing, so this is `∂H` — VI.27(b), in emphasis coordinates, and the same
    argument in logits), `{(rule, i): f}` or an array over productions. The statistic does not depend on
    `θ`. Linear in `f`.
    """
    priced = read_pricing(priced)
    if wrt not in COORDINATES + (EMPHASIS,):
        raise InvalidArgument(f"wrt must be one of {COORDINATES + (EMPHASIS,)}, got {wrt!r}")
    g = priced.grammar
    point = _point(priced)
    f = _statistic(priced, statistic)
    MH = mean_matrix(g, point.P, priced.cut, sparse=True)
    phi = resolvent_solve(MH, np.bincount(point.r, point.P * f, minlength=point.nR), parts=blocks(g))
    y = f + point.C @ phi
    r = point.r
    if wrt == "logits":
        source = point.P * (y - phi[r] * point.through / point.gbar[r])
    elif wrt == EMPHASIS:
        source = -point.P * y * point.gamma / point.through
    else:
        source = point.P * y / point.m
    B = np.zeros((point.nR, point.nP))
    B[r, np.arange(point.nP)] = source
    weight = (point.P * y / point.through)[:, None] * point.C_dense  # [q, S]
    W = np.diag(phi / point.gbar) - _by_rule_rows(r, point.nR, weight)
    dG = charge_jacobian(priced, wrt)
    return resolvent_solve(MH, B + W @ dG, parts=blocks(g))


def statistic_gradient(priced: PricedGrammar, statistic: Any = None, start: str | None = None) -> ProductionMap:
    """`∂φ^f(s)/∂η_p` per production, in share logits (VI.19(b)).

    `φ^f(s)` is the mean of the statistic over a derivation from `s` (default the grammar's start);
    `statistic` as in `statistic_jacobian` ("entropy" gives the gradient of the entropy `H(s)`). Per rule
    the components sum to zero (the gauge).
    """
    priced = read_pricing(priced)
    g = priced.grammar
    return g.production_map(statistic_jacobian(priced, statistic, "logits")[start_index(g, start)])


def emphasis_gradient(priced: PricedGrammar, statistic: Any = None, start: str | None = None) -> ProductionMap:
    """`∂/∂h_p` per production of a mean from `s`, the charge becoming `γ̃·e^{dh}` (VI.27(a), (b); III.23).

    `statistic` None: the solved charge itself, `∂Γ̄(s)/∂h_p` (III.23: the
    charge moves with `h`, so every component is nonnegative); "entropy": `∂H(s)/∂h_p` (VI.27(b)); any other statistic `f` that does not depend on `h` ("size", a mapping or an array):
    `∂φ^f(s)/∂h_p = −v_s(R)P(p|R)y^f_pγ̃(p)/Γ̄(p) + Σ_S g_s(S)∂Γ̄(S)/∂h_p` (VI.27(a)). An
    emphasis is a charge move (III.23, `PricedGrammar.recharge`), never a probability move.
    """
    priced = read_pricing(priced)
    g = priced.grammar
    s = start_index(g, start)
    if statistic is None:
        a = np.zeros(len(g.rules))
        a[s] = 1.0
        return charge_gradient(priced, a, EMPHASIS)
    return g.production_map(statistic_jacobian(priced, statistic, EMPHASIS)[s])


def null_emphasis(priced: PricedGrammar, direction: Any) -> ProductionMap:
    """`γ^m_dir/γ̃`: the emphasis along which the law does not move to first order (III.23, VI.27(c)).

    `γ^m_dir(p) = m_p dir(R)/(n_R P(p|R)) − Σ_S c_p(S) dir(S) = Γ̄(p) dir(R)/Γ̄(R) − Σ_S c_p(S) dir(S)` is
    the tangent at `γ̃` of the cone of charges pricing the same law at the shares `m`; divided by the
    charge it is read in emphasis coordinates. `direction` is `{rule: dir}` (every rule) or an array over
    rules; `dir = Γ̄` gives `h = 𝟙`, the rescale. These directions are exactly the kernel of the
    emphasis Fisher metric (`fisher_metric(priced, "emphasis")`, VI.27(c); III.23).
    """
    priced = read_pricing(priced)
    g = priced.grammar
    d = rule_vector(g, direction, "direction")
    point = _point(priced)
    cone = point.through * d[point.r] / point.gbar[point.r] - point.C @ d
    return g.production_map(cone / point.gamma)


# -- the Fisher metric (VI.20(b), VI.27(c)) -----------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class FisherMetric:
    """The Fisher information of the derivation law from `start`, pulled back to `coordinates` (VI.20(b)).

    `matrix = chart_jacobianᵀ · diag(output) · chart_jacobian`, indexed by `index`: production keys for
    "logits" and "emphasis" (flat coordinates; the logit metric vanishes on the gauge), the non-pivot
    productions for "shares" (the local coordinates `ϑ` of VI.D10: every share but the first of its
    rule). `output` is `F_out`'s diagonal `v_s(R)/P(p|R)` (block-diagonal over rules in the output
    coordinates); `chart_jacobian` is `Dχ`, the derivative of the rows `[production, coordinate]`.
    """

    matrix: np.ndarray
    coordinates: str
    index: tuple
    output: ProductionMap
    chart_jacobian: np.ndarray
    start: str

    def rank(self, tolerance: float = RANK_TOLERANCE) -> int:
        """The numerical rank of the metric (relative to its largest eigenvalue)."""
        return _rank(self.matrix, tolerance)

    def kernel(self, tolerance: float = RANK_TOLERANCE) -> np.ndarray:
        """An orthonormal basis of the metric's kernel, one column per direction."""
        values, vectors = np.linalg.eigh((self.matrix + self.matrix.T) / 2)
        top = max(float(np.max(np.abs(values))), 0.0)
        return vectors[:, np.abs(values) <= tolerance * top] if top > 0 else vectors


def fisher_metric(priced: PricedGrammar, coordinates: str = "logits", start: str | None = None) -> FisherMetric:
    """The Fisher information of the derivation law from `start` in `coordinates` (VI.20(b), VI.27(c)).

    `F_out = ⊕_R v_s(R)·diag(1/P(·|R))` pulled back by the chart differential, `Dχᵀ F_out Dχ` (VI.20(b)).
    `coordinates`: "logits" (share logits), "shares" (the local share coordinates of VI.D10) or
    "emphasis" (the charge becoming `γ̃·e^{dh}`; VI.27(c): its kernel is `null_emphasis` of every rule
    vector, and its rank `Σ_R (n_R − 1)` over the rules reachable from `s`).
    """
    priced = read_pricing(priced)
    if coordinates not in METRIC_COORDINATES:
        raise InvalidArgument(f"coordinates must be one of {METRIC_COORDINATES}, got {coordinates!r}")
    g = priced.grammar
    s = start_index(g, start)
    point = _point(priced)
    D = _chart_jacobian(priced, point, coordinates)
    v = visitation(g, point.P, s)  # the mean visitation of the drawn rows on the grammar
    out = v[point.r] / point.P
    if coordinates == "shares":
        free = _non_pivots(g)
        index = tuple(g.productions[p].key for p in free)
    else:
        index = tuple(p.key for p in g.productions)
    matrix = D.T @ (out[:, None] * D)
    return FisherMetric((matrix + matrix.T) / 2, coordinates, index, g.production_map(out), D, g.rules[s])


# -- second order (VI.20(a)) ----------------------------------------------------------------------------------


def moment_hessian(priced: PricedGrammar, coefficients: Any = None) -> np.ndarray:
    """`Σ_R a(R) ∇²_η Γ̄(R)`, an array `[production, production]` in share logits (VI.20(a)).

    `coefficients` as in `charge_gradient` (None: the start's `Γ̄`). One adjoint solve
    `λ = (I − Jᵀ)⁻¹ a` and the source of the second-derivative system (module docstring); symmetric,
    and zero on the gauge in both arguments.
    """
    priced = read_pricing(priced)
    g = priced.grammar
    point = _point(priced)
    a = _rule_coefficients(g, coefficients)
    lam = resolvent_solve(_solver_jacobian(priced), a, transpose=True, parts=blocks(g))
    J = charge_jacobian(priced, "logits")
    return _weighted_second(point, lam, J)


def charge_hessian(priced: PricedGrammar, target: Any, form: str = "full") -> np.ndarray:
    """The Hessian of `Obj(η) = ½‖Γ̄(η) − Γ̄^tgt‖²` in share logits (VI.20(a)).

    `form="full"`: `J_resᵀJ_res + Σ_R e_η(R) ∇²Γ̄(R)` (the full Hessian, VI.20(a), `PricedGrammars.Book.ChapterVI.cutIf_objectiveHessian`);
    `form="gauss_newton"`: `J_resᵀJ_res`. `target` is `{rule: Γ̄^tgt}` naming every rule, an array over
    rules, or a pricing on the same skeleton (its solved charges).
    """
    priced = read_pricing(priced)
    if form not in ("full", "gauss_newton"):
        raise InvalidArgument(f"form must be 'full' or 'gauss_newton', got {form!r}")
    J = charge_jacobian(priced, "logits")
    H = J.T @ J
    if form == "full":
        e = priced.solved_charge.array - solved_charge_target(priced.grammar, target)
        H = H + moment_hessian(priced, e)
    return (H + H.T) / 2


def solved_charge_target(grammar: Grammar, target: Any) -> np.ndarray:
    """A solved-charge target `Γ̄^tgt` as an array over rules (VI.D9): `{rule: value}` naming every rule,
    an array, or a pricing on the same skeleton (its solved charges). Finite values; VI.20–VI.22 read
    any real vector."""
    source = priced_of(target)
    if isinstance(source, PricedGrammar):
        require_skeleton(grammar, source.grammar, "the target pricing")
        return source.solved_charge.array.copy()
    return rule_vector(grammar, target, "target")


# -- conditioning (VI.23, VI.23′, VI.23″) -------------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class JacobianConditioning:
    """The conditioning of `J_res = ∂Γ̄/∂η` on the gauge quotient and its factors (VI.23′, VI.23″).

    `J_res = (I − J)⁻¹ B`, `B` block-diagonal over rules with the row `b_R = (P(p|R)(Γ̄(p) − Γ̄(R)))_p`
    (VI.23″, `PricedGrammars.Book.ChapterVI.cutIf_residualJacobian_eq_inv_mul_logitSource`). `rank` is the number of rules with `b_R ≠ 0` (`varying`), the rules whose
    solved charges through the productions are not all equal (`PricedGrammars.Book.ChapterVI.cutIf_residualJacobian_rank_logitSource_iff`).
    `gains` are the singular values of `J_res` on the gauge quotient (dimension `Σ_R (n_R − 1)`, zeros
    included); `cond` is their largest over their least (`inf` below full column rank; `cond**2` is
    `cond(∇²Obj)` at a zero residual, VI.23's reading); `cond_nonzero` the same over the nonzero
    gains (its square is `PricedGrammars.Book.ChapterVI.cutIf_residualRangeCondSq_bounds`'s reading). `row_norms` are `‖b_R‖`, `spread_b` their spread over
    `varying`; `cond_resolvent` is `c_res = cond((I − J)⁻¹)` and `cond_resolvent_varying` is `cond(K_S)`,
    `K_S` the columns of `(I − J)⁻¹` at `varying`; `bounds = (cond(K_S)/s_b, cond(K_S)·s_b)` encloses
    `cond_nonzero` (`PricedGrammars.Book.ChapterVI.cutIf_residualRangeCondSq_bounds`). On a grounded all-binary skeleton (every rule has two
    productions, `t(R)` referencing no rule) `binary` holds `β_R = P(t(R)|R)(Γ̄(R) − γ(t(R)))`, the spreads
    `s_P` of `P(t(R)|R)` and `s_Γ̄` of `|Γ̄(R) − γ(t(R))|`, and the bounds `c_res/(s_P s_Γ̄) ≤ cond ≤
    c_res s_P s_Γ̄` (`PricedGrammars.Book.ChapterVI.cutIf_residualJacobian_factors`, when every `β_R ≠ 0`); else `binary` is None.
    """

    rank: int
    varying: tuple[str, ...]
    gains: np.ndarray
    cond: float
    cond_nonzero: float
    row_norms: NamedArray
    spread_b: float
    cond_resolvent: float
    cond_resolvent_varying: float
    bounds: tuple[float, float]
    binary: "BinaryFactors | None"


@dataclass(frozen=True, eq=False)
class BinaryFactors:
    """The three factors of `cond(J_res)` on a grounded all-binary skeleton (VI.23′, `PricedGrammars.Book.ChapterVI.cutIf_residualJacobian_factors`)."""

    terminal: tuple
    beta: NamedArray
    spread_P: float
    spread_gap: float
    bounds: tuple[float, float]


def jacobian_conditioning(priced: PricedGrammar, tolerance: float = RANK_TOLERANCE) -> JacobianConditioning:
    """The conditioning of the share coordinates at a pricing: `cond(J_res)` and its factors (VI.23′, VI.23″).

    Reads `J_res` in logits on the gauge quotient (an orthonormal basis of the logit vectors summing to
    zero in every rule) and the factorisation `J_res = (I − J)⁻¹ B` (VI.23″); on grounded
    all-binary skeletons also the three factors `c_res`, `s_P`, `s_Γ̄` (VI.23′). The witnesses
    of VI.23 are curves along which these numbers separate from `ρ`. `tolerance` is the
    relative size below which a gain or a row `b_R` counts as zero.
    """
    priced, tolerance = read_pricing(priced), real_number(tolerance, "the tolerance")
    if tolerance < 0:
        raise InvalidArgument(f"the tolerance is at least 0, got {tolerance}")
    g = priced.grammar
    point = _point(priced)
    J = charge_jacobian(priced, "logits")
    b = point.P * (point.through - point.gbar[point.r])
    norms = np.sqrt(np.bincount(point.r, b * b, minlength=point.nR))
    scale = np.bincount(point.r, point.P * point.through, minlength=point.nR)  # = Γ̄(R)
    varying = np.flatnonzero(norms > tolerance * scale)
    gains = np.linalg.svd(J @ _gauge_basis(g), compute_uv=False) if _quotient_dimension(g) else np.zeros(0)
    gains = np.concatenate([gains, np.zeros(max(0, _quotient_dimension(g) - gains.size))])
    top = float(gains.max()) if gains.size else 0.0
    nonzero = gains[gains > tolerance * top] if top > 0 else np.zeros(0)
    cond = _ratio(gains)
    cond_nonzero = _ratio(nonzero)
    K = _resolvent(priced)
    c_res = float(np.linalg.cond(K))
    c_S = float(np.linalg.cond(K[:, varying])) if varying.size else float("nan")
    s_b = _ratio(norms[varying]) if varying.size else float("nan")
    bounds = (c_S / s_b, c_S * s_b) if varying.size else (float("nan"), float("nan"))
    return JacobianConditioning(
        rank=int(nonzero.size), varying=tuple(g.rules[i] for i in varying), gains=gains, cond=cond,
        cond_nonzero=cond_nonzero, row_norms=g.rule_map(norms), spread_b=s_b, cond_resolvent=c_res,
        cond_resolvent_varying=c_S, bounds=bounds, binary=_binary_factors(g, point, c_res))


# -- the shared reading of a pricing ----------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class _Point:
    """The arrays of a pricing on its priced skeleton (the cut skeleton for a cut pricing)."""

    nR: int
    nP: int
    r: np.ndarray
    n: np.ndarray
    C: Any  # sparse references [production, rule] of the priced skeleton
    C_dense: np.ndarray
    gamma: np.ndarray
    m: np.ndarray
    P: np.ndarray
    gbar: np.ndarray
    through: np.ndarray


def _point(priced: PricedGrammar) -> _Point:
    g = priced.grammar
    C = g.references(priced.cut).tocsr().astype(float)
    values = (priced.charge.array, priced.shares.array, priced.probabilities.array,
              priced.solved_charge.array, priced.solved_charge_through.array)
    if not all(np.all(np.isfinite(x)) and np.all(x > 0) for x in values):
        raise InvalidArgument("the derivatives read positive finite doubles: the charge, the shares, the rows "
                              "and the solved charges of this pricing must all be representable")
    gamma, m, P, gbar, through = values
    return _Point(len(g.rules), len(g.productions), g.prod_rule, g.n.astype(float), C, C.toarray(),
                  gamma, m, P, gbar, through)


def _solver_jacobian(priced: PricedGrammar) -> np.ndarray:
    g = priced.grammar  # a cut pricing is differentiated on its cut skeleton at its frozen charge
    system = solve.global_system(g, priced.charge.array, priced.shares.array, priced.cut)
    return solve.tangent(system, priced.solved_charge.array)[0]


def _resolvent(priced: PricedGrammar) -> np.ndarray:
    """`(I − J)⁻¹` as a dense array."""
    g = priced.grammar
    return resolvent_solve(_solver_jacobian(priced), np.eye(len(g.rules)), parts=blocks(g))


def _partial(priced: PricedGrammar, wrt: str) -> np.ndarray:
    """The factor of each production in `∂Φ(Γ̄)(R)/∂θ_q`: `P(Γ̄(·) − Γ̄)` for logits, `−Γ̄²/(n Γ̄(·))` for
    shares, `Γ̄ P γ̃/Γ̄(·)` for the emphasis."""
    if wrt not in COORDINATES + (EMPHASIS,):
        raise InvalidArgument(f"wrt must be one of {COORDINATES + (EMPHASIS,)}, got {wrt!r}")
    g = priced.grammar
    r = g.prod_rule
    solved_charge = priced.solved_charge.array[r]
    prod_solved_charge = priced.solved_charge_through.array
    if wrt == "logits":
        return priced.probabilities.array * (prod_solved_charge - solved_charge)
    if wrt == EMPHASIS:
        return solved_charge * priced.probabilities.array * priced.charge.array / prod_solved_charge
    return -(solved_charge**2) / (g.n[r] * prod_solved_charge)


def _statistic(priced: PricedGrammar, statistic: Any) -> np.ndarray:
    if isinstance(statistic, str) and statistic == "entropy":
        return -np.asarray(priced.probabilities.log, dtype=float)
    return read_statistic(priced, statistic)


def _by_rule_rows(r: np.ndarray, nR: int, rows: np.ndarray) -> np.ndarray:
    """`out[R] = Σ_{p∈R} rows[p]`."""
    out = np.zeros((nR,) + rows.shape[1:])
    np.add.at(out, r, rows)
    return out


def _softmax_jacobian(point: _Point) -> np.ndarray:
    """`∂w_p/∂η_a = [R_p = R_a] w_p (δ_pa − w_a)`, `w = m/n`."""
    w = point.m / point.n[point.r]
    same = point.r[:, None] == point.r[None, :]
    return same * (w[:, None] * (np.eye(point.nP) - w[None, :]))


def _chart_jacobian(priced: PricedGrammar, point: _Point, coordinates: str) -> np.ndarray:
    """`Dχ[q, θ] = ∂P(q|R)/∂θ`: through `ln P(q|R) = ln m_q − ln n_R + ln Γ̄(R) − ln Γ̄(q)`."""
    r = point.r
    if coordinates == EMPHASIS:
        dG = charge_jacobian(priced, EMPHASIS)
        dlog = dG[r] / point.gbar[r, None] - (np.diag(point.gamma) + point.C @ dG) / point.through[:, None]
        return point.P[:, None] * dlog
    if coordinates == "logits":
        dG = charge_jacobian(priced, "logits")
        w = point.m / point.n[r]
        own = (r[:, None] == r[None, :]) * (np.eye(point.nP) - w[None, :])
        dlog = own + dG[r] / point.gbar[r, None] - (point.C @ dG) / point.through[:, None]
        return point.P[:, None] * dlog
    dG = charge_jacobian(priced, "shares")
    dlog = np.diag(1.0 / point.m) + dG[r] / point.gbar[r, None] - (point.C @ dG) / point.through[:, None]
    return (point.P[:, None] * dlog) @ _local_frame(priced.grammar)


def _non_pivots(g: Grammar) -> np.ndarray:
    """Every production but the first of its rule (the pivot), in the grammar's order."""
    first = np.zeros(len(g.productions), dtype=bool)
    first[np.unique(g.prod_rule, return_index=True)[1]] = True
    return np.flatnonzero(~first)


def _local_frame(g: Grammar) -> np.ndarray:
    """`∂m/∂ϑ`: the local share coordinate of a non-pivot `p ∈ R` moves `m_p` up and the pivot of `R` down."""
    free = _non_pivots(g)
    pivot = np.unique(g.prod_rule, return_index=True)[1]
    T = np.zeros((len(g.productions), free.size))
    T[free, np.arange(free.size)] = 1.0
    T[pivot[g.prod_rule[free]], np.arange(free.size)] = -1.0
    return T


def _weighted_second(point: _Point, lam: np.ndarray, J: np.ndarray) -> np.ndarray:
    """`λᵀ src` (module docstring): `Σ_R a(R) ∂²Γ̄(R)/∂η_a∂η_b` for `λ = (I − Jᵀ)⁻¹ a`."""
    r = point.r
    w = point.m / point.n[r]
    lam_scaled = lam[r] * point.gbar[r] ** 2  # λ_R Γ̄(R)², per production
    Gp = point.C @ J  # ∂Γ̄(p)/∂η
    W1 = _softmax_jacobian(point)
    # T1: −Σ_p c_p ∂²w_p, c_p = λ_R Γ̄(R)²/Γ̄(p), per rule: δ_ab w_a(c_a − A) − w_a w_b(c_a + c_b − 2A)
    c = lam_scaled / point.through
    A = np.bincount(r, c * w, minlength=point.nR)[r]
    same = r[:, None] == r[None, :]
    T1 = -(np.diag(w * (c - A)) - same * (np.outer(w, w) * (c[:, None] + c[None, :] - 2 * A[:, None])))
    c2 = lam_scaled / point.through**2
    T2 = W1.T @ (c2[:, None] * Gp)
    c3 = lam_scaled * w / point.through**3
    T3 = -2.0 * Gp.T @ (c3[:, None] * Gp)
    T4 = 2.0 * J.T @ ((lam / point.gbar)[:, None] * J)
    H = T1 + T2 + T2.T + T3 + T4
    return (H + H.T) / 2


def _gauge_basis(g: Grammar) -> np.ndarray:
    """An orthonormal basis of the logit vectors summing to zero in every rule (the gauge quotient)."""
    columns = []
    for rule in range(len(g.rules)):
        ix = np.flatnonzero(g.prod_rule == rule)
        if ix.size < 2:
            continue
        block = np.eye(ix.size) - 1.0 / ix.size
        q, _ = np.linalg.qr(block)
        basis = np.zeros((len(g.productions), ix.size - 1))
        basis[ix] = q[:, : ix.size - 1]
        columns.append(basis)
    return np.hstack(columns) if columns else np.zeros((len(g.productions), 0))


def gauge_projector(g: Grammar) -> np.ndarray:
    """`Π[a, b] = 1/n_R` when `a, b` lie in one rule `R`: the orthogonal projector onto the gauge (per-rule
    constant logit shifts). The second-order steps solve `(A + Π) z = b` (the gauge-fixed solve)."""
    r = g.prod_rule
    return (r[:, None] == r[None, :]) / g.n[r][:, None].astype(float)


def _quotient_dimension(g: Grammar) -> int:
    return int(np.sum(g.n - 1))


def _ratio(values: np.ndarray) -> float:
    """Largest over least (`inf` when the least is zero, `nan` when empty)."""
    if values.size == 0:
        return float("nan")
    least = float(np.min(values))
    return float(np.max(values)) / least if least > 0 else float("inf")


def _rank(matrix: np.ndarray, tolerance: float) -> int:
    s = np.linalg.svd(matrix, compute_uv=False)
    return int(np.sum(s > tolerance * s.max())) if s.size and s.max() > 0 else 0


def _binary_factors(g: Grammar, point: _Point, c_res: float) -> BinaryFactors | None:
    """`β`, `s_P`, `s_Γ̄` and their bounds on a grounded all-binary skeleton, else None."""
    if not np.all(g.n == 2):
        return None
    refs = np.diff(point.C.indptr)  # stored references per production
    terminal = []
    for rule in range(point.nR):
        ix = np.flatnonzero(point.r == rule)
        bare = [p for p in ix if refs[p] == 0 or not np.any(point.C_dense[p])]
        if not bare:
            return None
        terminal.append(bare[0])
    t = np.array(terminal)
    Pt = point.P[t]
    gap = np.abs(point.gbar - point.gamma[t])
    beta = Pt * (point.gbar - point.gamma[t])
    s_P, s_gap = _ratio(Pt), _ratio(gap)
    bounds = (c_res / (s_P * s_gap), c_res * s_P * s_gap) if np.all(beta != 0) else (float("nan"), float("nan"))
    return BinaryFactors(tuple(g.productions[p].key for p in t), g.rule_map(beta), s_P, s_gap, bounds)


def _rule_coefficients(g: Grammar, coefficients: Any) -> np.ndarray:
    a = np.zeros(len(g.rules))
    if coefficients is None:
        a[g.start_index] = 1.0
    elif isinstance(coefficients, str):
        a[start_index(g, coefficients)] = 1.0
    elif isinstance(coefficients, Mapping):
        for rule, value in coefficients.items():
            a[g.rule_index(rule)] = real_number(value, f"coefficients: the value of rule {rule!r}")
    else:
        a = number_array(coefficients, "coefficients")
        if a.shape != (len(g.rules),):
            raise InvalidArgument(f"coefficients: expected {len(g.rules)} values, one per rule")
    require_finite(g, a, "coefficients")
    return a
