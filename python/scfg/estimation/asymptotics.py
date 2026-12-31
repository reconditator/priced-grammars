"""The Fisher information and the limit covariances of the share estimators (VI.D10, VI.6, VI.7).

`fisher_information(priced)` is `I(m) = Dχᵀ F_out Dχ`; `limit_covariance(priced, estimator)` the delta-method
limit covariances `Σ_pl` (plug-in) and `Σ_loc` (pooled), in closed form from the exact covariances of the
per-derivation sums (`_choice_covariances`). The statements, the cut arm and the scope are in the docstring of
`estimation.estimators`, which re-exports these names.

## Implements
G40 (VI.6), G41 (VI.7(a), (c)–(e)); VI.D10.

## Scope
As `estimation.estimators`'s.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np

from .. import systems
from ..errors import InvalidArgument
from ..measure import common
from ..moves.frame import read_pricing
from ..moves.gradient import charge_jacobian
from ..priced import PricedGrammar


@dataclass(frozen=True, eq=False)
class FisherInformation:
    """The Fisher information `I(m) = Dχᵀ F_out Dχ` of the complete-derivation model at a share vector (VI.D10,
    VI.7(a)), in the local coordinates `ϑ` of the share simplex: the share of every production but each rule's
    pivot (the pivot carries `n_R` minus the others; here the LAST production of each rule).

    `coordinates` are the production keys of `ϑ`; `chart_jacobian` is `Dχ = ∂P(p|R)/∂ϑ` (productions × `d`, the
    chart differential, columns tangent to the rows); `output_fisher` the diagonal of `F_out`, `v_s(R)/P(p|R)`
    (the multinomial information of the output row at `R`, weighted by the expected visits); `matrix` is `I(m)`,
    positive definite; `score_jacobian` is `∂ ln P(p|R)/∂ϑ`, so the score of a derivation is
    `score_jacobianᵀ cnt_τ`."""

    coordinates: tuple
    matrix: np.ndarray
    chart_jacobian: np.ndarray
    output_fisher: np.ndarray
    score_jacobian: np.ndarray

    def inverse(self) -> np.ndarray:
        """`I(m)⁻¹`: the plug-in's limit covariance in local coordinates (VI.7(c)), the least of every RAL
        estimator (VI.7(b))."""
        return np.linalg.inv(self.matrix)


def _coordinates(g) -> tuple[np.ndarray, np.ndarray]:
    """`(coords, E)`: the non-pivot production positions (pivot: the last of each rule) and `E = ∂m/∂ϑ`."""
    coords = [int(k) for k in range(len(g.productions))
              if not (k + 1 == len(g.productions) or g.prod_rule[k + 1] != g.prod_rule[k])]
    E = np.zeros((len(g.productions), len(coords)))
    for j, k in enumerate(coords):
        E[k, j] = 1.0
        last = int(np.flatnonzero(g.prod_rule == g.prod_rule[k])[-1])
        E[last, j] = -1.0
    return np.array(coords, dtype=int), E


def _require_share_vector(priced: PricedGrammar) -> None:
    m = priced.shares.array
    if not np.all(m > 0):
        raise InvalidArgument("the Fisher information and the limit covariances are read at a share vector "
                              "(strictly positive shares, VI.D10); this pricing has a zero share")


def fisher_information(priced: PricedGrammar) -> FisherInformation:
    """`I(m) = Dχᵀ F_out Dχ` (VI.7(a)) at the share vector of `priced`, its charge and arm: `Dχ` from the
    implicit-function derivative of the pricing output (`∂Γ̄/∂m` by the adjoint of the solver Jacobian,
    `moves.gradient.charge_jacobian`, then `P(p|R) = m_p Γ̄(R)/(n_R Γ̄(p))` differentiated), `F_out` the
    visit-weighted multinomial information of the output rows. At a cut pricing the chart and the solve are
    the cut skeleton's at the frozen charge, the visits those of the cut law on `G`. Positive definite at a
    share vector. A measurement: nothing is installed."""
    priced = read_pricing(priced)
    _require_share_vector(priced)
    g = priced.grammar
    r = g.prod_rule
    m = priced.shares.array
    x = priced.solved_charge.array
    through = priced.charge.array + g.references(priced.cut) @ x
    P = common.output(priced)
    dG = charge_jacobian(priced, wrt="shares")  # ∂Γ̄(R)/∂m_q, rules × productions
    dlogP = (np.diag(1.0 / m) + dG[r] / x[r][:, None]
             - (g.references(priced.cut) @ dG) / through[:, None])  # ∂ ln P(p|R) / ∂m_q
    coords, E = _coordinates(g)
    score = dlogP @ E  # ∂ ln P / ∂ϑ
    D_chi = P[:, None] * score
    v = systems.visitation(g, P, g.start_index)
    F_out = v[r] / P
    info = D_chi.T @ (F_out[:, None] * D_chi)
    keys = tuple(g.productions[k].key for k in coords)
    return FisherInformation(keys, (info + info.T) / 2, D_chi, F_out, score)


@dataclass(frozen=True, eq=False)
class LimitCovariance:
    """The limit covariance of an estimator of the shares (VI.6, VI.7): `√n(m̂ − m_true) ⇒ 𝒩(0, Σ)`.

    `matrix` is `Σ` over all productions (each rule's block has rank at most `n_R − 1`: its rows sum to zero);
    `local` is `Σ` in the local coordinates `ϑ` (`coordinates`, the non-pivot productions of
    `FisherInformation`); `estimator` names the estimator ("plug-in" or "pooled"). For the pooled estimator
    `excess` is the identified excess `∂_x𝔪 Cov(ξ) ∂_x𝔪ᵀ` over the plug-in's covariance (VI.7(d)), over all
    productions; None for the plug-in."""

    estimator: str
    matrix: np.ndarray
    local: np.ndarray
    coordinates: tuple
    excess: np.ndarray | None = None


def limit_covariance(priced: PricedGrammar, estimator: Any = None) -> LimitCovariance:
    """`Σ` of VI.6 at the share vector `m_true` of `priced` (its charge and arm), by the delta method on the
    per-derivation sums, in closed form: `Σ_pl = D𝔣_pl Cov(cnt) D𝔣_plᵀ` for `PlugIn()` (the default) and
    `Σ_loc = D𝔣_loc Cov(X) D𝔣_locᵀ` for `Pooled()`, with `X_τ = (cnt_τ, Γ^Σ_τ)` the production counts and the
    pooled subtree charge of one derivation (over pieces at a cut pricing); `D𝔣` the derivatives of the two share
    maps at the per-derivation means (the count system's by implicit differentiation). Both maps read the counts of a
    rule only through their ratios, so `Cov(X)` enters through the part of `X` the choices at the nodes make, whose
    covariance is a product of visits (`_choice_covariances`). In local coordinates `Σ_pl = I(m_true)⁻¹`
    (VI.7(c)) and `Σ_loc − Σ_pl = ∂_x𝔪 Cov(ξ) ∂_x𝔪ᵀ ⪰ 0` (VI.7(d)), `ξ` the influence function of the pooled charge
    minus its projection on the score. `PseudoShares(...)` has the limit covariance of its inner estimator (VI.8(b),
    the limit law). Not an estimator of `Σ` from data: the law's own. A measurement.

    The matrices are dense, productions × productions: a fraction of a second at 700 productions."""
    from .estimators import PlugIn, Pooled, PseudoShares  # lazy: estimators re-exports this module

    priced = read_pricing(priced)
    _require_share_vector(priced)
    if isinstance(estimator, PseudoShares):  # VI.8(b): the shrink is O(1/n), so the limit law is the inner one's
        inner = limit_covariance(priced, estimator.inner)
        return LimitCovariance(f"pseudo-shares ({inner.estimator})", inner.matrix, inner.local, inner.coordinates,
                               inner.excess)
    name = "plug-in" if estimator is None or isinstance(estimator, PlugIn) or (isinstance(estimator, str) and estimator == "plug-in") else None
    if name is None and (isinstance(estimator, Pooled) or (isinstance(estimator, str) and estimator == "pooled")):
        name = "pooled"
    if name is None:
        raise InvalidArgument(f"limit_covariance reads the plug-in (PlugIn()) or the pooled estimator (Pooled()), "
                              f"not {estimator!r}")
    g = priced.grammar
    r, n = g.prod_rule, g.n
    P = common.output(priced)
    visits = systems.visitation(g, P, g.start_index)
    through = priced.solved_charge_through.array
    same_rule = r[:, None] == r[None, :]
    # the share map at counts N and the vector x: m_p = n_R w_p / W_R, w_p = N_p a_p, a = γ + C x
    w = visits[r] * P * through
    W = np.bincount(r, w, minlength=len(n))
    K = (np.eye(len(r)) - same_rule * (w / W[r])[:, None]) * (n / W)[r][:, None]  # ∂𝔪/∂w
    dm_dN = K * through[None, :]
    dm_dx = K @ ((visits[r] * P)[:, None] * g.references(priced.cut).toarray())
    choices = _choice_covariances(priced, P, visits)
    if name == "plug-in":
        # implicit differentiation of the count system N(R) x(R) = Σ_p N_p a_p(x)
        rise = np.zeros((len(n), len(r)))
        rise[r, np.arange(len(r))] = choices.rise / visits[r]
        D = dm_dN + dm_dx @ (choices.piece_visits @ rise)
        sigma, excess = D @ choices.counts @ D.T, None
    else:
        by_visit = dm_dx / visits[None, :]  # x = Γ^Σ/N(R) moves by ξ/N(R)
        mixed = dm_dN @ choices.counts_charge @ by_visit.T
        sigma = dm_dN @ choices.counts @ dm_dN.T + mixed + mixed.T + by_visit @ choices.charge @ by_visit.T
        # the identified excess (VI.7(d)): ξ minus its projection on the score span
        info = fisher_information(priced)
        on_score = choices.counts_charge.T @ info.score_jacobian
        rest = choices.charge - on_score @ np.linalg.solve(info.matrix, on_score.T)
        excess = by_visit @ rest @ by_visit.T
        excess = (excess + excess.T) / 2
    sigma = (sigma + sigma.T) / 2
    coords, _ = _coordinates(g)
    keys = tuple(g.productions[k].key for k in coords)
    return LimitCovariance(name, sigma, sigma[np.ix_(coords, coords)], keys, excess)


@dataclass(frozen=True, eq=False)
class _Choices:
    """The covariances, under the law, of what the choices at the nodes of one derivation add up to (see
    `_choice_covariances`), with the pieces they are made of."""

    counts: np.ndarray  # productions × productions
    counts_charge: np.ndarray  # productions × rules
    charge: np.ndarray  # rules × rules
    rise: np.ndarray  # per production: γ_x(p) − Γ̄(R)
    piece_visits: np.ndarray  # N(S, R): the R-nodes in the piece of an S-node, itself included


def _choice_covariances(priced: PricedGrammar, P: np.ndarray, visits: np.ndarray) -> _Choices:
    """The covariances of `cnt_τ(p) − P(p|R) cnt_τ(R)` and `ξ_τ(S) = Γ^Σ_τ(S) − Γ̄(S) cnt_τ(S)`.

    Both are sums over the nodes of `τ` of a term of mean zero given everything above the node, so terms at
    different nodes are uncorrelated. A node of rule `R` that applies `p` adds `𝟙_p − P(·|R)` to the first and
    `rise(p) = Γ̄(p) − Γ̄(R)` to `ξ(S)` for each `S`-node above it in its piece (itself included). Hence, with `v` the
    visits from the start, `N = (I − M)⁻¹` on the pieces and `V = N ⟨rise²⟩` the variance of one subtree's charge,

        Cov(cnt − P cnt(R))_{pq} = v(R)(P_p [p = q] − P_p P_q)      (p, q in one rule),
        Cov(·_p, ξ(S))           = v(S) N(S, R) P_p rise(p),
        Cov(ξ(S), ξ(S′))         = v(S) N(S, S′) V(S′) + v(S′) N(S′, S) V(S) − [S = S′] v(S) V(S),

    the last because two nodes above a third lie one above the other."""
    g = priced.grammar
    r = g.prod_rule
    rise = priced.solved_charge_through.array - priced.solved_charge.array[r]
    N = systems.resolvent_solve(systems.mean_matrix(g, P, cut=priced.cut, sparse=True), np.eye(len(g.rules)),
                                parts=systems.blocks(g))
    V = N @ np.bincount(r, P * rise**2, minlength=len(g.rules))
    counts = visits[r][:, None] * (np.diag(P) - (r[:, None] == r[None, :]) * np.outer(P, P))
    counts_charge = (P * rise)[:, None] * (visits[:, None] * N).T[r]
    nested = visits[:, None] * N * V[None, :]
    return _Choices(counts, counts_charge, nested + nested.T - np.diag(visits * V), rise, N)
