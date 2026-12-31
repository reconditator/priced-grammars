"""G40, G41 in closed form - the limit covariances and the Fisher information as callables (VI.6, VI.7; VI.D10).

Guarantee G41 (quoted):

    "Efficiency: the plug-in estimator through the share map attains the least limit covariance among regular
    asymptotically linear estimators (the program's definition of efficiency), under the data model, and the local
    estimator's covariance exceeds it by a positive-semidefinite amount that is exactly identified. It is efficient
    in the classical sense too: every estimator regular in the limit-law sense (Hájek–Le Cam) has as limit law the
    plug-in's normal law convolved with independent noise (VI.7(f))."

`estimation.fisher_information(priced)` is `I(m) = Dχᵀ F_out Dχ` in the local coordinates of the share simplex
(the non-pivot shares); `estimation.limit_covariance(priced, estimator)` is the delta-method `Σ` of VI.6 for
the plug-in and the pooled estimator, from the exact first and second moments of the per-derivation sums
`X_τ = (cnt_τ, Γ^Σ_τ)` under the pricing output. Checked:
  * VI.6, the plug-in: `Σ_pl` equals the oracle's delta-method covariance (`l3oracle.sigma_plugin_u`, the
    multinomial count-ratio covariance through the oracle's own chart read-off, mapped from logits to shares by
    finite differences) on every battery shape, three random pricings each (1e-6 relative: the oracle's finite
    differences); each rule's block of `Σ_pl` and `Σ_loc` sums to zero (rank at most `n_R − 1`);
  * VI.7(a): `I` equals the oracle's Fisher information (`l3oracle.fisher_u`, minus the Hessian of the expected
    log-likelihood in logits by second differences) carried to the share coordinates (1e-4 relative), equals
    the covariance of the score `Gᵀ cnt_τ` from the exact moments (1e-10), and is positive definite;
  * VI.7(c): `Σ_pl = I⁻¹` in local coordinates (1e-10), on the full arm and at a component-supplied charge;
    the chart differential `Dχ` agrees with finite differences of the re-solved pricing output on both arms;
  * VI.7(d): `Σ_loc − Σ_pl = ∂_x𝔪 Cov(ξ) ∂_x𝔪ᵀ`, positive semidefinite (both arms);
  * the moments: on the acyclic shape the mean and covariance of `X_τ` equal the enumerated finite sums
    (1e-12); on a cyclic shape they match 60000 draws within five standard errors;
  * VI.7(e): on `S → ε | ⟨S⟩⟨S⟩` at the unit charge, `m_true = (0.56, 1.44)` (output `(0.7, 0.3)`, `Γ̄ = 2.5`), the
    plug-in's limit variance of the terminal share is `12.96 × 0.084 = 1.08864` and the pooled estimator's is
    `1.23088896`, strictly above.
"""

import itertools
import math

import l3oracle as L
import numpy as np
import pytest
from l3moments import tree_moments

import scfg
from scfg.enumeration.canonical import Canonical
from scfg.estimation import Pooled, fisher_information, limit_covariance
from scfg.estimation.asymptotics import _choice_covariances, _coordinates
from scfg.estimation.corpus import tally


def _instance(g, seed):
    inst = L.thin(g, seed=seed + 20, spread=0.8, rho_max=0.85)
    return inst, g.price(charge=inst.gamma, shares=inst.m)


@pytest.mark.parametrize("seed", range(3))
def test_plugin_covariance_is_the_oracle_delta_method_and_the_inverse_information(grammar, seed):
    g = grammar
    if not len(L.free_productions(g)):
        pytest.skip("every rule has one production")
    inst, p = _instance(g, seed)
    S_u, _ = L.sigma_plugin_u(g, inst.gamma, inst.m)
    J = L.jac(lambda u: L.m_of_u(g, u), L.u_of_m(g, inst.m), 1e-6)  # ∂m/∂u
    S_m = J @ S_u @ J.T
    pl = limit_covariance(p)
    scale = np.max(np.abs(S_m))
    assert np.max(np.abs(pl.matrix - S_m)) < 1e-6 * scale
    info = fisher_information(p)
    assert np.all(np.linalg.eigvalsh(info.matrix) > 0)
    assert np.max(np.abs(pl.local - info.inverse())) < 1e-10 * np.max(np.abs(pl.local))
    lo = limit_covariance(p, Pooled())
    for cov in (pl.matrix, lo.matrix):
        sums = np.stack([cov[g.prod_rule == R].sum(axis=0) for R in range(len(g.rules))])
        assert np.max(np.abs(sums)) < 1e-10 * max(1.0, np.max(np.abs(cov)))


@pytest.mark.parametrize("seed", range(2))
def test_fisher_information_is_the_oracle_hessian_and_the_score_covariance(grammar, seed):
    g = grammar
    if not len(L.free_productions(g)):
        pytest.skip("every rule has one production")
    inst, p = _instance(g, seed)
    info = fisher_information(p)
    coords, E = _coordinates(g)
    # the oracle's information in logits u, carried to ϑ: I_u = (∂ϑ/∂u)ᵀ I_ϑ (∂ϑ/∂u)
    I_u = L.fisher_u(g, inst.gamma, inst.m)
    dtheta_du = L.jac(lambda u: L.m_of_u(g, u)[coords], L.u_of_m(g, inst.m), 1e-6)
    carried = dtheta_du.T @ info.matrix @ dtheta_du
    assert np.max(np.abs(carried - I_u)) < 1e-4 * np.max(np.abs(I_u))
    # the score covariance from the exact moments of the counts
    mean, cov = tree_moments(g, p.probabilities.array, p.charge.array, False)
    nP = len(g.productions)
    G = info.score_jacobian
    assert abs(float(mean[:nP] @ G @ np.ones(G.shape[1]))) < 1e-9 * max(1.0, np.max(np.abs(G)))  # E score = 0
    assert np.max(np.abs(G.T @ cov[:nP, :nP] @ G - info.matrix)) < 1e-10 * np.max(np.abs(info.matrix))


@pytest.mark.parametrize("arm", ["full", "cut"])
@pytest.mark.parametrize("name", ["mutual", "chain", "tangled", "expression"])
def test_chart_differential_and_the_identified_excess_on_both_arms(name, arm):
    g = getattr(__import__("grammars"), name)()
    rng = np.random.default_rng(3)
    shares = {R: list(rng.uniform(0.6, 1.4, len(g.rule(R)))) for R in g.rules}
    shares = {R: [x * len(v) / sum(v) for x in v] for R, v in shares.items()}
    p = g.price(charge=scfg.DiversityCharge() if arm == "cut" else None, shares=shares)
    assert bool(p.cut) == (arm == "cut")
    info = fisher_information(p)
    coords, E = _coordinates(g)
    h = 1e-6
    fd = np.zeros_like(info.chart_jacobian)
    for j in range(len(coords)):
        up = p.with_shares(p.shares.array + h * E[:, j]).probabilities.array
        dn = p.with_shares(p.shares.array - h * E[:, j]).probabilities.array
        fd[:, j] = (up - dn) / (2 * h)
    assert np.max(np.abs(fd - info.chart_jacobian)) < 1e-6 * max(1.0, np.max(np.abs(fd)))
    pl, lo = limit_covariance(p), limit_covariance(p, Pooled())
    assert np.max(np.abs(pl.local - info.inverse())) < 1e-10 * np.max(np.abs(pl.local))
    assert np.max(np.abs(lo.matrix - pl.matrix - lo.excess)) < 1e-10 * np.max(np.abs(lo.matrix))
    assert np.min(np.linalg.eigvalsh(lo.excess)) > -1e-10 * np.max(np.abs(lo.matrix))


@pytest.mark.parametrize("arm", ["full", "cut"])
@pytest.mark.parametrize("name", ["mutual", "chain", "tangled", "expression", "branching", "acyclic"])
def test_the_closed_covariances_are_those_of_the_moment_recursion(name, arm):
    """`Cov(cnt − P cnt(R))`, its covariance with `ξ(S) = Γ^Σ(S) − Γ̄(S) cnt(S)`, and `Cov(ξ)`: a linear map of
    `(cnt, Γ^Σ)` carries the recursion's covariance to the three."""
    g = getattr(__import__("grammars"), name)()
    rng = np.random.default_rng(7)
    shares = {R: rng.uniform(0.6, 1.4, len(g.rule(R))) for R in g.rules}
    p = g.price(charge=scfg.DiversityCharge() if arm == "cut" else None,
                shares={R: list(v * len(v) / v.sum()) for R, v in shares.items()})
    P, r, nP, nV = p.probabilities.array, g.prod_rule, len(g.productions), len(g.rules)
    mean, cov = tree_moments(g, P, p.charge.array, bool(p.cut))
    rows = np.zeros((nV, nP))
    rows[r, np.arange(nP)] = 1.0
    A = np.block([[np.eye(nP) - P[:, None] * rows[r], np.zeros((nP, nV))],
                  [-p.solved_charge.array[:, None] * rows, np.eye(nV)]])
    want = A @ cov[:nP + nV, :nP + nV] @ A.T
    got = _choice_covariances(p, P, scfg.systems.visitation(g, P, g.start_index))
    for block, value in ((want[:nP, :nP], got.counts), (want[:nP, nP:], got.counts_charge), (want[nP:, nP:], got.charge)):
        assert np.max(np.abs(block - value)) < 1e-10 * max(1.0, np.max(np.abs(cov)))
    # the centred sums have mean zero
    assert np.max(np.abs(A @ mean[:nP + nV])) < 1e-10 * np.max(np.abs(mean))


def test_moments_are_the_enumerated_sums_on_a_finite_language():
    g = __import__("grammars").acyclic()
    p = g.price(shares={R: list(np.linspace(0.7, 1.3, len(g.rule(R))) * len(g.rule(R))
                                / np.linspace(0.7, 1.3, len(g.rule(R))).sum()) for R in g.rules})
    gamma = p.charge.array
    c = Canonical(g)
    rows, weights = [], []
    for k in itertools.count(1):
        if c.largest_size is not None and k > c.largest_size:
            break
        for r in range(c.count(k)):
            d = c.unrank(k, r)
            t = tally(g, [d], gamma)
            rows.append(np.concatenate([t.array, t.subtree_charge]))
            weights.append(math.prod(float(p.probabilities[n.production.key]) for n in d.nodes()))
    X, w = np.array(rows), np.array(weights)
    assert w.sum() == pytest.approx(1.0, abs=1e-12)
    mu = w @ X
    cov = (X - mu).T @ ((X - mu) * w[:, None])
    mean, exact = tree_moments(g, p.probabilities.array, gamma, False)
    k = X.shape[1]
    assert np.allclose(mean[:k], mu, rtol=1e-12, atol=1e-12)
    assert np.allclose(exact[:k, :k], cov, rtol=1e-10, atol=1e-12)


def test_moments_match_draws_on_a_cyclic_shape():
    g = __import__("grammars").mutual()
    inst = L.thin(g, seed=4, spread=0.5, rho_max=0.6)
    _, cnt, T = L.draw_corpus(g, inst.P, 60000, 11, inst.gamma)
    X = np.hstack([cnt, T])
    mean, cov = tree_moments(g, inst.P, inst.gamma, False)
    k = X.shape[1]
    se_mean = X.std(axis=0, ddof=1) / math.sqrt(len(X))
    assert np.all(np.abs(X.mean(axis=0) - mean[:k]) <= 5 * se_mean + 1e-12)
    centred = X - X.mean(axis=0)
    products = centred[:, :, None] * centred[:, None, :]
    se_cov = products.std(axis=0, ddof=1) / math.sqrt(len(X))
    assert np.all(np.abs(products.mean(axis=0) - cov[:k, :k]) <= 5 * se_cov + 1e-9)


def test_strict_gap_witness():
    """VI.7(e) on `S → ε | ⟨S⟩⟨S⟩`, unit charge, `m_true = (0.56, 1.44)`."""
    g = scfg.Grammar.from_text("S -> ε | S S")
    p = g.price(charge=scfg.UnitCharge(), shares={"S": [0.56, 1.44]})
    assert np.allclose(p.probabilities.array, [0.7, 0.3]) and p.solved_charge["S"] == pytest.approx(2.5)
    pl, lo = limit_covariance(p), limit_covariance(p, Pooled())
    assert pl.matrix[0, 0] == pytest.approx(12.96 * 0.084, rel=1e-12)
    assert pl.local[0, 0] == pytest.approx(fisher_information(p).inverse()[0, 0], rel=1e-12)
    assert lo.matrix[0, 0] == pytest.approx(1.23088896, rel=1e-9)
    assert pl.matrix[0, 0] < lo.matrix[0, 0]
