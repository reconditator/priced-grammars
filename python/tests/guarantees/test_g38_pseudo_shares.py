"""G38 - pseudo-shares (VI.D6, VI.8; Lean: PricedGrammars.Book.ChapterVI.pseudoEstimate_safe, PricedGrammars.Book.ChapterVI.pseudoEstimate_consistency, PricedGrammars.Book.ChapterVI.tendstoInDistribution_pseudoEstimate, PricedGrammars.Book.ChapterVI.witness_treeSkeleton_drawnChart_ne_half).

Guarantee G38 (quoted):

    "The share estimator is a closed share vector at every sample size, priced by its mask (interior once every
    production of every visited rule is observed; boundary points are masks, and the productivity gate passes
    automatically for complete derivations), and it is strongly consistent on every reachable rule when the corpus
    is independent draws from a pricing, unweighted; on a weighted corpus the pooled and the plug-in estimator are
    consistent under the stated weight conditions (at recency weights of a fixed half-life neither is: a stated witness)."

`estimation.PseudoShares(masses, base, inner)` is the share mixture `(cnt(R)·m̂|_R + N^ps_R·m⁰|_R)/(cnt(R) + N^ps_R)`
of either estimator and a base share vector. Checked against the formula written here from the oracle's own
plug-in and pooled estimates (`l3oracle.plugin_shares`, `pooled_shares`):
  * VI.8(a): on every battery shape, small corpora (n in {0, 1, 5, 30}), random masses and bases, both
    estimators: the pseudo-shares are the per-rule mixture (1e-12), strictly positive, rows summing to `n_R`,
    priced safely (the pricing installs with no mask, its output proper and subcritical), and an unvisited rule
    carries `m⁰` exactly; the empty corpus gives `m⁰`;
  * VI.8(b): on a cyclic shape, `√n·|m̂^ps − m̂| ≤ √n·max_R N^ps_R/(cnt(R) + N^ps_R)·n_R → 0` along growing corpora,
    and `m̂^ps → m_true` (the shrink coefficient is `O(1/n)`);
  * VI.8(b), the limit law: `limit_covariance` of the pseudo-shares is the inner estimator's (VI.6);
  * the contrast witness: on `S → ⟨S⟩⟨S⟩ | ε` the row `(1/2, 1/2)` is the output of no share vector (the chart refuses
    it), while the pseudo-shares of every corpus price safely there.
"""

import math

import l3oracle as L
import numpy as np
import pytest

import scfg
from scfg.estimation import Corpus, PlugIn, Pooled, PseudoShares, estimate


def _mixture(g, mhat, m0, cnt, masses):
    r = g.prod_rule
    cR = np.bincount(r, cnt, minlength=len(g.rules))
    return (cR[r] * mhat + masses[r] * m0) / (cR[r] + masses[r])


@pytest.mark.parametrize("n", [0, 1, 5, 30])
@pytest.mark.parametrize("inner", ["plug-in", "pooled"])
def test_pseudo_shares_are_the_share_mixture_and_price_safely(grammar, n, inner):
    g = grammar
    inst = L.thin(g, seed=8, spread=0.7, rho_max=0.8)
    trees, cnt, T = L.draw_corpus(g, inst.P, n, 3, inst.gamma) if n else ([], np.zeros((0, len(g.productions))),
                                                                           np.zeros((0, len(g.rules))))
    rng = np.random.default_rng(n)
    masses = rng.uniform(0.5, 5.0, len(g.rules))
    m0 = np.concatenate([(x := rng.uniform(0.3, 1.7, k)) * k / x.sum() for k in g.n])
    est = PseudoShares(masses, base=m0, inner=PlugIn() if inner == "plug-in" else Pooled())
    fit = estimate(g, Corpus(trees), estimator=est, charge=inst.gamma)
    N = cnt.sum(axis=0)
    base_equal = np.ones(len(g.productions))
    if inner == "plug-in":
        mhat = L.plugin_shares(g, inst.gamma, N, base_equal) if N.any() else base_equal
    else:
        mhat = L.pooled_shares(g, inst.gamma, N, T.sum(axis=0), base_equal)
    want = _mixture(g, mhat, m0, N, masses)
    assert np.allclose(fit.shares.array, want, rtol=1e-12, atol=1e-12)
    assert np.all(fit.shares.array > 0) and not fit.masked  # strictly positive: no mask, no gate
    assert L.is_share_vector(g, fit.shares.array)
    unvisited = np.bincount(g.prod_rule, N, minlength=len(g.rules))[g.prod_rule] == 0
    assert np.array_equal(fit.shares.array[unvisited], m0[unvisited])  # m⁰ exactly
    P = fit.priced.probabilities.array
    assert np.allclose(np.bincount(g.prod_rule, P, minlength=len(g.rules)), 1.0)
    assert L.own_rho_of_priced(fit.priced)[0] < 1.0


def test_shrink_vanishes_at_root_n_and_the_limit_is_the_truth():
    g = __import__("grammars").mutual()
    inst = L.thin(g, seed=2, spread=0.6, rho_max=0.7)
    masses = np.full(len(g.rules), 3.0)
    gaps, errors = [], []
    for n in (100, 1000, 10000):
        trees, cnt, _ = L.draw_corpus(g, inst.P, n, 17, inst.gamma)
        c = Corpus(trees)
        ps = estimate(g, c, estimator=PseudoShares(masses), charge=inst.gamma).shares.array
        pl = estimate(g, c, charge=inst.gamma).shares.array
        cR = np.bincount(g.prod_rule, cnt.sum(axis=0), minlength=len(g.rules))
        bound = np.max(masses / (cR + masses) * g.n)
        assert math.sqrt(n) * np.max(np.abs(ps - pl)) <= math.sqrt(n) * bound + 1e-12
        gaps.append(math.sqrt(n) * np.max(np.abs(ps - pl)))
        errors.append(np.max(np.abs(ps - inst.m)))
    assert gaps[2] < gaps[1] < gaps[0] and gaps[2] < 0.5 * gaps[0]  # √n·|m̂^ps − m̂| ~ n^(-1/2)
    assert errors[-1] < 0.1


def test_contrast_witness_uniform_pseudocounts_row_is_no_pricing():
    g = scfg.Grammar.from_text("S -> S S | ε")
    with pytest.raises(scfg.ScfgError):
        g.import_probabilities({"S": [0.5, 0.5]})  # the critical row: the output of no share vector
    for n in (0, 3, 20):
        trees = g.price(shares={"S": [0.6, 1.4]}).sample(n, seed=n) if n else []
        fit = estimate(g, Corpus(trees), estimator=PseudoShares(1.0))
        assert np.all(fit.shares.array > 0)
        assert L.own_rho_of_priced(fit.priced)[0] < 1.0


def test_refusals():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    with pytest.raises(scfg.InvalidArgument):
        estimate(g, [], estimator=PseudoShares(0.0))
    with pytest.raises(scfg.InvalidArgument):
        estimate(g, [], estimator=PseudoShares(1.0, base=[2.0, 0.0]))
    with pytest.raises(scfg.InvalidArgument):
        PseudoShares(1.0, inner=PseudoShares(1.0))


def test_the_limit_law_is_the_inner_estimators():
    """VI.8(b), the limit law: the shrink is O(1/n), so `√n(m̂^ps − m_true)` has VI.6's limit covariance."""
    from scfg.estimation import limit_covariance

    g = __import__("grammars").mutual()
    inst = L.thin(g, seed=2, spread=0.6, rho_max=0.7)
    p = g.price(charge=inst.gamma, shares=inst.m)
    for inner in (PlugIn(), Pooled()):
        ps = limit_covariance(p, PseudoShares(3.0, inner=inner))
        assert np.array_equal(ps.matrix, limit_covariance(p, inner).matrix)
        assert ps.estimator.startswith("pseudo-shares")
