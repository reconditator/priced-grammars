"""G87 - a prior read as counts: the MAP estimate.

Guarantee G87 (quoted):

    "A prior read as counts: a prior of a given strength, taken as that many derivations' worth of a base pricing's
    expected production uses and added to the corpus counts, conserves flow; the estimate it gives is a strictly
    positive share vector at every strength and every corpus — the unique maximiser over share vectors of the
    likelihood of the augmented counts, which no proper law exceeds — with the base's output at the rules the data
    never visit, and it tends to the base as the strength grows; at every fixed strength it is strongly consistent
    under independent unweighted draws from a pricing."

(VI.30: U0(p) = v0_s(R) P0(p|R); cnt+ = cnt + omega0 U0; m+ = share map at the count system of cnt+; the output is
P(p|R) = (cnt(p) + omega0 U0(p)) / (cnt(R) + omega0 v0_s(R)).)

Checked on every battery shape for a base pricing and a corpus from a DIFFERENT law (so the prior and the data
disagree), corpus sizes 0, 1, 5, 60 (also weighted), strengths 1e-3, 0.1, 1, 10, 1e4, with my own expected uses, count
system and share map:
  * FLOW (a): U0 and cnt+ conserve flow with root mass (sum omega_i + omega0) 𝟙_s (my residual), and the estimate's
    law has expected uses cnt+ / (sum omega + omega0) (my visits);
  * STRICTLY POSITIVE at every strength and corpus: no mask, no pruned rule, a share vector, safe; shares equal my share
    map at cnt+; the empty corpus returns the base's shares exactly;
  * OUTPUT (b): P(p|R) = (cnt(p) + omega0 U0(p)) / (cnt(R) + omega0 v0_s(R)) at every production, in particular the base's
    output exactly at the rules the corpus never visits;
  * OPTIMALITY (c): the augmented log-likelihood l+(m) = sum cnt+(p) ln P_m(p|R) at the estimate is at least its value at
    each of 60 random share vectors around it (relative logit moves from 1e-3 to 1), strictly above at every other one,
    and no proper assignment of rows exceeds it (the maximum over rows is at the count ratios, which are the estimate's
    output);
  * THE ENDS (d): the shares move continuously with the strength (a change of 1e-6 relative moves them by < 1e-4), the
    error to the base's shares falls like 1/omega0 as the strength grows (1e2 -> 1e6), and as omega0 -> 0 the output at
    visited rules tends to the corpus frequencies (1e-9: within 1e-6);
  * CONSISTENCY (e), as numerical evidence (an almost-sure limit is not provable by a finite run; VI.30(e), PricedGrammars.Book.ChapterVI.ae_tendsto_mapEstimate): at
    fixed strengths 1 and 50, along one growing corpus of independent unweighted draws from a pricing (1000, 4000,
    16000), the error of the estimate's gauge-fixed log-shares to the true ones is at every size within the plug-in's own
    scale (6 sqrt(tr Σ / n), Σ my asymptotic covariance) plus the prior's pull (4 omega0 sqrt(#productions) / n), a bound
    that falls with n;
  * WITNESS: on S -> (S S) | () with the base of output rows (1/3, 2/3) (shares (14/9, 4/9) at the unit charge, U0 = (1, 2)),
    the corpus of the one derivation S -> () at omega0 = 1 gives cnt+ = (1, 3), output (1/4, 3/4), expected size 2 and
    shares (5/4, 3/4); one pseudo-count per production fills the critical row (1/2, 1/2), which no share vector prices
    and IMPORT refuses.
"""

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import Derivation

STRENGTHS = (1e-3, 0.1, 1.0, 10.0, 1e4)


def setup(g, seed, n, weighted=False):
    base = L.thin(g, seed=seed + 1, rho_max=0.85)
    other = L.thin(g, seed=seed + 40, spread=1.5, rho_max=0.8, lo=0.3, hi=3.0)
    trees, cnt_rows, _ = L.draw_corpus(g, other.P, n, 70 + seed, base.gamma) if n else ([], np.zeros((0, len(g.productions))), None)
    om = None
    if weighted and n:
        om = np.exp(np.random.default_rng(seed).normal(0, 0.8, n))
    cnt = (om @ cnt_rows) if om is not None else cnt_rows.sum(0) if n else np.zeros(len(g.productions))
    mass = float(om.sum()) if om is not None else float(n)
    corpus = scfg.Corpus(trees, omega=om) if n else scfg.Corpus([])
    return base, cnt, mass, corpus


@pytest.mark.parametrize("n", [0, 1, 5, 60])
@pytest.mark.parametrize("seed", range(2))
def test_map_estimate_is_the_strictly_positive_count_system_reading(grammar, n, seed):
    g = grammar
    base, cnt, mass, corpus = setup(g, seed, n, weighted=bool(seed))
    p0 = base.priced()
    U0 = L.uses(g, base.P)
    v0 = L.visits(g, base.P)
    for w0 in STRENGTHS:
        est = scfg.estimate(p0, corpus, scfg.WithPrior(w0, base=p0))
        plus = cnt + w0 * U0
        # (a) pseudo-counts conserve flow; the augmented counts conserve flow with root mass mass + w0
        assert np.max(np.abs(L.flow_residual(g, U0))) < 1e-8
        assert np.max(np.abs(L.flow_residual(g, plus / (mass + w0)))) < 1e-7
        assert np.all(plus > 0)
        # strictly positive: no mask, no pruned rule, a share vector, safe
        assert est.masked == () and est.pruned == ()
        m = est.shares.array
        assert np.all(m > 0) and L.is_share_vector(g, m)
        assert est.priced.grammar is g or len(est.priced.grammar.productions) == len(g.productions)
        margin, resid = L.own_certificate(est.priced)
        assert margin > 0 and resid < 1e-8
        # the share map at the augmented counts
        assert np.allclose(m, L.plugin_shares(g, base.gamma, plus, base.m), rtol=1e-7, atol=1e-12)
        # (b) the output: corpus counts plus w0 base visits of each rule, each carrying the base's row
        P = est.priced.probabilities.array
        cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))
        want = (cnt + w0 * U0) / (cR + w0 * v0)[g.prod_rule]
        assert np.allclose(P, want, rtol=1e-7)
        for r in np.flatnonzero(cR == 0):
            ix = L.rows_of(g)[r]
            assert np.allclose(P[ix], base.P[ix], rtol=1e-8)  # unvisited: the base's output exactly
        # the law's expected uses are cnt+ / (mass + w0)
        assert np.allclose(L.uses(g, P), plus / (mass + w0), rtol=1e-6)
    if n == 0:
        est = scfg.estimate(p0, corpus, scfg.WithPrior(2.5, base=p0))
        assert np.allclose(est.shares.array, base.m, rtol=1e-9)  # the empty corpus gives the base


@pytest.mark.parametrize("seed", range(2))
def test_default_base_is_the_pricing_estimated_on(grammar, seed):
    g = grammar
    base, cnt, mass, corpus = setup(g, seed, 20)
    p0 = base.priced()
    a = scfg.estimate(p0, corpus, scfg.WithPrior(3.0))
    b = scfg.estimate(p0, corpus, scfg.WithPrior(3.0, base=p0))
    assert np.allclose(a.shares.array, b.shares.array, rtol=1e-12)
    c = scfg.estimate(g, corpus, scfg.WithPrior(3.0), charge=base.gamma)  # the grammar form: equal shares as the base
    eq = g.price(charge=base.gamma)
    d = scfg.estimate(eq, corpus, scfg.WithPrior(3.0, base=eq))
    assert np.allclose(c.shares.array, d.shares.array, rtol=1e-12)


def aug_loglik(g, gamma, m, plus):
    gbar = L.robust_solve(g, gamma, m)
    P, _ = O.output(g, gamma, m, gbar)
    return float(plus @ np.log(P))


@pytest.mark.parametrize("seed", range(2))
def test_the_map_estimate_is_the_unique_maximiser(grammar, seed):
    g = grammar
    base, cnt, mass, corpus = setup(g, seed, 15)
    p0 = base.priced()
    U0 = L.uses(g, base.P)
    rng = np.random.default_rng(seed)
    for w0 in (0.5, 5.0):
        est = scfg.estimate(p0, corpus, scfg.WithPrior(w0, base=p0))
        m = est.shares.array
        plus = cnt + w0 * U0
        best = aug_loglik(g, base.gamma, m, plus)
        eta = np.log(m / g.n[g.prod_rule])
        for k in range(60):
            scale = 10.0 ** rng.uniform(-3, 0)
            e2 = eta + rng.normal(0, scale, len(eta))
            m2 = np.empty(len(eta))
            for r, ix in enumerate(L.rows_of(g)):
                z = np.exp(e2[ix] - e2[ix].max())
                m2[ix] = g.n[r] * z / z.sum()
            if np.max(np.abs(m2 - m)) < 1e-12:
                continue
            assert aug_loglik(g, base.gamma, m2, plus) < best + 1e-10
        # no proper assignment of rows exceeds the count ratios, which are the estimate's output (Gibbs)
        P = est.priced.probabilities.array
        cR = np.bincount(g.prod_rule, plus, minlength=len(g.n))[g.prod_rule]
        assert np.allclose(P, plus / cR, rtol=1e-7)
        for k in range(20):
            Q = np.exp(rng.normal(0, 1, len(P)))
            Q /= np.bincount(g.prod_rule, Q)[g.prod_rule]
            assert float(plus @ np.log(Q)) <= float(plus @ np.log(P)) + 1e-9


@pytest.mark.parametrize("seed", range(2))
def test_ends_of_the_strength(grammar, seed):
    g = grammar
    base, cnt, mass, corpus = setup(g, seed, 25)
    p0 = base.priced()
    def est(w0):
        return scfg.estimate(p0, corpus, scfg.WithPrior(w0, base=p0))
    a, b = est(2.0).shares.array, est(2.0 * (1 + 1e-6)).shares.array
    assert np.max(np.abs(a - b)) < 1e-4  # continuity
    errs = [np.max(np.abs(est(w).shares.array - base.m)) for w in (1e2, 1e4, 1e6)]
    assert errs[0] > errs[1] > errs[2] or errs[0] < 1e-9
    assert errs[2] < 1e-3 * max(errs[0], 1e-9) + 1e-9 or errs[2] < 1e-5
    # omega0 -> 0: the output at the visited rules is the corpus frequencies (the plug-in's)
    low = est(1e-9)
    cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))
    P = low.priced.probabilities.array
    for i in range(len(cnt)):
        if cR[g.prod_rule[i]] > 0:
            assert P[i] == pytest.approx(cnt[i] / cR[g.prod_rule[i]], abs=1e-6)


def test_witness_conserving_pseudo_counts_against_per_rule_ones():
    g = scfg.Grammar.from_text("S -> S S | ε")
    base = g.import_probabilities({"S": [1 / 3, 2 / 3]})
    assert base.shares.array == pytest.approx([14 / 9, 4 / 9])  # at the unit charge
    U0 = L.uses(g, np.array([1 / 3, 2 / 3]))
    assert pytest.approx([1.0, 2.0]) == U0
    corpus = scfg.Corpus([Derivation(g.production("S", 1))])  # the one derivation S -> ()
    est = scfg.estimate(base, corpus, scfg.WithPrior(1.0, base=base))
    plus = np.array([0.0, 1.0]) + 1.0 * U0
    assert plus == pytest.approx([1.0, 3.0]) and L.flow_residual(g, plus / 2) == pytest.approx([0.0], abs=1e-12)
    assert est.priced.probabilities.array == pytest.approx([0.25, 0.75])
    assert est.priced.expected_size() == pytest.approx(2.0)
    assert est.shares.array == pytest.approx([5 / 4, 3 / 4])
    # one pseudo-count per production with no data fills the critical row (1/2, 1/2): no share vector prices it
    row = np.array([0.0, 0.0]) + 1.0
    row /= row.sum()
    assert O.rho(O.mean_matrix(g, row)) == pytest.approx(1.0)
    with pytest.raises(scfg.Refused):
        g.import_probabilities({"S": list(row)})


@pytest.mark.parametrize("bad", [0.0, -1.0, float("inf"), float("nan")])
def test_strength_must_be_positive_and_finite(bad):
    g = scfg.Grammar.from_text("S -> S S | ε")
    with pytest.raises(scfg.InvalidArgument):
        scfg.estimate(g, scfg.Corpus([Derivation(g.production("S", 1))]), scfg.WithPrior(bad))


NS = (1000, 4000, 16000)


@pytest.mark.parametrize("w0", [1.0, 50.0])
def test_consistency_at_a_fixed_strength(grammar, w0):
    """VI.4′(e): at a fixed strength the prior estimate tends to the true shares under unweighted draws from a pricing
    (finite-sample evidence: along a growing corpus the error sits within a bound of order sqrt(1/n) + omega0/n)."""
    g = grammar
    if not len(L.free_productions(g)):
        pytest.skip("every rule has one production: nothing to estimate")
    truth = L.thin(g, seed=5)
    base = L.thin(g, seed=41, spread=1.5, rho_max=0.8, lo=0.3, hi=3.0)
    p0 = scfg.Grammar.price(g, charge=truth.gamma, shares=base.m)          # a different law, at the truth's charge
    S, _ = L.sigma_plugin_u(g, truth.gamma, truth.m)
    tr = float(np.trace(S))
    trees, _, _ = L.draw_corpus(g, truth.P, NS[-1], 3, truth.gamma)
    for n in NS:
        est = scfg.estimate(p0, scfg.Corpus(trees[:n]), scfg.WithPrior(w0, base=p0))
        err = np.linalg.norm(L.u_of_m(g, est.shares.array) - L.u_of_m(g, truth.m))
        assert err <= 6.0 * np.sqrt(tr / n) + 4.0 * w0 * np.sqrt(len(g.productions)) / n, (n, err)
