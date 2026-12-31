"""G38 - the share estimator is a share vector at every sample size and strongly consistent.

Guarantee G38 (quoted):

    "The share estimator is a closed share vector at every sample size, priced by its mask (interior once every
    production of every visited rule is observed; boundary points are masks, and the productivity
    gate passes automatically for complete derivations), and it is strongly consistent on every reachable rule
    when the corpus is independent draws from a pricing, unweighted; on a weighted corpus the pooled and the
    plug-in estimator are consistent under the stated weight conditions (at recency weights of a fixed half-life
    neither is: a stated witness)."

(Chapter 10: VI.2 the count test, VI.3 the pooled estimator, VI.4 the plug-in; weights VI.3(d), VI.4′(e)(ii).)

The Lean (full names; `test_cited_lean_names_resolve` checks each against the tree index when it is present):
  * the plug-in: the one statement at counts (VI.4′(e)),
    PricedGrammars.Skeleton.tendsto_countSystemShares_of_tendsto_uses, with its instances
    PricedGrammars.Skeleton.ae_tendsto_plugIn_of_any_base (unweighted, almost surely) and
    PricedGrammars.Skeleton.plugIn_weighted_consistency (weighted: in probability when
    sum w^2 / (sum w)^2 -> 0, almost surely when w_i / sum_{j<n} w_j <= C/n) and
    PricedGrammars.Skeleton.plugIn_weighted_consistency_log (almost surely when
    max_{i<=n} w_i / sum_{i<=n} w_i = o(1/ln n), or on an acyclic reach when the effective sample size grows
    faster than ln n);
  * the pooled estimator: PricedGrammars.Skeleton.pooled_strong_consistency (unweighted),
    PricedGrammars.Skeleton.pooled_weighted_consistency (the same two weight conditions and modes),
    PricedGrammars.Skeleton.pooled_ae_tendsto_of_isAcyclicBelow (acyclic reach, effective sample
    size faster than ln n) and PricedGrammars.Skeleton.pooled_ae_tendsto_of_maxShare_log_sq (every
    grammar: o(1/(ln n)^2), or effective sample size faster than (ln n)^4); VI.3(d)'s cyclic witness (block
    weights, effective sample size of order (ln n)^2, no almost-sure convergence):
    PricedGrammars.PooledWitness.ae_not_tendsto_pooledEstimate_spikeBlock.

What is checked, on every shape of the battery at random charges and shares, with my own sampler and my own
formulas for the estimators (the share map at counts, the count system; `l3oracle.py`):
  * SAFE AT EVERY n (n = 1, 2, 5, 40, both estimators, also weighted with weights over 12 decades): the estimate is a
    closed share vector (rows sum to n_R, entries >= 0); its zeros are exactly the productions never seen at visited
    rules (masks); rules the corpus never reached are pruned and carry the base shares; the re-priced grammar
    (rebuilt by my own solver from its skeleton, charge and shares) is proper and subcritical;
  * the plug-in estimate equals the count-system formula, and its pricing output on every visited rule is the count
    ratio cnt(p)/cnt(R), at every charge (VI.4(a)); the pooled estimate equals VI.D5's closed form;
  * weighted counts: the formulas hold with cnt(p) = sum_i omega_i #nodes;
  * CONSISTENCY, as numerical evidence (an asymptotic statement is not provable by a finite run): along one growing
    corpus the distance to the truth, in gauge-fixed logit coordinates, stays within 4.5 predicted standard errors
    at n = 1000, 4000, 16000 (the predicted error is the delta-method one of VI.6/VI.7), an envelope that
    shrinks like n^{-1/2}; same for the pooled estimator (its covariance is larger and not predicted here: a looser
    envelope);
  * weights: fixed data-provenance weights independent of the trees (log-normal, drawn once: the largest
    weight's share is of order e^{sqrt(2 ln n)}/n, inside the plug-in's o(1/ln n)) stay consistent (the plug-in, at n up to 20000; the pooled one is
    weighted-consistent in the Lean, not run here; a diverging effective sample size alone is not enough for the
    pooled one almost surely, VI.3(d)'s cyclic witness, not run here);
    neither estimator is consistent under recency weights at a fixed half-life (VI.3(d), VI.4′(e)(ii): the witnesses on
    S -> () | (S S) at the unit charge); the pooled one is run here at half-life L = 50, and its error does not
    shrink with n (VI.3(d)'s witness at spike-block weights is not run);
  * witness VI.3(c): the per-tree average of subtree-charge ratios converges to a limit other than 2.5 (a
    simulation number, not one the book states: about 1.39 at 200000 trees), while the pooled subtree charge converges
    to Γ̄_true = 2.5.
An honest note: consistency is almost-sure convergence; the tests show the rate and the absence of bias at the
sizes run, never the limit itself.
"""

import pathlib
import re

import l3oracle as L
import lean_index
import numpy as np
import oracle as O
import pytest
from conftest_l1 import slow

import scfg

SIZES = (1, 2, 5, 40)


def _zero_set(g, cnt):
    """Productions with zero count at rules the corpus visited."""
    cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))
    return {i for i in range(len(cnt)) if cnt[i] == 0 and cR[g.prod_rule[i]] > 0}


def _check_safe(g, fit, cnt, base_m):
    m = fit.shares.array
    assert L.is_share_vector(g, m), "not a closed share vector"
    cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))
    pi = L.pindex(g)
    masked = {pi[k] for k in fit.masked}
    zeros = set(np.flatnonzero(m == 0.0))
    # every production never seen at a visited rule is a mask; nothing else visited is zero
    assert _zero_set(g, cnt) <= masked
    for i in zeros:
        assert i in masked
    for i in range(len(cnt)):
        if cnt[i] > 0:
            assert m[i] > 0
    # unvisited rules: pruned, carry the base shares
    for r in np.flatnonzero(cR == 0):
        assert g.rules[r] in fit.pruned
        ix = np.flatnonzero(g.prod_rule == r)
        assert np.allclose(m[ix], base_m[ix], atol=1e-12)
    rho, P = L.own_rho_of_priced(fit.priced)
    assert rho < 1.0 - 1e-12
    assert fit.priced.spectral_radius() < 1.0
    return P


@pytest.mark.parametrize("est_name", ["plugin", "pooled"])
@pytest.mark.parametrize("n", SIZES)
def test_share_vector_and_safe_at_every_size(grammar, n, est_name):
    g = grammar
    inst = L.thin(g, seed=n + 1)
    trees, cnt_rows, T_rows = L.draw_corpus(g, inst.P, n, 100 + n, inst.gamma)
    est = scfg.PlugIn() if est_name == "plugin" else scfg.Pooled()
    fit = scfg.estimate(g, trees, est, charge=inst.gamma)
    cnt, T = cnt_rows.sum(0), T_rows.sum(0)
    base = np.ones(len(cnt))
    P = _check_safe(g, fit, cnt, base)
    if est_name == "plugin":
        assert np.allclose(fit.shares.array, L.plugin_shares(g, inst.gamma, cnt, base), rtol=1e-9, atol=1e-12)
        # the output of the re-priced grammar on every visited rule is cnt(p)/cnt(R)
        cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))
        for j, i in enumerate(fit.kept):
            if cR[g.prod_rule[i]] > 0:
                assert P[j] == pytest.approx(cnt[i] / cR[g.prod_rule[i]], rel=1e-8, abs=1e-12)
    else:
        assert np.allclose(fit.shares.array, L.pooled_shares(g, inst.gamma, cnt, T, base), rtol=1e-9, atol=1e-12)


def test_plugin_output_is_the_frequencies_at_every_charge(grammar):
    g = grammar
    inst = L.thin(g, seed=3)
    trees, cnt_rows, _ = L.draw_corpus(g, inst.P, 60, 7, inst.gamma)
    cnt = cnt_rows.sum(0)
    cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))
    rng = np.random.default_rng(5)
    outs = []
    for k in range(3):
        gam = O.random_charge(g, rng, 1e-2, 1e2)
        fit = scfg.estimate(g, trees, charge=gam)
        _, P = L.own_rho_of_priced(fit.priced)
        outs.append(P)
        for j, i in enumerate(fit.kept):
            if cR[g.prod_rule[i]] > 0:
                assert P[j] == pytest.approx(cnt[i] / cR[g.prod_rule[i]], rel=1e-7, abs=1e-12)
    assert np.allclose(outs[0], outs[1], atol=1e-9) and np.allclose(outs[0], outs[2], atol=1e-9)


@pytest.mark.parametrize("est_name", ["plugin", "pooled"])
def test_weighted_corpus_is_safe_and_follows_weighted_counts(grammar, est_name):
    g = grammar
    inst = L.thin(g, seed=11)
    n = 30
    trees, cnt_rows, T_rows = L.draw_corpus(g, inst.P, n, 21, inst.gamma)
    rng = np.random.default_rng(4)
    omega = 10.0 ** rng.uniform(-6, 6, n)  # twelve decades of weights
    est = scfg.PlugIn() if est_name == "plugin" else scfg.Pooled()
    fit = scfg.estimate(g, scfg.Corpus(trees, omega=omega), est, charge=inst.gamma)
    cnt, T = omega @ cnt_rows, omega @ T_rows
    base = np.ones(len(cnt))
    _check_safe(g, fit, cnt, base)
    want = (L.plugin_shares(g, inst.gamma, cnt, base) if est_name == "plugin"
            else L.pooled_shares(g, inst.gamma, cnt, T, base))
    assert np.allclose(fit.shares.array, want, rtol=1e-7, atol=1e-10)


# ------------------------------------------------------------------------------------------ consistency
NS = (1000, 4000, 16000)


def _u_err(g, fit, m_true):
    return L.u_of_m(g, fit.shares.array) - L.u_of_m(g, m_true)



def test_consistency_along_a_growing_corpus(grammar):
    g = grammar
    if not len(L.free_productions(g)):
        pytest.skip("every rule has one production: nothing to estimate")
    inst = L.thin(g, seed=5)
    S, _ = L.sigma_plugin_u(g, inst.gamma, inst.m)
    tr = float(np.trace(S))
    trees, _, _ = L.draw_corpus(g, inst.P, NS[-1], 1, inst.gamma)
    pl, po = [], []
    for n in NS:
        f1 = scfg.estimate(g, trees[:n], charge=inst.gamma)
        f2 = scfg.estimate(g, trees[:n], scfg.Pooled(), charge=inst.gamma)
        for f in (f1, f2):
            assert not f.masked, "a production of a strictly positive law went unseen at this size"
        pl.append(np.linalg.norm(_u_err(g, f1, inst.m)))
        po.append(np.linalg.norm(_u_err(g, f2, inst.m)))
    for n, e in zip(NS, pl):
        assert e <= 4.5 * np.sqrt(tr / n), (n, e, np.sqrt(tr / n))
    for n, e in zip(NS, po):
        assert e <= 12.0 * np.sqrt(tr / n), (n, e, np.sqrt(tr / n))


def test_weights_independent_of_trees_stay_consistent():
    g = scfg.Grammar.from_text("S -> ε | S S")
    m_star = np.array([0.56, 1.44])
    p = g.price(shares=m_star)
    P = p.probabilities.array
    assert pytest.approx([0.7, 0.3], abs=1e-12) == P
    n = 20000
    trees, cnt, _ = L.draw_corpus(g, P, n, 3, np.ones(2))
    rng = np.random.default_rng(8)
    omega = np.exp(rng.normal(0, 1, n))  # fixed weights, independent of the trees; ESS ~ n e^{-1}
    errs = []
    for k in (1000, 4000, 20000):
        fit = scfg.estimate(g, scfg.Corpus(trees[:k], omega=omega[:k]))
        errs.append(abs(fit.shares.array[0] - 0.56))
    assert errs[-1] < 0.025 and errs[-1] < max(errs[0], 0.01) + 1e-9, errs


@slow
def test_recency_weights_are_not_consistent():
    """The POOLED estimator (`scfg.Pooled()`, the one the guarantee's witness clause names) under recency weights
    omega_i = 2^{-(n-i)/L} at a fixed half-life: the effective sample size is bounded, so the error does not shrink with n.
    That it is not consistent is VI.3(d)'s witness at recency weights; VI.4′(e)(ii) has the same for the plug-in. Another
    witness of VI.3(d) (`PooledWitness.ae_not_tendsto_pooledEstimate_spikeBlock`) uses spike-BLOCK weights whose effective
    sample size diverges like (ln n)^2 and still has no almost-sure convergence; that one is not run here."""
    g = scfg.Grammar.from_text("S -> ε | S S")
    m_star = np.array([0.56, 1.44])
    P = np.array([0.7, 0.3])
    L50 = 50.0

    def rms(n, reps, plain):
        errs = []
        for r in range(reps):
            trees, _, _ = L.draw_corpus(g, P, n, 1000 * n + r, np.ones(2))
            if plain:
                fit = scfg.estimate(g, trees)
            else:
                om = 2.0 ** (-(n - 1 - np.arange(n)) / L50)
                fit = scfg.estimate(g, scfg.Corpus(trees, omega=om), scfg.Pooled())
            errs.append(fit.shares.array[0] - m_star[0])
        return float(np.sqrt(np.mean(np.square(errs))))

    r1, r2 = rms(1000, 60, False), rms(8000, 60, False)
    assert 0.6 < r2 / r1 < 1.6, (r1, r2)  # no decay with n
    assert r2 > 0.03  # bounded effective sample size (~144 draws): a standard error far from zero
    u1, u2 = rms(1000, 60, True), rms(8000, 60, True)
    assert u2 / u1 < 0.55, (u1, u2)  # the unweighted contrast: shrinks like 1/sqrt(n)


@slow
def test_pooling_matters_witness():
    """VI.3(c): on S -> () | (S S) at m_true = (0.56, 1.44), the per-tree average of subtree-charge ratios converges to a
    limit other than Γ̄_true = 2.5 (about 1.39 by simulation), while the pooled subtree charge converges to 2.5."""
    g = scfg.Grammar.from_text("S -> ε | S S")
    P = np.array([0.7, 0.3])
    trees, cnt, T = L.draw_corpus(g, P, 200000, 17, np.ones(2))
    per_tree = np.mean(T[:, 0] / cnt.sum(axis=1))  # per tree: charge pooled over its S-nodes / number of S-nodes
    pooled = T[:, 0].sum() / cnt.sum()
    assert pooled == pytest.approx(2.5, rel=0.02)
    assert 1.30 < per_tree < 1.50, per_tree
    # and the library's pooled estimator is the pooled one: its shares reproduce m_true = (0.56, 1.44)
    fit = scfg.estimate(g, trees[:50000], scfg.Pooled())
    assert fit.shares.array == pytest.approx([0.56, 1.44], abs=0.03)


# ------------------------------------------------------------------------------------------ the Lean cited


def test_cited_lean_names_resolve():
    """Every full Lean name cited by this file and by the estimation modules names a shipped declaration."""
    index = lean_index.tree_index()
    if index is None:
        pytest.skip(lean_index.SKIP_REASON)

    names = {line.split("\t")[1] for line in index.read_text(encoding="utf-8").splitlines() if line.count("\t") >= 2}
    names |= lean_index.book_declarations(index.parent.parent / "Book")  # the statement layer's theorems
    root = pathlib.Path(scfg.__file__).resolve().parent / "estimation"
    sources = [pathlib.Path(__file__)] + sorted(root.glob("*.py"))
    cited = set()
    for src in sources:
        text = src.read_text(encoding="utf-8")
        cited |= set(re.findall(r"PricedGrammars(?:\.[A-Za-z_][A-Za-z0-9_']*)+", text))
    assert cited, "no Lean name cited"
    assert not (cited - names), sorted(cited - names)
