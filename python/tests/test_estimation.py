"""ESTIMATE: counts, plug-in, pooled, prior as counts, masks, EM in shares.

Oracles: hand-computed counts and pooled charges; IMPORT (an independent route to the chart
inverse); Monte Carlo corpora for consistency; the witnesses (VI.30, VI.9(b)); explicit
finite observation sets, with the E-step written out in the test, for EM.
"""

import importlib
import itertools
import math
import pickle

import numpy as np
import pytest
from measure_oracle import random_shares

import scfg
from grammars import BATTERY, branching, chain, costs, mutual
from scfg import Corpus, Derivation, Grammar, InvalidArgument, PlugIn, Pooled, ShareEstimator, UnitCharge, WithPrior
from scfg.estimation import complete_counts, count_system, counts, em, em_round


def draw(p, n, seed=0):
    return p.sample(n, seed=seed)


def leaf(g, rule, i):
    return Derivation(g.production(rule, i))


# -- counts and pooled subtree charge (VI.D1, VI.D2) ---------------------------------------------------


def test_counts_and_pooled_charge_by_hand():
    g = Grammar.from_text('S -> S S | "a" [cost=1]')           # step charge: S→SS costs 1, S→a costs 2
    a, ss = g.production("S", 1), g.production("S", 0)
    t1 = Derivation(a)                                          # one node, charge 2
    t2 = Derivation(ss, (Derivation(a), Derivation(ss, (Derivation(a), Derivation(a)))))
    c = counts(g, Corpus([t1, t2], omega=[1.0, 3.0]), charge=g.price().charge.array)
    assert c.array.tolist() == [3 * 2, 1 + 3 * 3]               # cnt(S→SS) = 3·2, cnt(S→a) = 1 + 3·3
    assert c.total_weight == 4.0
    assert c.rule["S"] == 16.0 and c.visited().all()
    # Γ^Σ(S) = 1·[2] + 3·[ whole tree: 1+2+(1+2+2) = 8; inner SS: 5; three leaves: 2·3 ]  = 2 + 3(8 + 5 + 6)
    assert c.subtree_charge[0] == pytest.approx(2 + 3 * 19)
    assert c.production[("S", 1)] == 10.0


def test_corpus_validation():
    g = branching()
    d = leaf(g, "S", 1)
    with pytest.raises(InvalidArgument):
        Corpus([d], omega=[0.0])
    with pytest.raises(InvalidArgument):
        Corpus([d], omega=[1.0, 1.0])
    with pytest.raises(InvalidArgument):
        Corpus(["not a derivation"])
    other = Grammar.from_text('S -> S S | "a" | "b"')
    with pytest.raises(InvalidArgument, match="has no production"):
        counts(g, [leaf(other, "S", 2)])
    h = Grammar.from_text('T -> "x"\nS -> T', start="S")
    with pytest.raises(InvalidArgument, match="start"):
        counts(h, [Derivation(h.production("T", 0))])


def test_counts_handle_derivations_deeper_than_the_recursion_limit():
    g = Grammar.from_text('S -> "a" S | "b"')
    d = Derivation(g.production("S", 1))
    for _ in range(5000):
        d = Derivation(g.production("S", 0), (d,))
    c = counts(g, [d], charge=g.price().charge.array)
    assert c.array.tolist() == [5000, 1]
    assert c.subtree_charge[0] == 5001 * 5002 / 2                  # unit-cost nodes: Σ of suffix sizes


# -- the plug-in estimator (VI.4, G38, G42) -----------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
@pytest.mark.parametrize("charge", [None, UnitCharge()])
def test_plugin_reproduces_the_count_frequencies_at_every_charge(make, charge):
    g = make()
    corpus = draw(g.price(charge=charge, shares=random_shares(g, 3)), 300, seed=5)
    fit = scfg.estimate(g, corpus, charge=charge)
    c = counts(g, corpus)
    visited = c.visited()
    pg = fit.priced.grammar
    # on every visited rule the pricing output is cnt(p)/cnt(R) (VI.4(a)), for the observed productions
    for j, p in enumerate(pg.productions):
        k = fit.kept[j]                                         # its position in the original skeleton
        assert fit.priced.probabilities[p.key] == pytest.approx(c.array[k] / c.rule[g.productions[k].rule])
    assert np.allclose(np.bincount(g.prod_rule, fit.shares.array), g.n)            # a closed share vector
    assert fit.priced.spectral_radius() < 1
    assert not np.any(c.array[[g.production_positions[k] for k in fit.masked]] > 0)  # only unseen are masked
    assert visited[g.start_index]


@pytest.mark.parametrize("make", [mutual, chain, costs])
def test_plugin_equals_the_import_door_and_the_count_system(make):
    g = make()
    corpus = draw(g.price(shares=random_shares(g, 4)), 400, seed=1)
    c = counts(g, corpus)
    if np.any(c.array == 0):
        pytest.skip("this sample leaves a production unseen; see the mask test")
    freq = c.array / c.rule.array[g.prod_rule]
    imported = g.import_probabilities(freq)                    # the chart's read-off by the other route
    fit = scfg.estimate(g, corpus)
    assert np.allclose(fit.priced.shares.array, imported.shares.array, rtol=1e-10)
    assert np.allclose(fit.priced.solved_charge.array, count_system(g, fit.priced.charge.array, c.array), rtol=1e-10)


def test_plugin_is_the_maximum_likelihood_shares_on_a_corpus():
    g = Grammar.from_text('S -> S S | "a"')                    # the likelihood of a corpus at share vectors
    corpus = draw(g.price(shares={"S": [0.6, 1.4]}), 200, seed=2)
    c = counts(g, corpus).array
    fit = scfg.estimate(g, corpus).priced
    def loglik(p):
        return float(np.sum(c * np.log(p.probabilities.array)))
    for t in (-0.2, -0.05, 0.05, 0.2):
        m = fit.shares.array + np.array([t, -t])
        assert loglik(g.price(shares=m)) <= loglik(fit) + 1e-9


def test_unseen_productions_are_masks_and_unvisited_rules_are_pruned():
    g = Grammar.from_text('S -> A | B | S S\nA -> "x" | "y"\nB -> "z"')
    s, a_x = g.production("S", 0), g.production("A", 0)
    corpus = [Derivation(s, (Derivation(a_x),)), Derivation(s, (Derivation(a_x),)),
              Derivation(s, (Derivation(g.production("A", 1)),))]
    fit = scfg.estimate(g, corpus)
    assert fit.masked == (("S", 1), ("S", 2))                  # B and S S were never used
    assert fit.pruned == ("B",)                                # B is orphaned by the mask
    assert fit.priced.grammar.rules == ("S", "A")
    assert fit.priced.probabilities[("S", 0)] == pytest.approx(1.0)
    assert fit.priced.probabilities[("A", 0)] == pytest.approx(2 / 3)
    assert np.array_equal(fit.kept, [0, 3, 4])
    assert fit.shares[("S", 0)] == pytest.approx(3.0) and fit.shares[("S", 1)] == 0.0   # closed: n_R on the survivor
    assert fit.priced.shares[("S", 0)] == pytest.approx(1.0)                           # k_R = 1 on the mask
    assert fit.priced.spectral_radius() < 1


def test_empty_corpus_returns_the_base_pricing():
    g = mutual()
    base = g.price(shares=random_shares(g, 2))
    for est in (PlugIn(), Pooled(), WithPrior(2.0)):
        fit = scfg.estimate(base, [], est)
        assert np.allclose(fit.priced.shares.array, base.shares.array)
        assert fit.masked == () and fit.pruned == ()


def test_estimate_front_accepts_a_pricing_or_a_grammar_and_refuses_both_charges():
    g = mutual()
    base = g.price(UnitCharge())
    corpus = draw(base, 50, seed=3)
    a = scfg.estimate(base, corpus).priced
    b = scfg.estimate(g, corpus, charge=UnitCharge()).priced
    assert np.allclose(a.shares.array, b.shares.array)
    with pytest.raises(InvalidArgument):
        scfg.estimate(base, corpus, charge=UnitCharge())


class Frequencies(ShareEstimator):
    """A caller's own estimator: equal shares on seen productions (a closed vector with masks)."""

    def shares(self, base, corpus):
        c = counts(base.grammar, corpus).array
        g = base.grammar
        seen = (c > 0).astype(float)
        return seen * g.n[g.prod_rule] / np.bincount(g.prod_rule, seen)[g.prod_rule]


def test_a_callers_estimator_meets_the_interface():
    g = Grammar.from_text('S -> "a" S | "b" | "c"')
    corpus = [Derivation(g.production("S", 1)), Derivation(g.production("S", 0), (Derivation(g.production("S", 1)),))]
    fit = scfg.estimate(g, corpus, Frequencies())
    assert fit.masked == (("S", 2),) and fit.priced.shares.array.tolist() == [1.0, 1.0]


# -- consistency by Monte Carlo (G38, G39, G87, VI.3(b), VI.4(c),(e)) ----------------------------------


def _fit_by(kind, start, corpus):
    """The estimate of `kind` on `corpus`, every one from the base `start` (not the truth): the Lean claims the
    limit for every base `m⁰` (VI.4′(e))."""
    if kind == "plugin":
        return scfg.estimate(start, corpus, PlugIn())
    if kind == "pooled":
        return scfg.estimate(start, corpus, Pooled())
    if kind == "prior":  # the MAP at a fixed strength, the prior's base `start` (VI.4′(e))
        return scfg.estimate(start, corpus, WithPrior(1.0))
    if kind == "em":  # one EM round on complete counts, fed the shares of `start` (VI.9(e)(i), VI.4′(e)(i))
        return em_round(start, complete_counts(corpus)(start))
    if kind == "weighted":  # the plug-in on a fixed weight sequence independent of the trees (VI.4′(e)(ii))
        return scfg.estimate(start, Corpus(corpus, omega=[1.0 + (i % 3) for i in range(len(corpus))]), PlugIn())
    raise AssertionError(kind)


@pytest.mark.parametrize("kind", ["plugin", "pooled", "prior", "em", "weighted"])
@pytest.mark.parametrize("make", [branching, mutual, chain])
def test_estimators_are_consistent_on_independent_draws(make, kind):
    """Numerical evidence for the almost-sure limits (a finite run shows no limit): the plug-in, the MAP at a fixed
    strength and one EM round on complete counts (instances of VI.4′(e)), the plug-in on a weighted corpus whose
    weights `1 + (i mod 3)` meet both of VI.3(d)'s conditions, and the pooled estimator (VI.3(b))."""
    g = make()
    truth = g.price(shares=random_shares(g, 7))
    start = g.price(shares=random_shares(g, 3))
    fit = _fit_by(kind, start, draw(truth, 20000, seed=11))
    assert fit.masked == () and fit.priced.grammar == g
    assert np.allclose(fit.priced.probabilities.array, truth.probabilities.array, atol=0.02)
    assert np.allclose(fit.priced.shares.array, truth.shares.array, rtol=0.1, atol=0.03)


def test_pooled_matches_its_formula_and_beats_the_per_tree_average():
    g = Grammar.from_text('S -> S S | "a"')
    corpus = draw(g.price(UnitCharge(), shares={"S": [1.44, 0.56]}), 300, seed=4)
    unit = UnitCharge()
    base = g.price(unit)
    fit = Pooled().shares(base, Corpus(corpus))
    c = counts(g, corpus, base.charge.array)
    gbar_hat = c.subtree_charge[0] / c.rule["S"]                  # pooled: total subtree charge / number of S-nodes
    gbar_prod_hat = np.array([1 + 2 * gbar_hat, 1.0])
    expected = 2 * c.array * gbar_prod_hat / (c.array * gbar_prod_hat).sum()
    assert np.allclose(fit, expected)
    # the pooled Γ̂ over nodes is not the mean of per-tree ratios (VI.3(c): that average is inconsistent)
    per_tree = np.mean([counts(g, [d], base.charge.array).subtree_charge[0] / counts(g, [d]).rule["S"] for d in corpus])
    assert abs(per_tree - gbar_hat) > 1e-3


def test_pooled_is_safe_at_every_size():
    g = mutual()
    for n in (1, 2, 5):
        fit = scfg.estimate(g, draw(g.price(), n, seed=n), Pooled())
        assert fit.priced.spectral_radius() < 1 and fit.priced.certificate().supersolution


# -- a prior read as counts (G87, VI.30) ---------------------------------------------------------------


def critical_witness():
    g = Grammar.from_text('S -> S S | "a"')
    base = g.import_probabilities({"S": [1 / 3, 2 / 3]}, charge=UnitCharge())
    return g, base, [Derivation(g.production("S", 1))]


def test_vi30_witness():
    g, base, corpus = critical_witness()
    assert base.shares.array == pytest.approx([14 / 9, 4 / 9])
    fit = scfg.estimate(base, corpus, WithPrior(1.0, base)).priced
    assert fit.shares.array == pytest.approx([5 / 4, 3 / 4])               # the value of VI.30's witness
    assert fit.probabilities.array == pytest.approx([1 / 4, 3 / 4])
    assert fit.expected_size() == pytest.approx(2.0)


@pytest.mark.parametrize("make", [mutual, chain, costs, branching])
def test_prior_output_formula_and_limits(make):
    g = make()
    base = g.price(shares=random_shares(g, 5))
    corpus = draw(g.price(shares=random_shares(g, 6)), 60, seed=2)
    c = counts(g, corpus)
    U = scfg.measure.production_visits(base).array
    v0 = scfg.measure.visits(base).array
    for omega in (0.5, 5.0, 100.0):
        fit = scfg.estimate(base, corpus, WithPrior(omega, base))
        assert fit.masked == () and np.all(fit.priced.shares.array > 0)       # strictly positive at every strength
        # VI.30(b): P = (cnt + ω t^0_s) / (cnt(R) + ω v⁰(R))
        denom = c.rule.array[g.prod_rule] + omega * v0[g.prod_rule]
        assert np.allclose(fit.priced.probabilities.array, (c.array + omega * U) / denom, rtol=1e-8)
    heavy = scfg.estimate(base, corpus, WithPrior(1e9, base)).priced
    assert np.allclose(heavy.shares.array, base.shares.array, rtol=1e-6)         # ω → ∞: the base
    empty = scfg.estimate(base, [], WithPrior(3.0, base)).priced
    assert np.allclose(empty.shares.array, base.shares.array, rtol=1e-10)
    light = scfg.estimate(base, corpus, WithPrior(1e-9, base)).priced
    freq = c.array / c.rule.array[g.prod_rule]
    seen = c.rule.array[g.prod_rule] > 0
    assert np.allclose(light.probabilities.array[seen], freq[seen], atol=1e-6)    # ω → 0: the corpus frequencies


def test_prior_is_the_unique_maximiser_of_the_augmented_likelihood():
    g = branching()
    base = g.price(shares={"S": [0.7, 1.3]})
    corpus = draw(g.price(shares={"S": [1.1, 0.9]}), 40, seed=1)
    omega = 7.0
    aug = counts(g, corpus).array + omega * scfg.measure.production_visits(base).array
    fit = scfg.estimate(base, corpus, WithPrior(omega, base)).priced
    def ll(p):
        return float(np.sum(aug * np.log(p.probabilities.array)))
    for t in (-0.1, -0.01, 0.01, 0.1):
        assert ll(g.price(shares=fit.shares.array + np.array([t, -t]))) < ll(fit)


def test_prior_arguments_and_the_per_rule_pseudo_count_trap():
    g, base, corpus = critical_witness()
    for bad in (0.0, -1.0, math.inf, math.nan):
        with pytest.raises(InvalidArgument):
            WithPrior(bad)
    # one pseudo-count per production (not flow-conserving) would be the critical row (1/2, 1/2) -> refused by the count system
    with pytest.raises(scfg.Refused, match="no root mass"):
        count_system(g, np.ones(2), np.array([1.0, 1.0]))
    with pytest.raises(InvalidArgument):
        scfg.estimate(base, corpus, WithPrior(1.0, base.recharge({("S", 1): 0.5})))


# -- EM in shares (G86) --------------------------------------------------------------------------------


def test_one_round_on_complete_derivations_is_the_plugin_estimate():
    g = mutual()
    base = g.price(shares=random_shares(g, 2))
    corpus = Corpus(draw(base, 100, seed=8), omega=np.linspace(1, 2, 100))
    plug = scfg.estimate(base, corpus)
    one = em_round(g.price(), complete_counts(corpus)(g.price()))
    assert np.allclose(one.shares.array, plug.shares.array)
    run = em(g.price(), complete_counts(corpus), 3)
    assert np.allclose(run.priced.shares.array, plug.priced.shares.array)       # the later rounds do not move


def test_g86_witness_one_node_derivation_masks_the_stay():
    g = Grammar.from_text('S -> S S | "a"')
    p0 = g.price(UnitCharge(), {"S": [5 / 4, 3 / 4]})
    assert p0.solved_charge["S"] == pytest.approx(2.0)
    corpus = [leaf(g, "S", 1)]
    step = em_round(p0, complete_counts(corpus)(p0))
    assert step.shares.array.tolist() == [0.0, 2.0]                             # m⁺ = (0, 2): a mask
    assert step.masked == (("S", 0),) and step.priced.spectral_radius() == 0.0
    # the fit (probability of what was seen) rises from 3/4 to 1
    assert p0.probabilities[("S", 1)] == pytest.approx(3 / 4)
    assert step.priced.probabilities.array.tolist() == [1.0]


def yield_derivations(g, word):
    """Every derivation of S -> S S | a | b with the given yield (the finite observation set O of a string)."""
    ss, a, b = g.production("S", 0), g.production("S", 1), g.production("S", 2)
    if len(word) == 1:
        return [Derivation(a if word == "a" else b)]
    return [Derivation(ss, (l, r)) for i in range(1, len(word))
            for l in yield_derivations(g, word[:i]) for r in yield_derivations(g, word[i:])]


def posterior_counts(observations):
    """The E-step for explicit finite observation sets, written out: posterior ∝ P(τ) within each set."""

    def expected(priced):
        g = priced.grammar
        N = np.zeros(len(g.productions))
        for derivations in observations:
            logs = np.array([sum(math.log(priced.probabilities[n.production.key]) for n in d.nodes()) for d in derivations])
            post = np.exp(logs - logs.max())
            post /= post.sum()
            for d, w in zip(derivations, post):
                for node in d.nodes():
                    N[g.production_positions[node.production.key]] += w
        return N

    return expected


def fit_of(priced, observations):
    """The likelihood of the observations: the product over sets of the total probability of the set."""
    total = 1.0
    for derivations in observations:
        total *= sum(math.prod(priced.probabilities[n.production.key] for n in d.nodes()) for d in derivations)
    return total


def test_em_rounds_finish_and_the_fit_never_falls():
    g = Grammar.from_text('S -> S S | "a" | "b"')
    observations = [yield_derivations(g, w) for w in ("ab", "aab", "ba", "abab", "bbb", "a")]
    expected = posterior_counts(observations)
    start = g.price(UnitCharge(), {"S": [1.0, 1.4, 0.6]})
    run = em(start, expected, 25)
    fits = [fit_of(start, observations)] + [fit_of(r.priced, observations) for r in run.rounds]
    assert all(b >= a - 1e-15 for a, b in itertools.pairwise(fits))                    # G86: the fit never falls
    assert fits[-1] > fits[0]
    for r in run.rounds:
        assert r.priced.spectral_radius() < 1                                      # a subcritical grammar at every round
        assert np.allclose(np.bincount(g.prod_rule, r.shares.array), g.n)          # a closed share vector


def test_em_mask_stays_masked_and_damped_rounds_are_share_mixtures():
    g = Grammar.from_text('S -> S S | "a" | "b"')
    observations = [yield_derivations(g, w) for w in ("a", "aa")]               # b never appears
    start = g.price(UnitCharge(), {"S": [1.0, 1.0, 1.0]})
    run = em(start, posterior_counts(observations), 2)
    assert run.rounds[0].masked == (("S", 2),)                                  # unused by every posterior: a mask
    assert run.priced.grammar.production("S", 1).body == ("a",)
    # damping and averaging are share mixtures (scfg.mix), safe at every weight; no fit claim
    p, q = start, em_round(start, posterior_counts(observations)(start))
    q = q.priced if q.masked == () else start.with_shares({"S": [0.9, 1.0, 1.1]})
    for t in (0.2, 0.5, 0.8):
        assert scfg.mix(p, q, t).spectral_radius() < 1


def test_em_arguments_and_unsafe_counts():
    g = branching()
    p = g.price()
    with pytest.raises(InvalidArgument):
        em(p, lambda priced: [1.0, 1.0], -1)
    with pytest.raises(InvalidArgument):
        em_round(p, [1.0, -1.0])
    with pytest.raises(scfg.Refused, match="no root mass"):
        em_round(p, [1.0, 1.0])               # per-rule counts that do not conserve flow: refused, not read
    assert em(p, lambda priced: [0.0, 1.0], 0).priced is p


# -- ONE flow checker and ONE count system (estimators, EM, targets) -----------------------------------


def test_one_flow_checker_serves_em_and_targets():
    from scfg.estimation import sharemap
    from scfg.target import counts as target_counts
    from scfg.target import from_expected_counts

    assert target_counts.count_system is sharemap.count_system and target_counts.flow_checked is sharemap.flow_checked
    g = Grammar.from_text('S -> "x" S | A\nA -> "a" A | "b"')
    p = g.price()
    bad = {("S", 0): 1.0, ("S", 1): 1.0, ("A", 0): 5.0, ("A", 1): 0.3}
    with pytest.raises(scfg.Refused, match=r"flow is not conserved at rule 'A': .*\(references from used productions\)") as e1:
        em_round(p, bad)
    with pytest.raises(scfg.Refused) as e2:
        from_expected_counts(g, bad)
    assert str(e1.value) == str(e2.value)
    assert "( references" not in str(e1.value)
    with pytest.raises(scfg.Refused, match="root mass 1 plus references"):
        from_expected_counts(g, {("S", 0): 0.0, ("S", 1): 2.0, ("A", 0): 1.0, ("A", 1): 1.0})
    for call in (lambda: em_round(p, {("S", 0): -1.0, ("S", 1): 2.0}), lambda: from_expected_counts(g, {("S", 0): -1.0}),
                 lambda: count_system(g, np.ones(4), np.array([-1.0, 2.0, 0.0, 0.0]))):
        with pytest.raises(InvalidArgument, match="must be a finite number >= 0"):
            call()
    for call in (lambda: em_round(p, {}), lambda: count_system(g, np.ones(4), np.zeros(4))):
        with pytest.raises(InvalidArgument, match="all zero"):
            call()
    with pytest.raises(scfg.Refused, match="no root mass"):
        count_system(g, np.ones(4), np.array([1.0, 0.0, 0.0, 0.0]))        # S -> x S alone: S is only entered from itself
    cyclic = Grammar.from_text('S -> A | "a"\nA -> "b" A | "c"')
    with pytest.raises(scfg.Refused, match="circulate on rule"):
        em_round(cyclic.price(), {"S": [0.0, 1.0], "A": [1.0, 0.0]})        # VI.32(a)'s component: no derivation enters it


def test_em_flow_with_free_root_mass_is_accepted():
    g = Grammar.from_text('S -> "x" S | "y"')
    p = g.price()
    est = em_round(p, {("S", 0): 3.0, ("S", 1): 5.0})        # root mass 5 − 3 = 2 > 0
    assert est.priced.probabilities.array == pytest.approx([3 / 8, 5 / 8])


def test_em_fallback_is_the_base_not_the_current_shares():
    g = Grammar.from_text('S -> A | B\nA -> "x" | "y"\nB -> "z" | "w"')
    base = g.price(shares={"S": [1.0, 1.0], "A": [1.3, 0.7], "B": [0.4, 1.6]})
    current = g.price(shares={"S": [1.0, 1.0], "A": [1.0, 1.0], "B": [1.0, 1.0]})
    counts_A = {("S", 0): 1.0, ("A", 0): 1.0}
    est = em_round(current, counts_A, base=base)
    assert est.pruned == ("B",) and est.masked == (("S", 1), ("A", 1))
    assert est.shares[("B", 0)] == pytest.approx(0.4) and est.shares[("B", 1)] == pytest.approx(1.6)   # m⁰, VI.D4
    again = em_round(est, {("S", 0): 1.0, ("A", 0): 1.0})                                          # via the Estimate
    assert again.base is base and again.shares[("B", 0)] == pytest.approx(0.4)
    result = em(base, lambda priced: np.where(
        [p.key in {("S", 0), ("A", 0)} for p in priced.grammar.productions], 1.0, 0.0), 3)
    assert all(r.shares[("B", 0)] == pytest.approx(0.4) for r in result.rounds)


# -- certified decisions under sampling (G43, VI.D12, VI.11-VI.13) -----------------------------------------


def capped_counts(g, rows, N, vcap, seed):
    """The capped protocol: N derivations of the law `rows` (per production), at most vcap expansions each, breadth first."""
    rng = np.random.default_rng(seed)
    cnt = np.zeros(len(g.productions))
    by_rule = {r: np.flatnonzero(g.prod_rule == k) for k, r in enumerate(g.rules)}
    for _ in range(N):
        queue, used = [g.start], 0
        while queue and used < vcap:
            k = by_rule[queue.pop(0)]
            j = k[rng.choice(len(k), p=rows[k] / rows[k].sum())]
            cnt[j] += 1
            used += 1
            queue += list(g.productions[j].refs)
    return cnt


def test_the_visit_box_and_its_knapsack_corners():
    dec = importlib.import_module("scfg.estimation.decision")

    g = Grammar.from_text('S -> S S | "a" | "b"')
    box = dec.visit_box(g, [3, 5, 2], 0.1)
    assert box.visits[0] == 10 and box.frequency.tolist() == [0.3, 0.5, 0.2]
    rad = math.sqrt(math.log(2 * 3 * 10 * 11 / 0.1) / 20)                     # n_tot = 3 productions
    assert box.radius[0] == pytest.approx(rad)
    assert box.low == pytest.approx(np.clip(np.array([0.3, 0.5, 0.2]) - rad, 0, 1))
    up = dec._Corners(g, np.ones(3), box, maximise=True)
    dn = dec._Corners(g, np.ones(3), box, maximise=False)
    # brute force: the knapsack over the box is attained at a vertex; sample the box and compare
    rng = np.random.default_rng(0)
    w = np.array([5.0, 1.0, 2.0])
    best, worst = up.row_extreme(w)[0], dn.row_extreme(w)[0]
    for _ in range(4000):
        q = rng.uniform(box.low, box.high)
        q = q / q.sum()
        if np.all(q >= box.low - 1e-12) and np.all(q <= box.high + 1e-12):
            assert worst - 1e-9 <= q @ w <= best + 1e-9
    assert best == pytest.approx(max(q @ w for q in _vertices(box)))
    unseen = dec.visit_box(g, [0, 0, 0], 0.1)                                    # no visit: the whole simplex
    assert np.isinf(unseen.radius[0]) and unseen.low.tolist() == [0, 0, 0] and unseen.high.tolist() == [1, 1, 1]
    with pytest.raises(InvalidArgument):
        dec.visit_box(g, [1, 1, 1], 1.5)
    with pytest.raises(InvalidArgument):
        dec.visit_box(g, [1, -1, 1], 0.1)


def _vertices(box):
    """Vertices of {q : low <= q <= high, Σq = 1} for three coordinates, by enumeration."""
    out = []
    for fixed in range(3):
        for a in (box.low[fixed], box.high[fixed]):
            for second in range(3):
                if second == fixed:
                    continue
                for b in (box.low[second], box.high[second]):
                    q = np.zeros(3)
                    q[fixed], q[second] = a, b
                    q[3 - fixed - second] = 1 - a - b
                    if np.all(q >= box.low - 1e-12) and np.all(q <= box.high + 1e-12):
                        out.append(q)
    return out


def test_three_way_decision_on_a_branching_environment():
    from scfg.estimation import decide

    g = Grammar.from_text('S -> S S | "a"')
    u = UnitCharge()
    sub, sup = np.array([0.3, 0.7]), np.array([0.7, 0.3])                        # rho = 0.6 and 1.4
    d = decide(g, capped_counts(g, sub, 2000, 20, 1), u, 0.05)
    assert d.verdict == "import" and d.radius_bound < 1 and d.radius_bound >= 2 * 0.3 - 0.05
    assert d.priced.spectral_radius() < 1 and d.priced.probabilities.array == pytest.approx(sub, abs=0.03)
    true = g.import_probabilities({"S": sub.tolist()}, charge=u)                  # the certificate encloses the truth
    assert d.expected_charge_lower["S"] <= true.solved_charge["S"] <= d.expected_charge_upper["S"]
    assert true.spectral_radius() <= d.radius_bound
    d = decide(g, capped_counts(g, sup, 2000, 20, 1), u, 0.05)
    assert d.verdict == "refuse" and d.radius_lower > 1 and d.priced is None and d.component == ("S",)
    assert "supercritical" in d.reason
    d = decide(g, capped_counts(g, sub, 20, 20, 1), u, 0.05)                      # too few expansions: abstain
    assert d.verdict == "abstain" and d.priced is None and d.radius_bound is None
    assert decide(g, capped_counts(g, np.array([0.5, 0.5]), 3000, 20, 2), u).verdict == "abstain"  # critical: never import


def test_the_complete_parse_protocol_has_no_refusal_arm():
    from scfg.estimation import decide

    g = Grammar.from_text('S -> S S | "a"')
    counts_sup = capped_counts(g, np.array([0.7, 0.3]), 2000, 20, 3)
    assert decide(g, counts_sup, UnitCharge(), protocol="capped").verdict == "refuse"
    assert decide(g, counts_sup, UnitCharge(), protocol="complete").verdict == "abstain"
    with pytest.raises(InvalidArgument):
        decide(g, counts_sup, protocol="parse")


def test_a_subcritical_environment_is_never_refused_beyond_delta():
    from scfg.estimation import decide

    g = Grammar.from_text('S -> S S | "a"')
    verdicts = [decide(g, capped_counts(g, np.array([0.4, 0.6]), 60, 12, seed), UnitCharge(), 0.05).verdict
                for seed in range(60)]
    assert verdicts.count("refuse") <= 0.05 * 60 + 1                              # false positives at most delta (+ slack)
    assert "import" in verdicts or "abstain" in verdicts


def test_unvisited_rules_block_the_import_and_a_linear_environment_imports():
    from scfg.estimation import decide

    g = Grammar.from_text('S -> A | B\nA -> "x" A | "y"\nB -> "z"')
    cnt = np.array([400.0, 0.0, 300.0, 100.0, 0.0])                               # B never visited; S -> B never used
    d = decide(g, cnt, UnitCharge(), 0.05, protocol="complete")
    assert d.verdict in ("import", "abstain")
    d2 = decide(g, np.array([400.0, 0.0, 300.0, 100.0, 0.0]) * 0, UnitCharge())    # nothing observed: the box is everything
    assert d2.verdict == "abstain"


def test_lexical_rule_plugin_reproduces_token_frequencies_at_any_charge_and_masks_unseen_tokens():
    """VI.10: m_t = n_L count(t) u(t) / Σ count(t') u(t'); P(t|L) = count(t)/N_L at any charge; zero count: a mask."""
    g = Grammar.from_text('L -> "a" [cost=0.5] | "b" [cost=1.5] | "c"')
    cnt = (6, 3, 1)
    corpus = [leaf(g, "L", i) for i, k in enumerate(cnt) for _ in range(k)]
    for charge in (None, UnitCharge(), np.array([2.0, 0.3, 1.1])):
        fit = scfg.estimate(g, corpus, charge=charge)
        u = fit.priced.charge.array
        assert fit.priced.probabilities.array == pytest.approx(np.array(cnt) / 10)
        assert fit.priced.shares.array == pytest.approx(3 * np.array(cnt) * u / (np.array(cnt) * u).sum())
        assert fit.priced.solved_charge["L"] == pytest.approx((np.array(cnt) / 10) @ u)   # the expected token charge
    unseen = scfg.estimate(g, [leaf(g, "L", 0)] * 4 + [leaf(g, "L", 2)] * 2)
    assert unseen.masked == (("L", 1),) and unseen.priced.probabilities.array == pytest.approx([4 / 6, 2 / 6])


# -- expected-size targets read back at the charge in force (VI.29(c)) -----------------------------------


def test_expected_size_target_reads_back_at_the_charge_in_force():
    from scfg.target import expected_size_target

    g = Grammar.from_text('E -> E "+" T [cost=0.5] | T\nT -> "x" | "(" E ")"')
    for charge in (None, np.array([2.0, 1.0, 0.7, 1.4])):
        p = expected_size_target(g, {"E": 6.0, "T": 3.0}, charge)
        assert p.expected_size("E") == pytest.approx(6.0) and p.expected_size("T") == pytest.approx(3.0)
        if charge is not None:
            assert p.charge.array == pytest.approx(charge)
    with pytest.raises(scfg.Refused, match="not attainable"):
        expected_size_target(g, {"E": 0.5, "T": 3.0})


def test_complete_data_door_survives_masking_rounds():
    """The corpus is read on the ORIGINAL skeleton at every round: S -> a | b | c with `a` never used."""
    g = Grammar.from_text('S -> "a" | "b" | "c"')
    corpus = [leaf(g, "S", 1), leaf(g, "S", 2), leaf(g, "S", 2)]
    run = em(g.price(), complete_counts(corpus), 4)
    first = scfg.estimate(g, corpus)
    for r in run.rounds:
        assert r.masked == (("S", 0),) and r.shares.array == pytest.approx(first.shares.array)
        assert r.priced.probabilities.array == pytest.approx([1 / 3, 2 / 3])


# -- the certified decision's corner operators, every row at once ----------------------------


def _reference_extreme(g, box, weight, maximise):
    """The per-row greedy knapsack, one rule at a time (the per-row scan the vectorised operator replaced)."""
    out = np.zeros(len(g.rules))
    for k in range(len(g.rules)):
        rows = np.flatnonzero(g.prod_rule == k)
        lo, hi = box.low[rows], box.high[rows]
        order = np.argsort(-weight[rows] if maximise else weight[rows], kind="stable")
        q, spare = lo.copy(), 1.0 - lo.sum()
        for j in order:
            add = min(hi[j] - lo[j], spare)
            q[j] += add
            spare -= add
        out[k] = float(q @ weight[rows])
    return out


@pytest.mark.parametrize("make", BATTERY)
@pytest.mark.parametrize("maximise", [True, False])
def test_corner_operators_are_the_row_by_row_knapsacks(make, maximise):
    from scfg.estimation.decision import _Corners, visit_box

    g = make()
    p = g.price()
    rng = np.random.default_rng(3)
    counts = rng.integers(0, 40, len(g.productions)).astype(float)
    box = visit_box(g, counts, 0.1)
    corners = _Corners(g, p.charge.array, box, maximise)
    x = rng.uniform(0.5, 3.0, len(g.rules))
    weight = p.charge.array + g.C @ x
    np.testing.assert_allclose(corners.operator(x), _reference_extreme(g, box, weight, maximise), rtol=1e-12, atol=1e-14)
    M = corners.matrix().toarray()
    for S in range(len(g.rules)):
        np.testing.assert_allclose(M[:, S], _reference_extreme(g, box, g.C[:, S].astype(float), maximise),
                                   rtol=1e-12, atol=1e-14)


# -- install at a face: the gate's refusal on both arms, and the VI.36 orphan ---------------------------------------


def test_install_refuses_a_face_whose_support_fails_the_gate_on_the_full_arm():
    """front.install: a closed share vector whose support fails the gate (I.23) is `Refused` on the full arm too,
    not `NotProductive` from the mask."""
    from scfg.estimation.front import install

    g = branching()
    with pytest.raises(scfg.Refused, match="fails the gate"):
        install(g.price(charge=UnitCharge()), np.array([2.0, 0.0]))


def test_install_of_a_face_with_an_orphan_that_cannot_finish_is_a_wall():
    """A face can pass the gate with an orphan: on `S → A | b`, `A → A c | d` at `(0, 2; 2, 0)` the mask cuts `A`
    off from the start and leaves it unable to finish; `install` prices `S → b` with `A` pruned. The support is not
    productive on the whole skeleton (I.24(c)), so the face is a VI.36 wall: the nearby interior pricings have
    `Γ̄(A) → ∞` (`PricedGrammars.Book.ChapterVI.tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub`)."""
    from scfg.estimation.front import install

    g = Grammar.from_text('S -> A | "b"\nA -> A "c" | "d"')
    e = install(g.price(charge=UnitCharge()), np.array([0.0, 2.0, 2.0, 0.0]))
    assert e.masked == (("S", 0), ("A", 1)) and e.pruned == ("A",)
    previous = 0.0
    for eps in (1e-1, 1e-2, 1e-3):
        gbar = g.price(charge=UnitCharge(), shares=np.array([eps, 2 - eps, 2 - eps, eps])).solved_charge["A"]
        assert gbar > 3 * previous
        previous = gbar
    assert previous > 40


# -- the trees a fit was made from, on the grammar of the fit ------------------------------------------------------


@pytest.mark.parametrize("charge", [None, scfg.DiversityCharge(), np.linspace(1, 2, 4)], ids=["step", "Diversity", "fixed"])
@pytest.mark.parametrize("unseen", [True, False])
def test_the_change_of_a_fit_carries_its_corpus(charge, unseen):
    g = Grammar.from_text('S -> "x" | "a" S | T\nT -> "b"')
    end = Derivation(g.production("S", 2), [leaf(g, "T", 0)])
    trees = [Derivation(g.production("S", 1), [end]), end] + ([] if unseen else [leaf(g, "S", 0)])
    base = g.price(charge=charge)
    fit = pickle.loads(pickle.dumps(scfg.estimate(base, trees)))
    assert list(fit.masked) == ([("S", 0)] if unseen else [])
    carried = scfg.structure.carry_corpus(fit.change, trees)
    assert [t.tokens for t in carried] == [t.tokens for t in trees]
    assert [fit.change.back(t) for t in carried] == trees
    # one use of S -> "a" S, two of S -> T, and one of S -> "x" where it was seen
    expected = [1 / 3, 2 / 3] if unseen else [1 / 4, 1 / 4, 2 / 4]
    np.testing.assert_allclose(fit.priced.probabilities.row("S"), expected, rtol=1e-10)
    again = scfg.estimate(fit.priced, carried)
    np.testing.assert_allclose(again.priced.probabilities.array, fit.priced.probabilities.array, rtol=1e-10)
    undone = fit.change.undo().priced
    assert undone.grammar == g
    np.testing.assert_allclose(undone.charge.array, base.charge.array, rtol=1e-10)


def test_the_fit_of_a_complete_corpus_is_read_from_the_pricing_alone():
    g = Grammar.from_text('S -> "a" S | "b"')
    p = g.price(shares=np.array([0.5, 1.5]))
    b = leaf(g, "S", 1)
    trees = [b, Derivation(g.production("S", 0), [b])]
    a_row, b_row = p.probabilities.array  # one visit of the first production, two of the second
    expected = math.log(a_row) + 2 * math.log(b_row)
    corpus = complete_counts(trees)
    assert corpus.log_fit(p) == pytest.approx(expected, rel=1e-12)
    assert corpus.log_fit(p, p, np.arange(2)) == corpus.log_fit(p)
