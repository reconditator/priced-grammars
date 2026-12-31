"""G86 - the local variant of an EM round (VI.9(e)(iii); Lean: PricedGrammars.Book.ChapterVI.emStepAt_ofCorpus_eq_plugInAt, second conjunct).

Guarantee G86 (quoted):

    "EM in shares. When learning from partly seen derivations or from strings, each round guesses the hidden
    derivations by conditioning the current pricing on what was seen and re-estimates the shares from the guessed
    counts, re-solving the pricing equation. Every round is a closed share vector, so its grammar is subcritical
    (a production that no guessed derivation uses is masked), and the fit to the data never falls from one round to
    the next. …"

`estimation.local_round(current, law)` is the share map at the expected pooled subtree charge of a law `q`:
`𝔪_x[N_q]`, `x(S) = 𝔼_q Γ^Σ(S) / N_q(S)`, `m⁰` on the rules `q` never visits. Checked:
  * on a corpus (its empirical law) it is the pooled estimator (`Pooled`), and the oracle's pooled shares (1e-12);
  * at a pricing's own law it is the plug-in at the expected counts, i.e. one EM round on complete expected
    counts (`em_round` at `production_visits(q)`), on every battery shape (1e-9): there the pooled charge solves
    the count system;
  * at a posterior law (the span form of a sentence, and CONSTRAIN by its yield automaton at `Law()`) it equals the
    pooled estimate of the parses weighted by their posterior masses (finite parse sets, 1e-9), and differs from
    the plain EM round on an ambiguous sentence;
  * VI.9(e)(iii): the result is a closed share vector (rows sum to `n_R`) installed priced by its mask — its
    support productive, its output proper and subcritical — at a component-supplied charge too.
"""

import l3oracle as L
import numpy as np
import pytest

import scfg
from scfg.estimation import Corpus, Pooled, em_round, local_round
from scfg.measure import production_visits
from scfg.parse_by_theorem import k_best_parses, sentence_counts
from scfg.structure import Constrain, Law, TokenAutomaton, YieldAutomaton, span_form


def test_on_a_corpus_it_is_the_pooled_estimate(grammar):
    g = grammar
    inst = L.thin(g, seed=6, spread=0.7, rho_max=0.8)
    trees, cnt, T = L.draw_corpus(g, inst.P, 40, 5, inst.gamma)
    p = g.price(charge=inst.gamma)
    got = local_round(p, Corpus(trees)).shares.array
    assert np.allclose(got, Pooled().shares(p, Corpus(trees)), rtol=1e-12, atol=1e-12)
    want = L.pooled_shares(g, inst.gamma, cnt.sum(axis=0), T.sum(axis=0), np.ones(len(g.productions)))
    assert np.allclose(got, want, rtol=1e-10, atol=1e-12)


def test_at_a_pricing_law_it_is_the_plug_in_at_expected_counts(grammar):
    g = grammar
    inst = L.thin(g, seed=7, spread=0.7, rho_max=0.8)
    q = g.price(charge=inst.gamma, shares=inst.m)
    p = g.price(charge=inst.gamma)
    got = local_round(p, q)
    assert np.allclose(got.shares.array, em_round(p, production_visits(q).array).shares.array, rtol=1e-9, atol=1e-12)
    assert np.allclose(got.shares.array, inst.m, rtol=1e-9)  # the law's own share vector


AMBIGUOUS = 'S -> S S | "a" | "b" | T\nT -> "a" "a"'


@pytest.mark.parametrize("sentence", [("a", "a", "b"), ("a", "b", "a", "a"), ("b",)])
def test_at_a_posterior_it_is_the_posterior_weighted_pooled_estimate(sentence):
    g = scfg.Grammar.from_text(AMBIGUOUS)
    p = g.price(shares={"S": [1.2, 1.0, 0.9, 0.9], "T": [1.0]})
    form = span_form(p, sentence)
    parses = k_best_parses(p, sentence, 100)
    post = [form.posterior(d) for d in parses]
    assert sum(post) == pytest.approx(1.0, abs=1e-12)
    want = local_round(p, Corpus(parses, post)).shares.array
    assert np.allclose(local_round(p, form).shares.array, want, rtol=1e-9, atol=1e-12)
    change = Constrain(YieldAutomaton(g, None, TokenAutomaton.sentence(sentence))).apply(p, Law())
    assert np.allclose(local_round(p, change).shares.array, want, rtol=1e-9, atol=1e-12)
    plain = em_round(p, sentence_counts([sentence])(p)).shares.array
    if len(parses) > 1:
        assert not np.allclose(plain, want, rtol=1e-6)  # the local variant is not the plain round


@pytest.mark.parametrize("arm", ["full", "cut"])
def test_closed_share_vector_priced_by_its_mask(arm):
    g = __import__("grammars").tangled()
    p = g.price(charge=scfg.DiversityCharge() if arm == "cut" else None)
    trees = p.sample(6, seed=2)
    fit = local_round(p, Corpus(trees))
    m = fit.shares.array
    assert np.allclose(np.bincount(g.prod_rule, m, minlength=len(g.rules)), g.n)
    assert np.all(m >= 0)
    P = fit.priced.probabilities.array
    assert np.allclose(np.bincount(fit.priced.grammar.prod_rule, P, minlength=len(fit.priced.grammar.rules)), 1.0)
    assert L.own_rho_of_priced(fit.priced)[0] < 1.0
    if arm == "cut":
        assert np.allclose(m, Pooled().shares(p, Corpus(trees)), rtol=1e-12, atol=1e-12)
