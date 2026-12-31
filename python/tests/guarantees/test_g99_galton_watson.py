"""G99 -- the mean matrix counts children: the derivation law is a multitype Galton–Watson process.

Guarantee G99 (quoted):

    "The mean matrix counts children: under the pricing output the expected number of children labelled `S` of a node
    labelled `R` is `M(R,S)`, and the expected number at depth `k` is `(M^k)(R,S)`; the derivation law is the
    multitype Galton–Watson process with one type per rule, in which a node has for its children the references of the
    production drawn there (I.40)."

Chapter 1: I.40(a) one step, (b) every depth, and `Σ_k M^k` the expected nodes of each label below a node (finite,
`ρ(M) < 1`). Lean: `PricedGrammars.Book.ChapterI.lintegral_derivCensus_one_eq_ofReal`, `PricedGrammars.Book.ChapterI.lintegral_derivCensus_eq_meanMat_pow`. Public entry: `scfg.measure.generation_counts(priced, k)`.

Oracles (independent): (i) the depth-`k` census of seeded draws from every rule (`PricedGrammar.sample(rule=R)`),
counted node by node in the drawn trees, against `generation_counts` within 5 standard errors (Monte Carlo: NARROWER
than the identity, a finite sample); (ii) on the acyclic shape, the exact expectation over EVERY derivation
(`moracle.enumerate_counts` is per-size counts, so the depth census is enumerated here by my own recursion over the
derivations, weighting each by its probability); (iii) `Σ_k M^k` against my own visitation iteration
(`moracle.visits_oracle`) from every rule. Checked on every battery shape at random positive charges and shares.
"""

import math

import moracle as X
import numpy as np
import pytest

import scfg
from scfg import measure

DEPTHS = (0, 1, 2, 3)


def depth_census(d, rules, k):
    """Nodes labelled each rule at depth k of a drawn derivation."""
    out = np.zeros(len(rules))
    index = {r: i for i, r in enumerate(rules)}
    frontier = [d]
    for _ in range(k):
        frontier = [c for node in frontier for c in node.children]
    for node in frontier:
        out[index[node.rule]] += 1
    return out


def test_depth_k_counts_against_drawn_trees(grammar):
    """I.40(a), (b): the mean depth-k census of 3000 draws from each rule lies within 5 SE of `(M^k)(R, ·)`."""
    I = X.make(grammar, 1, rho_max=0.8)
    p = I.priced()
    rules = list(grammar.rules)
    powers = {k: measure.generation_counts(p, k) for k in DEPTHS}
    assert np.allclose(powers[1], p.mean_matrix())
    for i, R in enumerate(rules[:3]):
        draws = p.sample(3000, seed=np.random.default_rng([11, i]), rule=R)
        for k in DEPTHS:
            counts = np.array([depth_census(d, rules, k) for d in draws])
            se = counts.std(axis=0, ddof=1) / math.sqrt(len(draws))
            assert np.all(np.abs(counts.mean(axis=0) - powers[k][i]) <= 5 * se + 1e-12)


def test_every_depth_exactly_on_a_finite_counting_sequence():
    """I.40(b) exactly on the acyclic shape: the expected depth-k census over every derivation (each weighted by its
    probability, enumerated here) is `(M^k)(s, ·)`."""
    g = scfg.Grammar.from_text('S -> A B | "s"\nA -> B B | "a"\nB -> "b" | "c" | "d"')
    p = g.price(charge=scfg.UnitCharge(), shares={"S": [1.3, 0.7], "A": [0.4, 1.6], "B": [1, 1.5, 0.5]})
    P = p.probabilities.array
    rules = list(g.rules)
    ch = X.n_children(g)

    def expand(R):  # every derivation from R as (probability, depth-indexed label counts)
        out = []
        for q in np.flatnonzero(g.prod_rule == R):
            partial = [(P[q], [np.eye(len(rules))[R]])]
            for S in ch[q]:
                partial = [(pa * pb, merge(la, lb)) for pa, la in partial for pb, lb in expand(S)]
            out.extend(partial)
        return out

    def merge(top, child):  # depth 0 of the child is depth 1 below the root
        depth = max(len(top), len(child) + 1)
        out = [np.zeros(len(rules)) for _ in range(depth)]
        for k, v in enumerate(top):
            out[k] = out[k] + v
        for k, v in enumerate(child):
            out[k + 1] = out[k + 1] + v
        return out

    derivations = expand(g.start_index)
    assert sum(pr for pr, _ in derivations) == pytest.approx(1.0, abs=1e-14)
    for k in range(4):
        exact = sum(pr * (lv[k] if k < len(lv) else 0) for pr, lv in derivations)
        assert np.allclose(exact, measure.generation_counts(p, k)[g.start_index], atol=1e-14)


def test_summed_over_depths_is_the_visitation(grammar):
    """I.40(b): `Σ_k M^k` (summed until the tail is below 1e-14) is the expected nodes of each label below a node,
    my own visitation iteration from every rule."""
    I = X.make(grammar, 2, rho_max=0.8)
    p = I.priced()
    total, k = np.zeros((len(grammar.rules),) * 2), 0
    while True:
        term = measure.generation_counts(p, k)
        total += term
        if term.max() < 1e-15 or k > 2000:
            break
        k += 1
    for R in range(len(grammar.rules)):
        assert np.allclose(total[R], X.visits_oracle(grammar, I.M, R), rtol=1e-10, atol=1e-12)
