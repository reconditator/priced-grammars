"""G42 - shares are identified exactly on the visited rules.

Guarantee G42 (quoted):

    "G42. Shares are identified exactly on rules visited with positive probability from the start."

(Chapter 10: VI.4(c) and VI.5; the chart is I.21, `Grammar.import_probabilities` reads off by the chart.)

  * the law determines the shares at every charge (round trip through my own output and my own chart read-off); a
    change of one rule's row of shares that is not a gauge shift changes that rule's output row (the map shares ->
    output is injective rule by rule);
  * a rule the data never visit is not identified: its shares are supplied by the base, whatever the base is, and the
    visited rules do not depend on the base at the unvisited ones (through `scfg.estimate`);
  * the law statement of VI.5 at a CLOSED share vector with a rule visited with probability zero: that rule's shares
    leave the law exactly unchanged, a visited rule's do not (the library's pricing of a closed vector on its support).
The law-level tests above at strictly positive shares visit every rule; the unvisited half is tested at the law level
on one hand-built grammar.
(From strings the shares are in general not identifiable, VI.9(f); strings are not tested.)
"""

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg


def _rows(g, P):
    return O.law_dict(g, P)


# ------------------------------------------------------------------------------------------------ G42
@pytest.mark.parametrize("seed", range(4))
def test_law_determines_shares_at_every_charge(grammar, seed):
    g = grammar
    rng = np.random.default_rng(seed)
    gamma = O.random_charge(g, rng, 1e-3, 1e3)
    m = O.random_shares(g, rng, 1.5)
    gbar = O.solve_fixed_point(g, gamma, m)
    P, _ = O.output(g, gamma, m, gbar)
    back = O.read_off(g, gamma, P)
    assert O.rel(back, m) < 1e-7
    lib = g.import_probabilities(_rows(g, P), charge=gamma).shares.array
    assert O.rel(lib, m) < 1e-6


@pytest.mark.parametrize("seed", range(3))
def test_a_non_gauge_change_of_shares_changes_the_law(grammar, seed):
    g = grammar
    rng = np.random.default_rng(10 + seed)
    gamma = O.random_charge(g, rng, 0.2, 5)
    m = O.random_shares(g, rng, 1.0)
    P0, _ = O.output(g, gamma, m, O.solve_fixed_point(g, gamma, m))
    assert np.allclose(g.price(charge=gamma, shares=m).probabilities.array, P0, rtol=1e-9)
    for r, ix in enumerate(L.rows_of(g)):
        if len(ix) < 2:
            continue
        m2 = m.copy()
        m2[ix[0]] *= 1.05  # a non-constant rescaling inside the row, renormalised: not a gauge shift
        m2[ix] *= g.n[r] / m2[ix].sum()
        P1 = g.price(charge=gamma, shares=m2).probabilities.array
        assert np.max(np.abs(P1[ix] - P0[ix])) > 1e-5, (g.rules[r], P0[ix], P1[ix])


def _avoiding(g, trees, X):
    keep = []
    for t in trees:
        if all(nd.production.rule != X for nd in t.nodes()):
            keep.append(t)
    return keep


def test_unvisited_rules_take_the_base_and_leave_the_visited_alone(grammar):
    g = grammar
    inst = L.thin(g, seed=4)
    trees, _, _ = L.draw_corpus(g, inst.P, 400, 31, inst.gamma)
    tested = 0
    rng = np.random.default_rng(3)
    for X in g.rules:
        if g.rules[g.start_index] == X:
            continue
        sub = _avoiding(g, trees, X)
        if len(sub) < 10:
            continue
        cnt = L.counts_of(g, sub)
        cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))
        un = np.flatnonzero(cR == 0)
        assert g.rule_index(X) in un
        bases = []
        for k in range(2):
            gam = inst.gamma
            mb = O.random_shares(g, rng, 1.0)
            bases.append((g.price(charge=gam, shares=mb), mb))
        fits = [scfg.estimate(b, sub) for b, _ in bases]
        for (b, mb), fit in zip(bases, fits):
            for r in un:
                ix = np.flatnonzero(g.prod_rule == r)
                assert np.allclose(fit.shares.array[ix], mb[ix], rtol=1e-9), (X, g.rules[r])
        vis = np.flatnonzero(cR[g.prod_rule] > 0)
        assert np.allclose(fits[0].shares.array[vis], fits[1].shares.array[vis], rtol=1e-9, atol=1e-12)
        tested += 1
    if not tested:
        pytest.skip("no non-start rule can be avoided by a sizeable sub-corpus on this shape")


def test_closed_share_vector_law_is_identified_exactly_on_the_visited_rules():
    """VI.5 (`PricedGrammars.Book.ChapterVI.shareLaw_identifiability`) at the law level, for CLOSED share vectors (zeros allowed): with S -> B at share 0, the rule B is
    visited with probability zero; changing B's row of shares leaves the derivation law (the library's pricing of the
    closed vector on its support, `install`) exactly unchanged, while a non-gauge change of a visited row (S's or A's)
    changes the law. The law agrees with my own zero-safe pricing of the closed vector on the support."""
    from scfg.estimation.front import install

    g = scfg.Grammar.from_text('S -> A | B | "s"\nA -> A "a" | "x"\nB -> B B | "y"')
    rng = np.random.default_rng(42)
    gamma = O.random_charge(g, rng, 0.2, 5.0)
    base = g.price(charge=gamma)
    m = np.array([1.2, 0.0, 1.8, 0.6, 1.4, 1.0, 1.0])
    laws = []
    for b_row in ([1.0, 1.0], [0.3, 1.7], [1.95, 0.05]):
        mm = m.copy()
        mm[5:] = b_row
        e = install(base, mm)
        assert e.pruned == ("B",) and list(e.kept) == [0, 2, 3, 4]
        laws.append(np.asarray(e.priced.probabilities.array))
        _, P = L.zero_safe_pricing(g, gamma, mm)
        assert np.allclose(laws[-1], P[e.kept], rtol=1e-10, atol=1e-14)
    for other in laws[1:]:
        assert np.array_equal(other, laws[0])                    # the unvisited row is not identified
    for ix in ([0, 2], [3, 4]):                                   # a visited row: a non-gauge change moves the law
        mm = m.copy()
        tot = mm[ix].sum()
        mm[ix[0]] *= 1.1
        mm[ix[1]] = tot - mm[ix[0]]
        changed = np.asarray(install(base, mm).priced.probabilities.array)
        assert np.max(np.abs(changed - laws[0])) > 1e-4
