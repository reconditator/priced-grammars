"""G4 — why the harmonic mean, read through the library's mean-shape operator and rung fixed point.

Guarantee G4 (quoted):

    "Canonicity: the equal-share pricing — the charge-balanced pricing — is the unique proper subcritical law under
    which every production of every rule carries an equal share of the rule's solved charge (at the unit charge,
    size-balanced: each production contributes equally to the expected derivation size); each rule's solved charge is
    the Itakura–Saito centroid of the solved charges through its productions, weighted by the shares. Why this mean
    and no other: every fixed point of every mean shape is coherent (every rung below zero has one, and a rung at or
    above zero can have none: stated witness, I.17(h)), but only the reciprocal makes each production's share-weighted
    contribution equal, is the one monotone mean shape under the `n·min` bound, and is the one rung whose operator is
    monotone and bounded — the harmonic mean is forced, not chosen (I.17)."

Guarantee G4 (the clause quoted):

    "Why this mean and no other: every fixed point of every mean shape is coherent (every rung below zero has one,
    and a rung at or above zero can have none: stated witness, I.17(h)), but only the reciprocal makes each production's share-weighted contribution equal,
    is the one monotone mean shape under the `n·min` bound, and is the one rung whose operator is monotone and bounded
    — the harmonic mean is forced, not chosen (I.17)."

`test_g04_canonicity.py` checks this on its own operator; here the library's `operator.mean_shape_operator` and
`operator.rung_fixed_point` are checked against MY OWN mean-shape operator written from I.D17
(`Φ_φ(x)(R) = Σ_p m_p u_p φ(u_p)/Σ_p m_p φ(u_p)`, `u_p = γ(p) + Σ_S c_p(S) x(S)`) and the clauses read through them.
"""

import numpy as np
import oracle as O
import pytest

import scfg
from scfg import operator as op
from scfg import solve


def my_shape(g, gamma, phi, x):
    u = O.through_of(g, gamma, x)
    w = phi(u)
    return np.bincount(g.prod_rule, u * w) / np.bincount(g.prod_rule, w)


@pytest.mark.parametrize("r", [-2.0, -1.0, -0.5])
def test_library_operator_equals_mine_and_its_fixed_points_are_coherent(grammar, r):
    """I.D17 and I.17(a): the library's rung operator equals mine; its fixed point x is mine's, and the induced law,
    read back through the chart at the same charge, has expected charge x (coherent)."""
    rng = np.random.default_rng(0)
    gamma = rng.uniform(0.5, 3.0, len(grammar.productions))
    sys = solve.global_system(grammar, gamma, np.ones(len(gamma)))
    x = rng.uniform(0, 4, len(grammar.rules))
    assert np.allclose(op.mean_shape_operator(sys, r)(x), my_shape(grammar, gamma, lambda u: u**r, x), rtol=1e-12)
    fp = op.rung_fixed_point(sys, r)
    assert np.allclose(my_shape(grammar, gamma, lambda u: u**r, fp.expected_charge), fp.expected_charge, rtol=1e-9)
    law = {name: [float(fp.law[i]) for i in np.flatnonzero(grammar.prod_rule == k)]
           for k, name in enumerate(grammar.rules)}
    assert np.allclose(grammar.import_probabilities(law, charge=gamma).solved_charge.array, fp.expected_charge,
                       rtol=1e-8)


def test_a_rung_at_or_above_zero_can_have_none():
    """I.17(h)'s stated witness `R -> "t" | R R`: the library refuses a rung fixed point at r = 0 and r = 1."""
    g = scfg.Grammar.from_text('R -> "t" | R R')
    sys = solve.global_system(g, np.ones(2), np.ones(2))
    for r in (0.0, 1.0):
        with pytest.raises(scfg.SolveFailed):
            op.rung_fixed_point(sys, r)


def test_only_the_reciprocal_gives_equal_contributions(grammar):
    """I.17(b), (e): at the harmonic rung the contributions Q_x(p|R)u_p are equal within every rule and Q_x is the
    equal-share pricing's output; the library's induced law equals mine."""
    gamma = np.linspace(0.5, 2.5, len(grammar.productions))
    sys = solve.global_system(grammar, gamma, np.ones(len(gamma)))
    fp = op.rung_fixed_point(sys, -1.0)
    u = O.through_of(grammar, gamma, fp.expected_charge)
    w = 1 / u
    mine = w / np.bincount(grammar.prod_rule, w)[grammar.prod_rule]
    assert np.allclose(fp.law, mine, rtol=1e-12)
    c = mine * u
    assert np.allclose(c, (np.bincount(grammar.prod_rule, c) / grammar.n)[grammar.prod_rule], rtol=1e-10)
    assert np.allclose(fp.law, grammar.price(charge=gamma).probabilities.array, rtol=1e-9)
