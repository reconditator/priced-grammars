"""DEPTH-LIMIT, the exact depth limit and the ramp of depth limits (VII.D14, VII.26, VII.39; G58;
`structure/depth.py`)."""

import itertools
from collections import Counter

import numpy as np
import pytest
from structure_oracle import assert_same, bounded_derivations, height, probability, random_shares, upto

import scfg
from grammars import BATTERY, branching, costs, expression, right_linear
from scfg import FlatBase, Grammar, Refused, UnitCharge
from scfg.enumeration import Canonical
from scfg.structure import DepthLimit, Equal, Law, exact_depth_limit, ramped

# -- DEPTH-LIMIT (VII.D14, VII.26, VII.39; G58) ----------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
@pytest.mark.parametrize("mode", ["grow", "full"])
def test_depth_limit_derives_the_bounded_derivations(make, mode):
    """VII.26(a): forgetting depths is a bijection onto the base derivations of height ≤ K (grow) or
    with every terminal node at depth K − 1 (full; the root at depth 0 — `leaf_depths` counts the root at depth 1,
    so its leaves sit at depth K), node for node; undone at KEEP (VII.38(e)); LAW is the base given
    the bound."""
    g = make()
    p = g.price(shares=random_shares(g, 81))
    K = 3
    try:
        change = p.depth_limit(K, mode)
    except Refused:
        assert mode == "full"
        return
    if mode == "grow":
        want = Counter(d.size for d in upto(g, 6) if height(d) <= K)
    else:
        want = Counter(d.size for d in upto(g, 6) if all(depth == K for depth in leaf_depths(d)))
    assert Counter(d.size for d in upto(change.priced.grammar, 6)) == want
    assert_same(change.undo().priced, p)
    law = p.depth_limit(K, mode, shares=Law())
    ratios = [probability(law.priced, d) / probability(p, forget_depths(law, d))
              for d in upto(law.priced.grammar, 8)]
    if ratios:  # the base given the kept set: one factor, 1 / P(kept)
        np.testing.assert_allclose(ratios, ratios[0], rtol=1e-9)
        assert ratios[0] >= 1 - 1e-12


def forget_depths(change, d):
    """The base derivation a depth-limited derivation reads (its productions' origins)."""
    g, base = change.priced.grammar, change.record.source.grammar
    origin = change.record.origin
    return scfg.Derivation(base.productions[origin[g.production_positions[d.production.key]]],
                           tuple(forget_depths(change, c) for c in d.children))


def leaf_depths(d, depth=1):
    if not d.children:
        yield depth
    for c in d.children:
        yield from leaf_depths(c, depth + 1)


def test_depth_limit_refusals_and_witness():
    """VII.26(a): refused iff nothing meets the bound; VII.26(e) / VII.39(c): on s → a | ⟨s⟩ at the unit
    charge and equal shares, G^{≤2} draws (2/3, 1/3) with Γ̄ = 4/3 at the root copy, the exact depth limit
    (0.7735, 0.2265)."""
    with pytest.raises(Refused, match="meets the bound"):
        Grammar.from_text('S -> A\nA -> "a"').price().depth_limit(1)
    with pytest.raises(Refused, match="meets the bound"):
        Grammar.from_text('S -> "x" | A\nA -> "a"').price().depth_limit(3, "full")
    p = Grammar.from_text('s -> "a" | s').price(UnitCharge())
    grow = p.depth_limit(2, shares=Equal()).priced
    np.testing.assert_allclose(grow.probabilities.row("s_d0"), [2 / 3, 1 / 3])
    assert grow.solved_charge["s_d0"] == pytest.approx(4 / 3)
    exact = exact_depth_limit(p, 2).priced
    np.testing.assert_allclose(exact.probabilities.row(exact.grammar.start), [0.773459, 0.226541], atol=1e-6)


@pytest.mark.parametrize("make", [right_linear, branching, expression, costs])
def test_depth_limit_returns_to_the_base_at_a_geometric_rate(make):
    """VII.26(c): under a data charge at equal shares the root copy's row tends to the base row as K
    grows, at the solver's geometric rate."""
    g = make()
    p = g.price()
    def error(K):
        change = DepthLimit(K).apply(p, Equal())
        root = change.priced.grammar.start
        return max(abs(change.priced.probabilities[new] - p.probabilities[old[0]])
                   for new, old in change.correspondence.items() if new[0] == root)

    errors = [error(K) for K in (3, 6, 9, 12)]
    rates = [b / a for a, b in itertools.pairwise(errors)]
    assert max(rates) < 0.2 and max(rates) < 3 * min(rates)  # geometric: one factor per three levels
    assert error(30) < 1e-8


def test_exact_depth_limit_is_the_base_given_the_height():
    """VII.39(a): at its conditional share vector the height constraint draws P(τ | height ≤ K);
    VII.39(b): it returns to the base as K grows."""
    g = branching()
    p = g.price(shares=random_shares(g, 91))
    K = 3
    change = exact_depth_limit(p, K)
    q, product = change.priced, change.record.product
    kept = [d for d in upto(g, 7) if height(d) <= K]
    mass = sum(probability(p, d) for d in kept)
    images = upto(q.grammar, 8)
    assert {product.forget(d) for d in images} == set(kept)
    for d in images:
        assert probability(q, d) == pytest.approx(probability(p, product.forget(d)) / mass, rel=1e-9)
    tau = upto(g, 3)[-1]
    probs = []
    for K in (4, 8, 12):
        change = exact_depth_limit(p, K)
        probs.append(probability(change.priced, change.record.product.lift(tau)))
    assert abs(probs[-1] - probability(p, tau)) < abs(probs[0] - probability(p, tau))
    assert probs[-1] == pytest.approx(probability(p, tau), rel=1e-6)


def test_ramped_is_the_union_of_the_depth_limits():
    """VII.26(a): the ramped union's derivations are the pairs (K, τ), one per bound of the ramp."""
    g = right_linear()
    p = g.price()
    change = ramped(p, 2, 4, mixture=[0.2, 0.3, 0.5])
    q = change.priced
    np.testing.assert_allclose(q.probabilities.row(q.grammar.start), [0.2, 0.3, 0.5])
    for n in range(2, 6):
        want = sum(1 for K in (2, 3, 4) for d in bounded_derivations(g, n - 1) if height(d) <= K)
        assert Canonical(q.grammar).count(n) == want


def test_ramped_inherits_the_mixture_at_a_base():
    p = FlatBase().build(Grammar.from_text('s -> "a" | s s'))
    q = ramped(p, 2, 3, mixture=(0.3, 0.7)).priced
    np.testing.assert_allclose(q.probabilities.row(q.grammar.start), [0.3, 0.7], rtol=1e-10)


@pytest.mark.parametrize("make", [right_linear, branching, expression, costs])
def test_depth_limit_returns_to_the_base_at_kept_shares_from_every_share_vector(make):
    """VII.26(c′): "At every share vector m of G, under KEEP ... P((p, d) | (R, d)) → P_m(p | R) as K − d → ∞, at the
    solver's geometric rate at m": the root copy's row at KEEP from random shares tends to the base row at m."""
    from structure_oracle import random_shares
    g = make()
    p = g.price(shares=random_shares(g, 7))

    def error(K):
        change = DepthLimit(K).apply(p)
        root = change.priced.grammar.start
        return max(abs(change.priced.probabilities[new] - p.probabilities[old[0]])
                   for new, old in change.correspondence.items() if new[0] == root)

    errors = [error(K) for K in (3, 6, 9, 12)]
    assert all(b < a for a, b in itertools.pairwise(errors))
    assert error(40) < 1e-8
