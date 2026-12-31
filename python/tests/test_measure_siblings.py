"""Sibling mutual information (G71): zero under every priced grammar; positive for a mixture."""

import math

import pytest
from measure_oracle import enumerate_law, light_law, random_shares

import scfg
from grammars import branching, expression, mutual, tangled
from scfg import measure


@pytest.mark.parametrize("make, production", [
    (branching, ("S", 0)), (mutual, ("B", 1)), (tangled, ("C", 0)), (expression, ("Exp", 0)),
])
@pytest.mark.parametrize("order", ["preorder", "breadth-first"])
def test_zero_under_the_enumerated_law_of_a_priced_grammar(make, production, order):
    """II.32: weighted by P(τ), the children of the first node applying p are independent."""
    p, law, tail = light_law(make)
    corpus = [d for d, _ in law]
    weights = [pr for _, pr in law]
    mi = measure.sibling_mutual_information(corpus, production, 0, 1, weights=weights, order=order)
    assert mi == pytest.approx(0, abs=1e-8 + 1e3 * tail)
    size_mi = measure.sibling_mutual_information(
        corpus, production, 0, 1, f=lambda d: d.size, g=lambda d: d.size, weights=weights, order=order
    )
    assert size_mi == pytest.approx(0, abs=1e-6 + 1e3 * tail)


def test_witness_II_40b_arithmetic_mixture():
    """s → ⟨R⟩⟨R⟩, R → a | a′: the half-half mixture of rows (1/5, 4/5) and (4/5, 1/5) has MI ≈ 0.06628."""
    g = scfg.Grammar.from_text('s -> R R\nR -> "a" | "b"')
    P = g.price(charge=scfg.UnitCharge(), shares={"R": [0.4, 1.6]})
    Q = g.price(charge=scfg.UnitCharge(), shares={"R": [1.6, 0.4]})
    assert P.probability("R", 0) == pytest.approx(0.2)
    law = enumerate_law(P, max_size=3)
    corpus = [d for d, _ in law]
    mixture = [0.5 * pr + 0.5 * math.exp(-measure.surprisal(Q, d)) for d, pr in law]
    mi = measure.sibling_mutual_information(corpus, ("s", 0), 0, 1, weights=mixture)
    expected = (17 * math.log(17) + 49 * math.log(2) - 50 * math.log(5)) / 25
    assert mi == pytest.approx(expected, rel=1e-12)
    assert expected == pytest.approx(0.06628, abs=1e-5)
    for priced in (P, Q):
        weights = [math.exp(-measure.surprisal(priced, d)) for d in corpus]
        assert measure.sibling_mutual_information(corpus, ("s", 0), 0, 1, weights=weights) == \
            pytest.approx(0, abs=1e-14)


def test_plug_in_estimate_on_draws_is_near_zero():
    g = mutual()
    p = g.price(shares=random_shares(g, 1))
    draws = p.sample(4000, seed=3)
    mi = measure.sibling_mutual_information(draws, ("B", 1), 0, 1)
    assert 0 <= mi < 0.005  # plug-in bias (|X|−1)(|Y|−1)/(2n) is about 5e-4 here


def test_input_checks():
    p = branching().price()
    corpus = p.sample(20, seed=1)
    with pytest.raises(scfg.InvalidArgument):
        measure.sibling_mutual_information(corpus, ("S", 0), 0, 0)
    with pytest.raises(scfg.InvalidArgument):
        measure.sibling_mutual_information(corpus, ("S", 0), 0, 1, order="postorder")
    with pytest.raises(scfg.InvalidArgument):
        measure.sibling_mutual_information(corpus, ("S", 0), 0, 2)
    with pytest.raises(scfg.InvalidArgument):
        measure.sibling_mutual_information(corpus[:0], ("S", 0), 0, 1)
