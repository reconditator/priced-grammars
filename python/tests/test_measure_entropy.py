"""Entropy in pricing form, diversity, surprisal and the Rényi entropies of a row (G13)."""

import itertools
import math

import numpy as np
import pytest
from measure_oracle import light_law, random_shares

import scfg
from grammars import BATTERY, branching, chain, costs, expression, mutual
from scfg import measure


def tolerance(tail):
    return 1e-9 + 1e4 * tail


@pytest.mark.parametrize("make", BATTERY)
def test_row_entropy_pricing_form_is_the_shannon_entropy_of_the_row(make):
    g = make()
    for seed in (0, 1):
        p = g.price(shares=random_shares(g, seed))
        P = p.probabilities.array
        direct = -np.bincount(g.prod_rule, P * np.log(P))
        H = measure.row_entropy(p).array
        assert np.allclose(H, direct, atol=1e-12)
        assert np.all(np.log(g.n) + 1e-12 >= H) and np.all(H >= -1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_entropy_matches_the_enumerated_law(make):
    """II.9(b): H(s) = Σ_R v_s(R) H_R equals −Σ_τ P(τ) ln P(τ)."""
    p, law, tail = light_law(make)
    direct = -sum(pr * math.log(pr) for _, pr in law)
    assert measure.entropy(p) == pytest.approx(direct, rel=tolerance(tail), abs=tolerance(tail))
    assert measure.diversity(p) == pytest.approx(math.exp(direct), rel=tolerance(tail))
    assert measure.entropy_ledger(p)[p.grammar.start] == pytest.approx(measure.entropy(p))


@pytest.mark.parametrize("make", BATTERY)
def test_surprisal_is_minus_log_probability(make):
    p, law, _ = light_law(make)
    for d, pr in law[:: max(1, len(law) // 50)]:
        assert measure.surprisal(p, d) == pytest.approx(-math.log(pr), rel=1e-11)
        assert measure.derivation_probability(p, d) == pytest.approx(pr, rel=1e-11)


@pytest.mark.parametrize("make", BATTERY)
def test_varentropy_matches_the_enumerated_law(make):
    """II.12(b): the variance of the code length."""
    p, law, tail = light_law(make)
    s = p.grammar.start
    H = -sum(pr * math.log(pr) for _, pr in law)
    var = sum(pr * (-math.log(pr) - H) ** 2 for _, pr in law)
    tol = 10 * tolerance(tail)
    assert measure.varentropy(p)[s] == pytest.approx(var, rel=tol, abs=tol)


@pytest.mark.parametrize("make", [branching, mutual, chain, costs, expression])
def test_entropy_against_draws_at_equal_shares(make):
    p = make().price()
    draws = p.sample(3000, seed=5)
    codes = np.array([measure.surprisal(p, d) for d in draws])
    se = math.sqrt(measure.varentropy(p)[p.grammar.start] / len(codes))
    assert abs(codes.mean() - measure.entropy(p)) < 5 * se


@pytest.mark.parametrize("references", ["A B", "B B A", "B A B A A"])
def test_diversity_compounds_over_the_references_of_the_root(references):
    """II.9(d): conditioned on the root applying `p`, the diversity is `Π_S eff(S)^{c_p(S)}`, one factor per reference
    (`R` has the one production `p`, so its derivation law is the conditioned one)."""
    g = scfg.Grammar.from_text(f'R -> {references}\nA -> "a" A | "x" | "y"\nB -> "b" | "c" B B')
    p = g.price()
    assert measure.diversity(p, "R") == pytest.approx(
        math.prod(measure.diversity(p, name) for name in references.split()), rel=1e-12
    )


@pytest.mark.parametrize("make", BATTERY)
def test_renyi_rows_are_power_means(make):
    """II.29(a): the Rényi entropy of the row, computed directly, equals the power-mean form."""
    g = make()
    p = g.price(shares=random_shares(g, 4))
    P = p.probabilities.array
    for alpha in (0.0, 0.3, 0.5, 2.0, 3.5):
        H = measure.renyi_row_entropy(p, alpha).array
        if alpha == 0:
            direct = np.log(g.n)
        else:
            direct = np.log(np.bincount(g.prod_rule, P**alpha)) / (1 - alpha)
        assert np.allclose(H, direct, atol=1e-11)
    top = np.zeros(len(g.rules))
    np.maximum.at(top, g.prod_rule, P)
    assert np.allclose(measure.renyi_row_entropy(p, math.inf).array, -np.log(top), atol=1e-12)
    assert np.allclose(measure.renyi_row_entropy(p, 1).array, measure.row_entropy(p).array)
    ladder = [measure.renyi_row_entropy(p, a).array for a in (0, 0.5, 1, 2, 7, math.inf)]
    for upper, lower in itertools.pairwise(ladder):
        assert np.all(lower <= upper + 1e-12)
    assert np.allclose(measure.power_mean(p, 1).array, p.solved_charge.array, rtol=1e-12)


def test_ladder_flat_exactly_when_prod_expected_charge_over_share_is_constant():
    """II.29(a): H_α = ln n_R iff Γ̄(p)/m_p is constant on R."""
    g = scfg.Grammar.from_text('R -> "a" | "b" [cost=1]')
    p = g.price(shares={"R": [2 / 3, 4 / 3]})  # Γ̄(·) = (1, 2), m ∝ Γ̄(·)
    for alpha in (0.5, 2.0, math.inf):
        assert measure.renyi_row_entropy(p, alpha)["R"] == pytest.approx(math.log(2), abs=1e-12)
    q = g.price()
    assert measure.renyi_row_entropy(q, 2.0)["R"] < math.log(2) - 1e-3


def test_input_checks():
    p = branching().price()
    with pytest.raises(scfg.InvalidArgument):
        measure.power_mean(p, 0)
    with pytest.raises(scfg.InvalidArgument):
        measure.renyi_row_entropy(p, -1)
    other = mutual().price().sample(seed=1)
    with pytest.raises(scfg.InvalidArgument, match="of another grammar"):
        measure.surprisal(p, other)


# -- row entropy without cancellation
def test_row_entropy_at_large_cost():
    g = scfg.Grammar.from_text('S -> "a" [cost=1e12] | "b" [cost=1e12]')
    p = g.price(shares=[1.5, 0.5])
    P = p.probabilities.array
    exact = -float(np.sum(P * np.log(P)))
    assert measure.row_entropy(p).array[0] == pytest.approx(exact, rel=1e-12)
    assert measure.entropy(p) == pytest.approx(exact, rel=1e-12)
