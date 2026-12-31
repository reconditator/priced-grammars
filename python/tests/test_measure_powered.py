"""The powered system, Rényi diversities and collisions (G13, G14)."""

import math

import numpy as np
import pytest
from measure_oracle import light_law, random_shares

import scfg
from grammars import BATTERY, branching, costs, mutual, unit_chain
from scfg import measure


def tolerance(tail):
    return 1e-9 + 1e4 * tail


@pytest.mark.parametrize("make", BATTERY)
def test_powered_sums_match_the_enumerated_law(make):
    """II.11(a): Y_k(s) = Σ_τ P(τ)^k, at orders above and below one."""
    p, law, tail = light_law(make)
    s = p.grammar.start
    for k in (1.0, 1.5, 2.0, 3.0):
        direct = sum(pr**k for _, pr in law)
        tol = tolerance(tail)
        assert measure.powered_sums(p, k)[s] == pytest.approx(direct, rel=tol, abs=tol)
    direct = sum(pr**0.9 for _, pr in law)  # light pricings keep Y finite well below one
    assert measure.powered_sums(p, 0.9)[s] == pytest.approx(direct, rel=100 * tolerance(tail))
    assert measure.collision_probability(p) == pytest.approx(sum(pr**2 for _, pr in law), rel=tolerance(tail))


@pytest.mark.parametrize("make", BATTERY)
def test_finite_at_orders_at_least_one(make):
    """II.11(b), (c): Y_k ∈ (0, 1] for k ≥ 1, Y_1 = 1, nonincreasing in k."""
    g = make()
    p = g.price()
    assert np.allclose(measure.powered_sums(p, 1).array, 1.0, rtol=1e-10)
    previous = None
    for k in (0.95, 1.0, 1.3, 2.0, 4.0, 10.0):
        Y = measure.powered_sums(p, k).array
        if k >= 1:
            assert np.all((Y > 0) & (Y <= 1 + 1e-12))
        if previous is not None:
            assert np.all(previous * (1 + 1e-10) >= Y)
        previous = Y


def test_below_the_critical_order_the_sums_diverge():
    p = branching().price(charge=scfg.UnitCharge())
    gamma_star = measure.discovery_exponent(p)
    assert math.isinf(measure.powered_sums(p, gamma_star - 0.01)["S"])
    assert math.isfinite(measure.powered_sums(p, gamma_star + 0.01)["S"])
    acyclic = scfg.Grammar.from_text('S -> A A | "c"\nA -> "x" | "y"').price()
    assert math.isfinite(measure.powered_sums(acyclic, -3.0)["S"])  # k_c = −∞ on an acyclic reach


def test_renyi_diversity_witness_W_II_10():
    """S → ⟨A⟩ | ε at charges (1, 2), A → a | b: eff_∞ = 2 < eff_2 = 8/3 < eff_1 = 2^{3/2}."""
    g = scfg.Grammar.from_text('S -> A | ε [cost=1]\nA -> "a" | "b"')
    p = g.price()
    assert measure.renyi_diversity(p, math.inf) == pytest.approx(2.0)
    assert measure.renyi_diversity(p, 2) == pytest.approx(8 / 3)
    assert measure.renyi_diversity(p, 1) == pytest.approx(2**1.5)
    for k in (0.5, 2.0, 3.0):
        Y = measure.powered_sums(p, k)["S"]
        assert Y - 2 ** (3 * (1 - k) / 2) == pytest.approx(2**-k * (2 ** ((1 - k) / 2) - 1) ** 2)


@pytest.mark.parametrize("make", BATTERY)
def test_renyi_diversities_are_ordered(make):
    """II.12(a): eff_∞ ≤ eff_2 ≤ eff_1; eff_∞ = 1/max_τ P(τ)."""
    p, law, _ = light_law(make)
    top = max(pr for _, pr in law)
    e_inf = measure.renyi_diversity(p, math.inf)
    assert e_inf == pytest.approx(1 / top, rel=1e-9)
    assert e_inf <= measure.renyi_diversity(p, 2) * (1 + 1e-12)
    assert measure.renyi_diversity(p, 2) <= measure.renyi_diversity(p, 1) * (1 + 1e-12)


def test_powered_matrix_pricing_form():
    g = costs()
    p = g.price(shares=random_shares(g, 2))
    P = p.probabilities.array
    for beta in (0.0, 0.4, 1.0, 2.5):
        direct = np.zeros((len(g.rules), len(g.rules)))
        np.add.at(direct, g.prod_rule, (P**beta)[:, None] * g.C)
        assert np.allclose(measure.powered_matrix(p, beta), direct, rtol=1e-12)
    assert np.allclose(measure.powered_matrix(p, 1.0), p.mean_matrix())


@pytest.mark.parametrize("make", [branching, mutual, unit_chain])
def test_expected_coinciding_pairs_against_draws(make):
    """II.13(a), (b), (c): 𝔼[coll_N] = C(N,2) Y_2, its variance, and repeats ≤ collisions."""
    p = make().price()
    N, batches = 30, 400
    rng = np.random.default_rng(9)
    pairs, repeats = [], []
    for _ in range(batches):
        draws = p.sample(N, seed=rng)
        counts = {}
        for d in draws:
            counts[d] = counts.get(d, 0) + 1
        coll = sum(c * (c - 1) // 2 for c in counts.values())
        pairs.append(coll)
        repeats.append(N - len(counts))
        assert repeats[-1] <= coll
    mean = measure.expected_coinciding_pairs(p, N)
    var = measure.coinciding_pairs_variance(p, N)
    assert mean == pytest.approx(N * (N - 1) / 2 * measure.collision_probability(p))
    assert abs(np.mean(pairs) - mean) < 5 * math.sqrt(var / batches)
    assert np.var(pairs) == pytest.approx(var, rel=0.35)


def test_coinciding_pairs_variance_exact_on_a_finite_law():
    """II.13(b) against the exact pair count law of N = 3 draws from a three-point law."""
    g = scfg.Grammar.from_text('S -> "a" | "b" [cost=1] | "c" [cost=2]')
    p = g.price()
    q = p.probabilities.array
    N = 3
    pairs = []
    for i in range(3):
        for j in range(3):
            for k in range(3):
                draw = (i, j, k)
                coll = sum(draw.count(x) * (draw.count(x) - 1) // 2 for x in set(draw))
                pairs.append((q[i] * q[j] * q[k], coll))
    mean = sum(w * c for w, c in pairs)
    var = sum(w * c * c for w, c in pairs) - mean**2
    assert measure.expected_coinciding_pairs(p, N) == pytest.approx(mean)
    assert measure.coinciding_pairs_variance(p, N) == pytest.approx(var)


def test_input_checks():
    p = branching().price()
    with pytest.raises(scfg.InvalidArgument):
        measure.expected_coinciding_pairs(p, -1)
    with pytest.raises(scfg.InvalidArgument):
        measure.renyi_diversity(p, -0.5)
    with pytest.raises(scfg.InvalidArgument):
        measure.powered_sums(p, math.nan)
