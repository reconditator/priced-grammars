"""G14 -- collisions among N independent draws.

Guarantee G14 (quoted):

    "The expected number of coinciding pairs among `N` independent draws is exactly `N(N−1)/2` times the collision
    probability, at every `N`; repeats never exceed collisions in every batch."

Chapter 4: II.13 (𝔼[coll_N] = C(N,2) Y_2(s) exactly; Var(coll_N) = C(N,2)(Y_2 - Y_2^2) + N(N-1)(N-2)(Y_3 - Y_2^2);
repeats N - U(N) <= coll_N in every batch, hence 𝔼[N - U(N)] <= N(N-1)/(2 eff_2) and the expected repeat fraction is
at most delta whenever N <= 2 delta eff_2 + 1); II.D22/II.45 (the cross collision system of two laws on one skeleton,
Y(R) = sum_p mu(p|R) mu'(p|R) prod_S Y(S)^{c_p(S)}: "a least solution in [0, 1] at every rule and its value at s is
<mu, mu'>"; "at mu = mu' it is Y_2").

Oracles (independent): the collision probability Y_2 = sum_tau P(tau)^2 by the explicit list of every derivation up to a size
cap (tail reported), by my iteration of the powered system from zero (II.11(a)) and by my counting sequence series sum_n S_n(2);
the expected pairs and their variance by EXACT enumeration of all N-tuples of draws on the finite (acyclic) grammars;
seeded Monte Carlo through `PricedGrammar.sample` on the cyclic ones (batches of draws, 5 standard errors).

"Repeats never exceed collisions in every batch" is checked on hundreds of batches (every battery shape). "Exactly at
every N" is checked INDEPENDENTLY only at N = 2..5 (exact enumeration of all N-tuples on the acyclic grammar) and at
N = 12 (Monte Carlo on six shapes): the library computes `expected_coinciding_pairs` as C(N,2) times its collision probability
(scfg/measure/powered.py), so the sweep over N = 2..400 re-checks only that index against my own Y_2. Every instance is THIN-TAILED
(NARROWER than the Lean, which holds at every priced law): random charges (ratio <= 25) and shares whose pricing has
spectral radius <= 0.5-0.8 (`moracle.make`; a shape with no such instance is skipped).
"""

import itertools
import math
from collections import Counter

import moracle as X
import numpy as np
import pytest

import scfg
from scfg import measure

SEEDS = range(3)


@pytest.mark.parametrize("seed", SEEDS)
def test_collision_probability_against_three_independent_oracles(grammar, seed):
    """II.D7, II.11(a), II.29(b): Y_2(s) = sum_tau P(tau)^2: power iteration, counting sequence series, and (small
    grammars) explicit enumeration."""
    g = grammar
    I = X.make(g, seed, rho_max=0.6)
    p = I.priced()
    s = g.start_index
    y2 = measure.collision_probability(p)
    assert y2 == pytest.approx(X.powered_sums_iter(g, I.P, 2.0)[0][s], rel=1e-10)
    assert p.collision_probability() == pytest.approx(y2, rel=1e-14)
    F = X.size_strata(g, I.P, 2.0, 70)[s]
    assert F.sum() == pytest.approx(y2, rel=1e-7)
    assert 0 < y2 <= 1
    for r, name in enumerate(g.rules):          # from every start
        assert measure.collision_probability(p, start=name) == pytest.approx(X.powered_sums_iter(g, I.P, 2.0)[0][r], rel=1e-10)
    assert measure.renyi_diversity(p, 2.0) == pytest.approx(1 / y2, rel=1e-10)


@pytest.mark.parametrize("name", ["acyclic", "right_linear", "left_linear", "middle_linear", "branching", "ternary",
                                  "mutual_linear", "epsilon"])
def test_collision_probability_by_explicit_enumeration(name):
    import grammars as G
    g = getattr(G, name)()
    for seed in range(10):
        I = X.make(g, seed, rho_max=0.5)
        counts, _ = X.all_derivations(g, g.start_index, 14)
        prob = np.exp(counts @ np.log(I.P))
        if 1 - prob.sum() < 1e-6:
            break
    else:
        pytest.skip("no instance with a small enough tail")
    assert measure.collision_probability(I.priced()) == pytest.approx(float(np.sum(prob**2)), abs=2e-6)


@pytest.mark.parametrize("seed", SEEDS)
def test_cross_collision_is_the_least_solution_of_the_cross_system(grammar, seed):
    """II.45: <mu, mu'> from every start equals my iteration from zero of Y(R) = sum_p mu mu' prod_S Y(S)^c (two random
    pricings, different charges and shares); in [0, 1]; symmetric; = collision_probability at mu' = mu; the certified bracket
    contains it; Cauchy-Schwarz <mu, mu'>^2 <= Y_2(mu) Y_2(mu')."""
    g = grammar
    A, B = X.make(g, seed, rho_max=0.6), X.make(g, seed + 500, rho_max=0.6)
    p, q = A.priced(), B.priced()
    Y, status = X.powered_sums_iter(g, A.P * B.P, 1.0)
    assert status == "finite"
    for r, name in enumerate(g.rules):
        c = measure.cross_collision(p, q, start=name)
        assert c == pytest.approx(Y[r], rel=1e-10)
        assert 0 < c <= 1
        assert measure.cross_collision(q, p, start=name) == pytest.approx(c, rel=1e-12)
        lo, hi = measure.cross_collision_bracket(p, q, start=name)
        assert lo <= c <= hi and hi - lo <= 1e-9 * c
        assert measure.cross_collision(p, p, start=name) == pytest.approx(measure.collision_probability(p, start=name), rel=1e-12)
        assert c**2 <= measure.collision_probability(p, start=name) * measure.collision_probability(q, start=name) * (1 + 1e-12)


@pytest.mark.parametrize("name", ["acyclic", "right_linear", "middle_linear", "branching", "mutual_linear", "epsilon"])
def test_cross_collision_by_explicit_enumeration(name):
    """II.D22: <mu, mu'> = sum_tau mu(tau) mu'(tau) over the explicit list of derivations (thin tails)."""
    import grammars as G
    g = getattr(G, name)()
    for seed in range(12):
        A, B = X.make(g, seed, rho_max=0.5), X.make(g, seed + 900, rho_max=0.5)
        counts, _ = X.all_derivations(g, g.start_index, 14)
        pa, pb = np.exp(counts @ np.log(A.P)), np.exp(counts @ np.log(B.P))
        if 1 - pa.sum() < 1e-6 and 1 - pb.sum() < 1e-6:
            break
    else:
        pytest.skip("no instance with a small enough tail")
    assert measure.cross_collision(A.priced(), B.priced()) == pytest.approx(float(pa @ pb), abs=2e-6)


@pytest.mark.parametrize("seed", SEEDS)
def test_expected_pairs_is_binomial_times_the_collision_probability_at_every_N(grammar, seed):
    """II.13(a): the library's 𝔼[coll_N] is C(N,2) Y_2 with Y_2 from my own powered-sum iteration, N = 2..400, from every
    start (the library forms the product itself, so this re-checks its Y_2; the law-level identity is checked by
    enumeration and Monte Carlo below)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    y2 = X.powered_sums_iter(g, I.P, 2.0)[0]
    for r, name in enumerate(g.rules):
        for N in list(range(2, 41)) + [100, 399, 400, 10_000]:
            got = measure.expected_coinciding_pairs(p, N, start=name)
            assert got == pytest.approx(N * (N - 1) / 2 * y2[r], rel=1e-10)
        # raising ln eff_2 by ln K divides the expected collision rate by K: consistency of the two readings
        assert measure.expected_coinciding_pairs(p, 2, start=name) == pytest.approx(
            1.0 / measure.renyi_diversity(p, 2.0, start=name), rel=1e-10)


def _exact_pair_moments(probs, N):
    """Exact mean and variance of coll_N for N i.i.d. draws from a finite law, by enumerating all N-tuples."""
    items = list(range(len(probs)))
    mean = 0.0
    sq = 0.0
    for tup in itertools.product(items, repeat=N):
        pr = 1.0
        for i in tup:
            pr *= probs[i]
        c = sum(v * (v - 1) // 2 for v in Counter(tup).values())
        mean += pr * c
        sq += pr * c * c
    return mean, sq - mean * mean


def test_expected_pairs_and_variance_exact_on_a_finite_law():
    """II.13(a), (b) by EXACT enumeration of all N-tuples: the acyclic grammar has 7 derivations (S -> A B | c)."""
    import grammars as G
    g = G.acyclic()
    for seed in range(3):
        I = X.make(g, seed)
        p = I.priced()
        counts, _ = X.all_derivations(g, 0, 8)
        probs = np.exp(counts @ np.log(I.P))
        assert len(probs) == 7 and probs.sum() == pytest.approx(1.0, abs=1e-12)
        for N in (2, 3, 4, 5):
            mean, var = _exact_pair_moments(probs, N)
            assert measure.expected_coinciding_pairs(p, N) == pytest.approx(mean, rel=1e-10)
            assert measure.coinciding_pairs_variance(p, N) == pytest.approx(var, rel=1e-9, abs=1e-12)


@pytest.mark.parametrize("name", ["acyclic", "right_linear", "branching", "mutual", "costs", "unit_chain"])
def test_monte_Carlo_mean_and_variance_of_coinciding_pairs(name):
    """II.13(a), (b) by simulation: the mean (and variance) of coll_N over many seeded batches match
    C(N,2) Y_2 and the (Y_2, Y_3) formula, within 5 standard errors."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 1, rho_max=0.6, equal_shares=True)
    p = I.priced()
    y2 = measure.collision_probability(p)
    N, B = 12, 4000
    rng = np.random.default_rng(2024)
    colls = np.empty(B)
    for b in range(B):
        batch = p.sample(N, seed=rng)
        colls[b] = sum(v * (v - 1) // 2 for v in Counter(batch).values())
    se = colls.std(ddof=1) / math.sqrt(B)
    assert abs(colls.mean() - measure.expected_coinciding_pairs(p, N)) <= 5 * se + 1e-12
    var_formula = measure.coinciding_pairs_variance(p, N)
    c4 = np.mean((colls - colls.mean()) ** 4)
    se_var = math.sqrt(max(c4 - colls.var(ddof=1) ** 2, 0.0) / B)
    assert abs(colls.var(ddof=1) - var_formula) <= 5 * se_var + 1e-12
    # the formula in terms of Y_2, Y_3
    y3 = measure.powered_sums(p, 3.0)[g.rules[g.start_index]]
    want = N * (N - 1) / 2 * (y2 - y2**2) + N * (N - 1) * (N - 2) * (y3 - y2**2)
    assert var_formula == pytest.approx(want, rel=1e-9)


@pytest.mark.parametrize("seed", range(2))
def test_repeats_never_exceed_collisions_in_every_batch(grammar, seed):
    """II.13(c): in EVERY batch, N - U(N) <= coll_N. 150 batches per instance at several N, every battery shape."""
    g = grammar
    I = X.make(g, seed, rho_max=0.8)
    p = I.priced()
    rng = np.random.default_rng(seed + 5)
    for N in (3, 8, 30):
        for _ in range(50):
            batch = p.sample(N, seed=rng)
            cnt = Counter(batch)
            coll = sum(v * (v - 1) // 2 for v in cnt.values())
            repeats = N - len(cnt)
            assert repeats <= coll
            assert repeats >= 0


@pytest.mark.parametrize("name", ["acyclic", "right_linear", "mutual_linear", "unit_chain", "ternary"])
def test_expected_repeat_fraction_bound(name):
    """II.13(c): 𝔼[N - U(N)] <= N(N-1)/(2 eff_2), so the expected repeat fraction is <= delta whenever
    N <= 2 delta eff_2 + 1. Monte Carlo of the repeat fraction at the largest admissible N >= 2, for delta in {0.05, 0.2,
    0.5} (skipped, not passed, when none is admissible);
    5 standard errors above the bound."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 3, rho_max=0.7, equal_shares=True)
    p = I.priced()
    eff2 = measure.renyi_diversity(p, 2.0)
    rng = np.random.default_rng(77)
    checked = 0
    for delta in (0.05, 0.2, 0.5):
        N = int(math.floor(2 * delta * eff2 + 1))
        if N < 2 or N > 500:
            continue
        checked += 1
        B = 600
        rep = np.array([N - len(set(p.sample(N, seed=rng))) for _ in range(B)], dtype=float)
        assert rep.mean() <= N * (N - 1) / (2 * eff2) + 5 * rep.std(ddof=1) / math.sqrt(B) + 1e-12
        assert rep.mean() / N <= delta + 5 * rep.std(ddof=1) / (N * math.sqrt(B)) + 1e-12
    if checked == 0:
        pytest.skip(f"no delta in (0.05, 0.2, 0.5) gives an admissible N in [2, 500] (eff_2 = {eff2:.3g})")


def test_collisions_on_a_uniform_finite_law_are_exact():
    """A concrete exact case: S -> a | b | c at equal charges is uniform on 3: Y_2 = 1/3, eff_2 = 3, 𝔼[coll_N] = C(N,2)/3."""
    g = scfg.Grammar.from_text('S -> "a" | "b" | "c"')
    p = g.price(charge=[1.0, 1.0, 1.0])
    assert measure.collision_probability(p) == pytest.approx(1 / 3, abs=1e-14)
    for N in (2, 3, 10, 1000):
        assert measure.expected_coinciding_pairs(p, N) == pytest.approx(N * (N - 1) / 6, rel=1e-13)
