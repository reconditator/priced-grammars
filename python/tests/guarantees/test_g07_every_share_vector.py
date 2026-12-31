"""G7 — every share vector prices to a proper, strictly positive, subcritical grammar with Γ̄ its solved
charge, which is its expected charge.

Guarantee G7 (quoted):

    "Every share vector prices to a proper, strictly positive, subcritical grammar with `Γ̄` its solved charge,
    which is its expected charge."

(Share vectors are closed under convex combination, per-rule assembly and softmax parametrisation, so mixing,
smoothing, damping, tuning and every chart-defined operation are safe by construction.)

Clauses and how they are checked ("every share vector" is checked on many seeded random vectors, including
extreme and near-face ones, never proved):
  * proper / strictly positive / subcritical: recomputed from the oracle's own Γ̄ (oracle.py);
  * "Γ̄ its solved charge, which is its expected charge": MONTE CARLO. Derivations are drawn with `PricedGrammar.sample`
    and their accumulated charge `sum of gamma over the nodes` (computed here from the tree, not by the
    library's `accumulated_charge`) is averaged; the mean must lie within 4.5 standard errors of Γ̄(R), at
    every rule R (sampling from that rule). The oracle's linear identity Γ̄ = d + M Γ̄ is checked too;
  * closure under convex combination, per-rule assembly and softmax parametrisation of the shares.

Floating-point limit (not a failure): once a share is ~1e-20 the pricing is within rounding of a non-productive
face and rho rounds to 1.0, so the softmax test requires shares >= 1e-9.
"""

import numpy as np
import oracle as O
import pytest

import scfg

N_MC = 4000


def tree_charge(d, gamma_of):
    """Sum of the charges at the nodes of a derivation, iteratively (no recursion)."""
    total, stack = 0.0, [d]
    while stack:
        n = stack.pop()
        total += gamma_of[(n.production.rule, n.production.index)]
        stack.extend(n.children)
    return total


def check_safe(g, gamma, m):
    p = g.price(charge=gamma, shares=m)
    P = p.probabilities.array
    assert np.all(P > 0)
    assert np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-10)
    assert O.rho(O.mean_matrix(g, P)) < 1.0
    assert p.spectral_radius() < 1.0
    return p


@pytest.mark.parametrize("seed", range(4))
def test_safe_at_every_random_share_vector_and_charge(grammar, seed):
    g = grammar
    rng = np.random.default_rng(300 + seed)
    for spread in (0.5, 1.5, 4.0):
        check_safe(g, O.random_charge(g, rng), O.random_shares(g, rng, spread))


@pytest.mark.parametrize("seed", range(3))
def test_expected_charge_satisfies_the_linear_system(grammar, seed):
    """I.13(b): the solved charges solve y = d + M y with d(R) = sum_p P(p|R) gamma(p) >= γ_min."""
    g = grammar
    rng = np.random.default_rng(400 + seed)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 2.0)
    p = g.price(charge=gamma, shares=m)
    P, gbar = p.probabilities.array, p.solved_charge.array
    d = np.bincount(g.prod_rule, P * gamma)
    assert O.rel(gbar, d + O.mean_matrix(g, P) @ gbar) < 1e-8
    assert np.all(d >= gamma.min() * (1 - 1e-12))
    # and it equals the linear-solve expected charge of the law (an independent reading of "expected")
    assert O.rel(gbar, O.expected_charge_of_law(g, gamma, P)) < 1e-7


def test_expected_charge_is_the_expected_accumulated_charge_monte_carlo(grammar):
    """For every rule R, the mean over N derivations drawn from R of the summed node charges is Γ̄(R)."""
    g = grammar
    rng = np.random.default_rng(21)
    gamma = O.random_charge(g, rng, 0.2, 5.0)
    m = O.random_shares(g, rng, 1.0)
    p = g.price(charge=gamma, shares=m)
    gamma_of = {(pr.rule, pr.index): gamma[i] for i, pr in enumerate(g.productions)}
    gbar = p.solved_charge.array
    for r, rule in enumerate(g.rules):
        draws = p.sample(N_MC, seed=1234 + r, rule=rule)
        vals = np.array([tree_charge(d, gamma_of) for d in draws])
        se = vals.std(ddof=1) / np.sqrt(len(vals))
        assert abs(vals.mean() - gbar[r]) <= 4.5 * se + 1e-12 * gbar[r], (rule, vals.mean(), gbar[r], se)


def test_expected_charge_is_the_expected_size_at_the_unit_charge_monte_carlo(grammar):
    g = grammar
    rng = np.random.default_rng(22)
    m = O.random_shares(g, rng, 1.0)
    p = g.price(charge=scfg.UnitCharge(), shares=m)
    sizes = np.array([d.size for d in p.sample(N_MC, seed=5)])
    se = sizes.std(ddof=1) / np.sqrt(len(sizes))
    assert abs(sizes.mean() - p.solved_charge[g.rules[g.start_index]]) <= 4.5 * se + 1e-12


def test_sampled_production_frequencies_match_the_pricing_output(grammar):
    """The law drawn is the pricing output: the root production's frequency is P(.|start)."""
    g = grammar
    rng = np.random.default_rng(23)
    p = g.price(charge=O.random_charge(g, rng, 0.2, 5.0), shares=O.random_shares(g, rng))
    start = g.rules[g.start_index]
    row = p.probabilities.row(start)
    draws = p.sample(N_MC, seed=9)
    counts = np.bincount([d.production.index for d in draws], minlength=len(row))
    se = np.sqrt(row * (1 - row) / N_MC)
    assert np.all(np.abs(counts / N_MC - row) <= 4.5 * se + 1e-12)


# ------------------------------------------------------------------------------- closure properties
def test_closed_under_convex_combination_of_shares(grammar):
    g = grammar
    rng = np.random.default_rng(31)
    m1, m2 = O.random_shares(g, rng, 3.0), O.random_shares(g, rng, 3.0)
    for alpha in (0.0, 0.1, 0.5, 0.9, 1.0):
        m = alpha * m1 + (1 - alpha) * m2
        assert np.allclose(np.bincount(g.prod_rule, m), g.n)
        check_safe(g, O.random_charge(g, rng), m)


def test_closed_under_per_rule_assembly(grammar):
    g = grammar
    rng = np.random.default_rng(32)
    m1, m2 = O.random_shares(g, rng, 3.0), O.random_shares(g, rng, 3.0)
    pick = rng.random(len(g.n)) < 0.5
    m = np.where(pick[g.prod_rule], m1, m2)
    assert np.allclose(np.bincount(g.prod_rule, m), g.n)
    check_safe(g, O.random_charge(g, rng), m)


def test_closed_under_softmax_parametrisation(grammar):
    """m = n_R softmax(z) per rule, z unconstrained real, however large."""
    g = grammar
    rng = np.random.default_rng(33)
    for scale in (0.1, 1.0, 3.0, 6.0):
        z = rng.normal(0, scale, len(g.productions))
        e = np.exp(z - z.max())
        m = O.normalise_shares(g, e)
        # float64 cannot hold rho < 1 once a share is ~1e-20 (the pricing is then within rounding of the
        # non-productive face: the mathematics is strict, the floats are not), so require shares >= 1e-9
        if m.min() >= 1e-9:
            check_safe(g, O.random_charge(g, rng), m)


def test_a_share_vector_is_accepted_in_every_documented_form(grammar):
    g = grammar
    rng = np.random.default_rng(34)
    m = O.random_shares(g, rng)
    by_rule = O.shares_dict(g, m)
    by_prod = {pr.key: float(m[i]) for i, pr in enumerate(g.productions)}
    a = g.price(shares=m).probabilities.array
    assert np.allclose(g.price(shares=by_rule).probabilities.array, a, rtol=1e-12)
    assert np.allclose(g.price(shares=by_prod).probabilities.array, a, rtol=1e-12)


def test_invalid_shares_are_refused_not_priced(grammar):
    g = grammar
    bad = np.ones(len(g.productions))
    bad[0] += 0.5                                          # sums to the wrong total
    with pytest.raises(scfg.ScfgError):
        g.price(shares=bad)
    neg = np.ones(len(g.productions))
    if g.n[0] > 1:
        neg[0], neg[1] = -0.5, g.n[0] + 0.5                # negative entry, right sum
        with pytest.raises(scfg.ScfgError):
            g.price(shares=neg)


def test_nonpositive_charge_is_refused(grammar):
    g = grammar
    gamma = np.ones(len(g.productions))
    gamma[0] = 0.0
    with pytest.raises(scfg.ScfgError):
        g.price(charge=gamma)


# ------------------------------------------------------------------------------------------ the real grammars
@pytest.mark.parametrize("seed", range(2))
def test_real_grammars_every_share_vector_is_safe_and_expected_charge_solves_the_system(real_grammar, seed):
    """G7 on c / java / python / plsql: random charges and shares are safe, and Γ̄ = d + M Γ̄ (I.13(b))."""
    g = real_grammar
    rng = np.random.default_rng(800 + seed)
    gamma, m = O.random_charge(g, rng, 1e-2, 1e2), O.random_shares(g, rng, 1.5)
    p = check_safe(g, gamma, m)
    P, gbar = p.probabilities.array, p.solved_charge.array
    d = np.bincount(g.prod_rule, P * gamma)
    assert O.rel(gbar, d + O.mean_matrix(g, P) @ gbar) < 1e-8


def test_real_grammars_expected_charge_is_the_expected_accumulated_charge_at_the_start_monte_carlo(real_grammar):
    """G7 clause 'Γ̄ its solved charge, which is its expected charge', at the start rule, by Monte Carlo (4.5
    standard errors)."""
    g = real_grammar
    rng = np.random.default_rng(21)
    gamma, m = O.random_charge(g, rng, 0.2, 5.0), O.random_shares(g, rng, 1.0)
    p = g.price(charge=gamma, shares=m)
    gamma_of = {(pr.rule, pr.index): gamma[i] for i, pr in enumerate(g.productions)}
    r = g.start_index
    draws = p.sample(1500, seed=99, rule=g.rules[r])
    vals = np.array([tree_charge(d, gamma_of) for d in draws])
    se = vals.std(ddof=1) / np.sqrt(len(vals))
    assert abs(vals.mean() - p.solved_charge.array[r]) <= 4.5 * se
