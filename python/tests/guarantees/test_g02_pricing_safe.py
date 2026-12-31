"""G2 — the pricing output is proper, strictly positive and subcritical.

Guarantee G2 (quoted):

    "The pricing output is proper, strictly positive and subcritical."

(I.13 adds the shape of the argument: P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p)); the mean matrix
M(R,S) = sum_p P(p|R) c_p(S); rho(M) <= 1 - min_R d(R)/Γ̄(R) < 1 with d(R) = sum_p P(p|R) gamma(p).)

Checked on every shape of the battery at random positive charges (ratios 1e-3..1e3, and 1e-6..1e6 for
the extreme tests) and random share vectors (seeded, equal shares included, near-closed-face shares
included). "For every" is checked on many random instances, not proved. Probabilities, mean matrix and
spectral radius are recomputed by `oracle.py` from Γ̄ (itself solved by the oracle).

Witnesses of the kind of VI.15(c) (whose pair, of radii 1.1 and 1.8, is tested in test_g44_share_mixing.py) appear as
tests: two subcritical assignments (rho = 0.85
each) whose midpoint has rho = 1.0625 and whose per-rule assembly has 1.7, against which every convex combination /
assembly of SHARE vectors prices subcritical.
"""

import numpy as np
import oracle as O
import pytest

import scfg


def instances(g, n=6, lo=1e-3, hi=1e3, spread=1.5, seed=0):
    rng = np.random.default_rng(seed)
    yield np.ones(len(g.productions)) * 1.0, np.ones(len(g.productions))      # unit charge, equal shares
    yield 1.0 + g.cost, np.ones(len(g.productions))                           # the default pricing
    for _ in range(n):
        yield O.random_charge(g, rng, lo, hi), O.random_shares(g, rng, spread)


def test_default_pricing_is_safe(grammar):
    p = grammar.price()
    P = p.probabilities.array
    assert np.all(P > 0)
    assert np.allclose(np.bincount(grammar.prod_rule, P), 1.0, atol=1e-12)
    assert p.spectral_radius() < 1.0


def test_proper_positive_subcritical_at_random_charges_and_shares(grammar):
    g = grammar
    for gamma, m in instances(g):
        p = g.price(charge=gamma, shares=m)
        P = p.probabilities.array
        assert np.all(P <= 1 + 1e-15)
        assert np.all(P > 0)
        assert np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-11)          # proper
        gbar = O.solve_fixed_point(g, gamma, m)
        P2, gbar_prod = O.output(g, gamma, m, gbar)
        assert O.rel(P, P2) < 1e-8                                                  # P = m Γ̄ / (n Γ̄(·))
        r = O.rho(O.mean_matrix(g, P))
        assert r < 1.0                                                              # subcritical (mine)
        assert p.spectral_radius() == pytest.approx(r, abs=1e-9)                    # library agrees
        assert np.allclose(p.mean_matrix(), O.mean_matrix(g, P2), rtol=1e-7, atol=1e-10)


def test_extreme_charge_ratios_and_extreme_shares(grammar):
    g = grammar
    rng = np.random.default_rng(5)
    for spread in (3.0, 5.0):
        gamma = O.random_charge(g, rng, 1e-6, 1e6)
        m = O.random_shares(g, rng, spread)
        p = g.price(charge=gamma, shares=m)
        P = p.probabilities.array
        assert np.all(P > 0) and np.all(np.isfinite(P))
        assert np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-9)
        assert O.rho(O.mean_matrix(g, P)) < 1.0
        assert p.spectral_radius() < 1.0


@pytest.mark.parametrize("eps", [1e-1, 1e-2, 1e-3])
def test_shares_near_a_closed_face_stay_subcritical(grammar, eps):
    """Shares pushed towards a face (all of a rule's mass on one production, eps on the rest)."""
    g = grammar
    rng = np.random.default_rng(int(1 / eps))
    w = np.full(len(g.productions), eps)
    for r in range(len(g.n)):
        idx = np.flatnonzero(g.prod_rule == r)
        w[rng.choice(idx)] = 1.0
    m = O.normalise_shares(g, w)
    assert np.all(m > 0)
    p = g.price(shares=m)
    assert np.all(p.probabilities.array > 0)
    assert p.spectral_radius() < 1.0


def test_probabilities_satisfy_the_share_proportional_identity(grammar):
    """I.13(a): P(p|R) Γ̄(p) = m_p Γ̄(R) / n_R and sum_p P Γ̄(·) = Γ̄(R)."""
    g = grammar
    for gamma, m in instances(g, n=3, seed=2):
        p = g.price(charge=gamma, shares=m)
        P, gbar_prod, gbar = p.probabilities.array, p.solved_charge_through.array, p.solved_charge.array
        assert O.rel(P * gbar_prod, m * gbar[g.prod_rule] / g.n[g.prod_rule]) < 1e-9
        assert O.rel(np.bincount(g.prod_rule, P * gbar_prod), gbar) < 1e-9
        assert O.rel(gbar_prod, gamma + g.C @ gbar) < 1e-9


def test_subcriticality_certificate_bound(grammar):
    """I.13(c): rho(M) <= 1 - min_R d(R)/Γ̄(R) <= 1 - γ_min / max Γ̄ < 1, d(R) = sum_p P gamma."""
    g = grammar
    for gamma, m in instances(g, n=4, seed=3):
        p = g.price(charge=gamma, shares=m)
        P, gbar = p.probabilities.array, p.solved_charge.array
        d = np.bincount(g.prod_rule, P * gamma)
        r = O.rho(O.mean_matrix(g, P))
        bound = 1 - np.min(d / gbar)
        assert r <= bound + 1e-9
        assert bound <= 1 - gamma.min() / gbar.max() + 1e-12
        assert d.min() >= gamma.min() * (1 - 1e-12)
        cert = p.certificate()
        assert cert.spectral_radius == pytest.approx(r, abs=1e-9)
        assert cert.subcriticality_bound == pytest.approx(bound, abs=1e-8)
        assert cert.subcriticality_bound < 1.0
        assert cert.least_charge == pytest.approx(gamma.min())


def test_probability_lower_bound(grammar):
    """I.13(d): P(p|R) >= m_p γ_min / (n_R max_q Γ̄(q))."""
    g = grammar
    for gamma, m in instances(g, n=3, seed=4):
        p = g.price(charge=gamma, shares=m)
        P, gbar_prod = p.probabilities.array, p.solved_charge_through.array
        gbar_prod_max_rule = np.array([gbar_prod[g.prod_rule == r].max() for r in range(len(g.n))])
        assert np.all(m * gamma.min() / (g.n[g.prod_rule] * gbar_prod_max_rule[g.prod_rule]) * (1 - 1e-12) <= P)


def test_derivations_terminate_under_the_pricing(grammar):
    """Subcritical => every derivation finishes: 200 draws from each rule all return finite trees."""
    g = grammar
    rng = np.random.default_rng(8)
    p = g.price(charge=O.random_charge(g, rng), shares=O.random_shares(g, rng))
    for rule in g.rules:
        draws = p.sample(100, seed=1, rule=rule)
        assert len(draws) == 100 and all(d.size >= 1 for d in draws)


def test_deterministic_given_the_same_instance(grammar):
    gamma = O.random_charge(grammar, np.random.default_rng(1))
    a = grammar.price(charge=gamma).probabilities.array
    b = grammar.price(charge=gamma).probabilities.array
    assert np.array_equal(a, b)


# ------------------------------------------------------------- mixing and assembling probability rows is not safe
MID = 'A -> B B | "x"\nB -> A A | "y"'


def _law(a, b):
    return {"A": [a, 1 - a], "B": [b, 1 - b]}


def _arr(g, law):
    return np.concatenate([law[r] for r in g.rules])


def test_witness_midpoint_of_subcritical_probability_assignments_is_supercritical():
    """A witness of the kind of VI.15(c) (whose pair gives 1.1 and 1.8, tested in test_g44): two
    subcritical assignments at rho = 0.85 whose midpoint has rho > 1 (here 1.0625), and a per-rule assembly from the
    two sources with rho = 1.7."""
    g = scfg.Grammar.from_text(MID)
    Q1, Q2 = _arr(g, _law(0.85, 0.2125)), _arr(g, _law(0.2125, 0.85))
    assert O.rho(O.mean_matrix(g, Q1)) == pytest.approx(0.85)
    assert O.rho(O.mean_matrix(g, Q2)) == pytest.approx(0.85)
    assert O.rho(O.mean_matrix(g, (Q1 + Q2) / 2)) == pytest.approx(1.0625)
    assembled = _arr(g, {"A": _law(0.85, 0.85)["A"], "B": _law(0.85, 0.85)["B"]})
    assert O.rho(O.mean_matrix(g, assembled)) == pytest.approx(1.7)
    for bad in ((Q1 + Q2) / 2, assembled):                      # and IMPORT's test refuses both
        with pytest.raises(scfg.Refused):
            g.import_probabilities(O.law_dict(g, bad))


def test_witness_share_combinations_of_the_same_two_laws_are_safe():
    """The same two laws read through the chart: every convex combination of their SHARES, and every
    per-rule assembly of their shares, prices to a subcritical grammar at every charge."""
    g = scfg.Grammar.from_text(MID)
    Q1, Q2 = _arr(g, _law(0.85, 0.2125)), _arr(g, _law(0.2125, 0.85))
    ones = np.ones(len(g.productions))
    m1 = O.read_off(g, ones, Q1)
    m2 = O.read_off(g, ones, Q2)
    assert O.rel(g.import_probabilities(O.law_dict(g, Q1), charge=scfg.UnitCharge()).shares.array, m1) < 1e-9
    rng = np.random.default_rng(0)
    for alpha in np.linspace(0, 1, 11):
        for gamma in (ones, O.random_charge(g, rng), O.random_charge(g, rng, 1e-6, 1e6)):
            m = alpha * m1 + (1 - alpha) * m2
            assert np.allclose(np.bincount(g.prod_rule, m), g.n)
            assert g.price(charge=gamma, shares=m).spectral_radius() < 1.0
    ia, _ = g.prod_rule == 0, g.prod_rule == 1                 # A's row from the first, B's from the second
    for left, right in ((m1, m2), (m2, m1)):
        m = np.where(ia, left, right)
        assert g.price(charge=ones, shares=m).spectral_radius() < 1.0


# ------------------------------------------------------------------------------------------ the real grammars
def test_real_grammars_price_proper_positive_subcritical(real_grammar):
    """G2 on c / java / python / plsql: the default and a random charge-and-shares pricing, against my own solve."""
    g = real_grammar
    p = g.price()
    P = p.probabilities.array
    assert np.all(P > 0) and np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-11)
    assert 0 < p.spectral_radius() < 1.0
    rng = np.random.default_rng(7)
    gamma, m = O.random_charge(g, rng, 1e-2, 1e2), O.random_shares(g, rng, 1.0)
    q = g.price(charge=gamma, shares=m)
    Q = q.probabilities.array
    assert np.all(Q > 0) and np.allclose(np.bincount(g.prod_rule, Q), 1.0, atol=1e-10)
    gbar = O.solve_fixed_point(g, gamma, m)
    Q2, _ = O.output(g, gamma, m, gbar)
    assert O.rel(Q, Q2) < 1e-7                                    # P = m Γ̄ / (n Γ̄(·)), from my own Γ̄
    r = O.rho(O.mean_matrix(g, Q2))
    assert r < 1.0
    assert q.spectral_radius() == pytest.approx(r, abs=1e-8)
