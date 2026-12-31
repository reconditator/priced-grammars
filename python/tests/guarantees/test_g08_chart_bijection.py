"""G8 — the chart is a bijection between share vectors and strictly positive subcritical laws.

Guarantee G8 (quoted):

    "The chart is a bijection from share vectors onto the proper, strictly positive, subcritical laws, with the
    explicit read-off of I.D12 and equal shares at the pricing."

(I.D12: the inverse sends a strictly positive subcritical proper Q to
m_p = n_R * Q(p|R) * Γ̄^γ_Q(p) / Γ̄^γ_Q(R), Γ̄^γ_Q the expected charge of Q, Γ̄^γ_Q(p) = gamma(p) +
sum_S c_p(S) Γ̄^γ_Q(S). Chapter 2, I.21: the bijection holds at EVERY charge; change of chart
chi_{g'}^{-1}(Q)_p = m_p (Γ̄'(p)/Γ̄(p)) (Γ̄(R)/Γ̄'(R)); the chart is a real-analytic diffeomorphism.)

Clauses and checks, on every shape of the battery at random charges (1e-3..1e3), random shares:
  * INJECTIVE / left inverse: price at m, then read the output through MY inverse formula: m comes back; and
    through the library's IMPORT (`import_probabilities`): the same m;
  * SURJECTIVE / right inverse: a random strictly positive subcritical law Q (my generator, rejection on my
    spectral radius) -> m := my inverse; the library prices m back to exactly Q; and the library's own import of
    Q returns m. The resulting shares are positive and sum to n_R;
  * the inverse is the explicit formula: the library's import equals the formula;
  * equal shares at the pricing: the equal-share pricing's inverse is all ones;
  * onto exactly the subcritical laws: critical and supercritical laws are refused (no preimage), at several
    charges;
  * different charges: the same Q has different shares by the change-of-chart formula, which is checked by my
    own computation of Γ̄' and Γ̄'(·) (I.21(b));
  * regularity: at random points the finite-difference Jacobian of m -> P restricted to the share simplex has
    full column rank (local diffeomorphism), and a small cube of shares maps to distinct laws (injective);
  * "for every": random instances, not a proof.
"""

import numpy as np
import oracle as O
import pytest

import scfg


def instance(g, seed, spread=1.2):
    rng = np.random.default_rng(900 + seed)
    return O.random_charge(g, rng), O.random_shares(g, rng, spread)


@pytest.mark.parametrize("seed", range(4))
def test_left_inverse_my_formula_recovers_the_shares(grammar, seed):
    g = grammar
    gamma, m = instance(g, seed)
    P = g.price(charge=gamma, shares=m).probabilities.array
    m_back = O.read_off(g, gamma, P)
    assert m_back is not None
    assert O.rel(m_back, m) < 1e-7


@pytest.mark.parametrize("seed", range(4))
def test_left_inverse_through_the_library_door(grammar, seed):
    g = grammar
    gamma, m = instance(g, seed)
    P = g.price(charge=gamma, shares=m).probabilities.array
    imp = g.import_probabilities(O.law_dict(g, P), charge=gamma)
    assert O.rel(imp.shares.array, m) < 1e-6
    assert O.rel(imp.probabilities.array, P) < 1e-8


@pytest.mark.parametrize("seed", range(5))
def test_right_inverse_every_random_subcritical_law_is_priced_back(grammar, seed):
    g = grammar
    rng = np.random.default_rng(950 + seed)
    Q = O.random_subcritical_law(g, rng, sharp=0.7)
    if Q is None:
        pytest.skip("no subcritical law found by rejection")
    gamma = O.random_charge(g, rng)
    m = O.read_off(g, gamma, Q)
    assert np.all(m > 0)
    assert np.allclose(np.bincount(g.prod_rule, m), g.n, rtol=1e-9)           # a share vector
    back = g.price(charge=gamma, shares=m).probabilities.array
    assert O.rel(back, Q) < 1e-6                                              # chi(chi^{-1} Q) = Q
    imp = g.import_probabilities(O.law_dict(g, Q), charge=gamma)
    assert O.rel(imp.shares.array, m) < 1e-6                                  # the library inverse = I.D12
    assert O.rel(imp.probabilities.array, Q) < 1e-8


def test_library_inverse_is_the_explicit_formula_at_the_unit_charge(grammar):
    g = grammar
    rng = np.random.default_rng(3)
    Q = O.random_subcritical_law(g, rng)
    if Q is None:
        pytest.skip("no subcritical law found")
    ones = np.ones(len(g.productions))
    gbar_unit = O.expected_charge_of_law(g, ones, Q)                                  # expected size
    formula = g.n[g.prod_rule] * Q * (ones + g.C @ gbar_unit) / gbar_unit[g.prod_rule]
    got = g.import_probabilities(O.law_dict(g, Q), charge=scfg.UnitCharge()).shares.array
    assert O.rel(got, formula) < 1e-8


def test_equal_shares_at_the_pricing(grammar):
    g = grammar
    rng = np.random.default_rng(4)
    for gamma in (1.0 + g.cost, O.random_charge(g, rng)):
        P = g.price(charge=gamma).probabilities.array
        assert O.rel(O.read_off(g, gamma, P), np.ones(len(P))) < 1e-8
        assert np.allclose(g.import_probabilities(O.law_dict(g, P), charge=gamma).shares.array, 1.0, rtol=1e-7)


def test_the_chart_is_injective_distinct_shares_give_distinct_laws(grammar):
    g = grammar
    if np.all(g.n == 1):
        pytest.skip("a single share vector")
    rng = np.random.default_rng(6)
    gamma = O.random_charge(g, rng)
    m1 = O.random_shares(g, rng, 1.0)
    for rel_move in (1e-3, 1e-2, 1e-1):
        m2 = O.normalise_shares(g, m1 * np.exp(rng.normal(0, rel_move, len(m1))))
        P1 = g.price(charge=gamma, shares=m1).probabilities.array
        P2 = g.price(charge=gamma, shares=m2).probabilities.array
        assert np.max(np.abs(P1 - P2)) > 1e-8 * rel_move


@pytest.mark.parametrize("seed", range(3))
def test_chart_is_a_local_diffeomorphism_jacobian_has_full_rank(grammar, seed):
    """Finite differences of m -> P along the free coordinates of the share simplex (n_R - 1 per rule):
    the Jacobian has full column rank, so no direction of shares is lost (I.21(c))."""
    g = grammar
    gamma, m = instance(g, seed)
    free = []                                                  # (production a, production b): move mass a <- b
    for r in range(len(g.n)):
        idx = np.flatnonzero(g.prod_rule == r)
        for j in idx[1:]:
            free.append((j, idx[0]))
    if not free:
        pytest.skip("no free coordinate: every rule has one production")
    cols = []
    for a, b in free:
        h = 1e-5 * min(m[a], m[b])
        mp, mm = m.copy(), m.copy()
        mp[a] += h
        mp[b] -= h
        mm[a] -= h
        mm[b] += h
        dp = (g.price(charge=gamma, shares=mp).probabilities.array - g.price(charge=gamma, shares=mm).probabilities.array) / (2 * h)
        cols.append(dp)
    J = np.array(cols).T
    sv = np.linalg.svd(J, compute_uv=False)
    assert sv.min() > 1e-9 * sv.max()
    assert np.linalg.matrix_rank(J, tol=1e-9 * sv.max()) == len(free)


# --------------------------------------------------------------- onto exactly the subcritical laws
def random_non_subcritical_law(g, rng, tries=500):
    for _ in range(tries):
        P = np.empty(len(g.productions))
        for r in range(len(g.n)):
            idx = np.flatnonzero(g.prod_rule == r)
            P[idx] = rng.dirichlet(np.full(len(idx), 0.5))
        P = np.maximum(P, 1e-6)
        P /= np.bincount(g.prod_rule, P)[g.prod_rule]
        if O.rho(O.mean_matrix(g, P)) > 1.02:
            return P
    return None


def test_supercritical_laws_have_no_share_vector_at_any_charge(grammar):
    g = grammar
    rng = np.random.default_rng(7)
    Q = random_non_subcritical_law(g, rng)
    if Q is None:
        pytest.skip("grammar has no supercritical strictly positive law (e.g. acyclic or linear)")
    for gamma in (np.ones(len(Q)), 1.0 + g.cost, O.random_charge(g, rng)):
        with pytest.raises(scfg.Refused):
            g.import_probabilities(O.law_dict(g, Q), charge=gamma)


def test_critical_law_has_no_share_vector():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    with pytest.raises(scfg.Refused):
        g.import_probabilities({"S": [0.5, 0.5]})
    # and the pricing approaches but never reaches it: P(SS) < 1/2 at every share vector
    for e in (1e-1, 1e-3, 1e-6):
        p = g.price(shares={"S": [2 - e, e]})
        assert p.probability("S", 0) < 0.5


def test_change_of_chart_formula_between_charges(grammar):
    """I.21(b): Q = chi_g(m) read at another charge g': m'_p = m_p (Γ̄'(p)/Γ̄(p)) (Γ̄(R)/Γ̄'(R)), where Γ̄', Γ̄'(·) are
    the expected charges of the SAME law Q at g' (my linear solve)."""
    g = grammar
    rng = np.random.default_rng(11)
    gamma, gamma2 = O.random_charge(g, rng), O.random_charge(g, rng)
    m = O.random_shares(g, rng, 1.0)
    p = g.price(charge=gamma, shares=m)
    Q, gbar, gbar_prod = p.probabilities.array, p.solved_charge.array, p.solved_charge_through.array
    gbar2 = O.expected_charge_of_law(g, gamma2, Q)
    gbar_prod2 = gamma2 + g.C @ gbar2
    formula = m * (gbar_prod2 / gbar_prod) * (gbar / gbar2)[g.prod_rule]
    assert O.rel(formula, O.read_off(g, gamma2, Q)) < 1e-7
    assert O.rel(g.import_probabilities(O.law_dict(g, Q), charge=gamma2).shares.array, formula) < 1e-6
    # the law priced at the new charge with the new shares is the same Q
    assert O.rel(g.price(charge=gamma2, shares=formula).probabilities.array, Q) < 1e-6


def test_every_charge_charts_the_same_region(grammar):
    """A law imported at one charge is importable at every positive charge (I.21(b))."""
    g = grammar
    rng = np.random.default_rng(13)
    Q = O.random_subcritical_law(g, rng)
    if Q is None:
        pytest.skip("no subcritical law found")
    for _ in range(4):
        gamma = O.random_charge(g, rng, 1e-6, 1e6)
        imp = g.import_probabilities(O.law_dict(g, Q), charge=gamma)
        assert O.rel(imp.probabilities.array, Q) < 1e-6


# ------------------------------------------------------------------------------------------ the real grammars
@pytest.mark.parametrize("seed", range(2))
def test_real_grammars_chart_round_trip(real_grammar, seed):
    """G8 on c / java / python / plsql: price at m, read back through my inverse and through the library door."""
    g = real_grammar
    gamma, m = instance(g, seed)
    p = g.price(charge=gamma, shares=m)
    P = p.probabilities.array
    assert O.rel(O.read_off(g, gamma, P), m) < 1e-6
    imp = g.import_probabilities(O.law_dict(g, P), charge=gamma)
    assert O.rel(imp.shares.array, m) < 1e-5
    assert O.rel(imp.probabilities.array, P) < 1e-8


def test_real_grammars_equal_shares_are_the_inverse_of_the_default_pricing(real_grammar):
    g = real_grammar
    P = g.price().probabilities.array
    imp = g.import_probabilities(O.law_dict(g, P))
    assert np.allclose(imp.shares.array, 1.0, rtol=1e-6)
