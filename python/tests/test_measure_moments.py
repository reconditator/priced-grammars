"""Visitation and moments (G3, G12): closed forms against the enumerated law and against draws."""

import math

import numpy as np
import pytest
from measure_oracle import light_law, random_shares

import scfg
from grammars import BATTERY, branching, costs, expression, mutual
from scfg import measure


def tolerance(tail):
    return 1e-9 + 1e4 * tail


def law_expectation(law, fn):
    return sum(pr * fn(d) for d, pr in law)


def charge_of(priced, d):
    return d.accumulated_charge(priced.charge)


@pytest.mark.parametrize("make", BATTERY)
def test_visits_and_size_match_the_enumerated_law(make):
    p, law, tail = light_law(make)
    g = p.grammar
    v = measure.visits(p)
    t = measure.production_visits(p)
    for name in g.rules:
        counted = law_expectation(law, lambda d: sum(n.rule == name for n in d.nodes()))
        assert v[name] == pytest.approx(counted, rel=tolerance(tail), abs=tolerance(tail))
    for prod in g.productions:
        counted = law_expectation(law, lambda d: sum(n.production.key == prod.key for n in d.nodes()))
        assert t[prod.key] == pytest.approx(counted, rel=tolerance(tail), abs=tolerance(tail))
    size = law_expectation(law, lambda d: d.size)
    assert measure.expected_size(p) == pytest.approx(size, rel=tolerance(tail))


@pytest.mark.parametrize("make", BATTERY)
def test_visitation_identities(make):
    """II.2: v = 𝟙_s + Mᵀ v; II.1(f): Σ_R v_s(R) d(R) = Γ̄(s); from every start."""
    g = make()
    p = g.price(shares=random_shares(g, 1))
    M = p.mean_matrix()
    P = p.probabilities.array
    d = np.bincount(g.prod_rule, P * p.charge.array)
    for start in g.rules:
        v = measure.visits(p, start).array
        e = np.zeros(len(g.rules))
        e[g.rule_index(start)] = 1
        assert np.allclose(v, e + M.T @ v, atol=1e-12)
        assert v @ d == pytest.approx(p.solved_charge[start], rel=1e-10)


@pytest.mark.parametrize("make", BATTERY)
def test_charge_mean_is_expected_charge_and_variance_has_pricing_form(make):
    """G3, II.6(c), (e): the linear solve returns Γ̄; the pricing-form row variance is Var_R(Γ̄(·))."""
    g = make()
    for seed in (0, 1):
        p = g.price(shares=random_shares(g, seed))
        assert np.allclose(measure.charge_mean(p).array, p.solved_charge.array, rtol=1e-10)
        P, gbar_prod = p.probabilities.array, p.solved_charge_through.array
        mean_w = np.bincount(g.prod_rule, P * gbar_prod)
        direct = np.bincount(g.prod_rule, P * gbar_prod**2) - mean_w**2
        assert np.allclose(mean_w, p.solved_charge.array, rtol=1e-10)  # II.6(a)
        dV = measure.row_variance(p).array
        assert np.allclose(dV, direct, rtol=1e-8, atol=1e-10 * p.solved_charge.array.max() ** 2)
        assert np.all(dV >= -1e-12)
        assert np.allclose(measure.charge_variance(p).array,
                           measure.statistic_variance(p).array, rtol=1e-8)


def test_row_variance_is_zero_exactly_when_the_expected_charges_through_agree():
    g = scfg.Grammar.from_text('R -> A | B\nA -> "a" [cost=1]\nB -> "b"')
    p = g.price(charge={("R", 0): 1, ("R", 1): 1, ("A", 0): 2, ("B", 0): 2})
    assert measure.row_variance(p)["R"] == pytest.approx(0, abs=1e-14)
    q = g.price()
    assert measure.row_variance(q)["R"] > 0


@pytest.mark.parametrize("make", BATTERY)
def test_moments_match_the_enumerated_law(make):
    """II.5, II.7: mean, variance, covariance and cumulants 3, 4 of the charge and of the size."""
    p, law, tail = light_law(make)
    tol = tolerance(tail)
    s = p.grammar.start
    X = np.array([charge_of(p, d) for d, _ in law])
    N = np.array([d.size for d, _ in law], dtype=float)
    pr = np.array([q for _, q in law])
    pr = pr / pr.sum()
    mX, mN = pr @ X, pr @ N
    central = [pr @ (X - mX) ** k for k in (2, 3, 4)]
    assert measure.charge_mean(p)[s] == pytest.approx(mX, rel=tol)
    assert measure.charge_variance(p)[s] == pytest.approx(central[0], rel=tol, abs=tol)
    assert measure.cumulant(p, 3)[s] == pytest.approx(central[1], rel=10 * tol, abs=10 * tol)
    cum4 = central[2] - 3 * central[0] ** 2
    assert measure.cumulant(p, 4)[s] == pytest.approx(cum4, rel=100 * tol, abs=100 * tol)
    cov = pr @ ((X - mX) * (N - mN))
    assert measure.statistic_covariance(p, None, "size")[s] == pytest.approx(cov, rel=tol, abs=tol)
    assert measure.statistic_mean(p, "size")[s] == pytest.approx(mN, rel=tol)
    assert measure.cumulant(p, 2, "size")[s] == pytest.approx(pr @ (N - mN) ** 2, rel=tol, abs=tol)


@pytest.mark.parametrize("make", BATTERY)
def test_third_and_fourth_sources_have_the_share_gap_forms(make):
    """II.7: b_3 = Γ̄·Gap((Γ̄(·)−Γ̄)² + 3U_2), b_4 = Γ̄·Gap(Q_4) + 3 Var_R(U_2), for the accumulated charge."""
    g = make()
    p = g.price(shares=random_shares(g, 3))
    P, gbar_prod, m = p.probabilities.array, p.solved_charge_through.array, p.shares.array
    gbar, r = p.solved_charge.array, g.prod_rule
    M = p.mean_matrix()
    cum2, cum3 = measure.cumulant(p, 2).array, measure.cumulant(p, 3).array
    cum4 = measure.cumulant(p, 4).array
    U2, U3 = g.C @ cum2, g.C @ cum3

    def avg(x):
        return np.bincount(r, P * x)

    def gap(x):
        return np.bincount(r, m * x) / g.n - avg(x)

    dw = gbar_prod - gbar[r]
    b3 = gbar * gap(dw**2 + 3 * U2)
    varw = avg(dw**2)
    dU2 = U2 - avg(U2)[r]
    Q4 = dw**3 - 3 * varw[r] * dw + 6 * dw * dU2 + 4 * U3
    b4 = gbar * gap(Q4) + 3 * avg(dU2**2)
    I = np.eye(len(gbar))
    scale = max(1.0, np.abs(cum4).max())
    assert np.allclose((I - M) @ cum3, b3, atol=1e-8 * max(1.0, np.abs(cum3).max()))
    assert np.allclose((I - M) @ cum4, b4, atol=1e-7 * scale)


def test_third_source_witnesses_of_II_8a():
    """One rule with terminal productions at charges (1,2,2,2): b_3 = −6/125; (2,1,1,1): 30/343."""
    for costs_, expected in (((0, 1, 1, 1), -6 / 125), ((1, 0, 0, 0), 30 / 343)):
        alts = " | ".join(f'"t{k}" [cost={c}]' for k, c in enumerate(costs_))
        p = scfg.Grammar.from_text(f"R -> {alts}").price()
        assert measure.cumulant(p, 3)["R"] == pytest.approx(expected, rel=1e-12)
    p = scfg.Grammar.from_text('R -> "a" | "b" [cost=1] | "c" [cost=1]').price()
    assert measure.cumulant(p, 3)["R"] == pytest.approx(0, abs=1e-14)
    assert measure.row_variance(p)["R"] == pytest.approx(1 / 4)


@pytest.mark.parametrize("make", [branching, mutual, costs, expression])
def test_mean_and_variance_against_draws_at_equal_shares(make):
    g = make()
    p = g.price()
    draws = p.sample(4000, seed=11)
    X = np.array([d.accumulated_charge(p.charge) for d in draws])
    s = g.start
    se = math.sqrt(measure.charge_variance(p)[s] / len(X))
    assert abs(X.mean() - measure.charge_mean(p)[s]) < 5 * se
    var = measure.charge_variance(p)[s]
    assert X.var() == pytest.approx(var, rel=0.25)


def test_cumulant_order_is_checked():
    p = branching().price()
    with pytest.raises(scfg.InvalidArgument):
        measure.cumulant(p, 0)
    with pytest.raises(scfg.InvalidArgument):
        measure.cumulant(p, 2.0)
    assert np.all(np.isfinite(measure.cumulant(p, 5).array))  # every order is computed (II.7)
    with pytest.raises(scfg.InvalidArgument):
        measure.statistic_mean(p, {("S", 0): 1.0})
