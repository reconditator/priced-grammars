"""The cross-reading, the exchange rate and code length as cross-entropy (G62, G73, G74)."""


import numpy as np
import pytest
from measure_oracle import light_law, random_shares

import scfg
from grammars import BATTERY, costs, expression, mutual
from scfg import measure


def tolerance(tail):
    return 1e-9 + 1e4 * tail


def random_charge(g, seed):
    return np.random.default_rng(seed).uniform(0.3, 4.0, len(g.productions))


@pytest.mark.parametrize("make", BATTERY)
def test_cross_expected_charges_match_the_enumerated_law(make):
    """II.30(a): Γ̄_{γ→γ′} is the expected B-charge under the law."""
    p, law, tail = light_law(make)
    g = p.grammar
    B = random_charge(g, 1)
    reading = measure.cross_read(p, B)
    Bmap = g.production_map(B)
    direct = sum(pr * d.accumulated_charge(Bmap) for d, pr in law)
    assert reading.expected_charge[g.start] == pytest.approx(direct, rel=tolerance(tail))
    assert measure.accumulated(p, B) == pytest.approx(direct, rel=tolerance(tail))


@pytest.mark.parametrize("make", BATTERY)
def test_cross_shares_price_the_same_law_at_the_second_charge(make):
    """II.30(a): the pricing at (B, m_{γ→γ′}) reproduces the law, with Γ̄ = Γ̄_{γ→γ′} and Γ̄(·) = Γ̄_{γ→γ′}."""
    g = make()
    p = g.price(shares=random_shares(g, 2))
    B = random_charge(g, 3)
    reading = measure.cross_read(p, B)
    q = g.price(charge=B, shares=reading.shares.array)
    assert np.allclose(q.probabilities.array, p.probabilities.array, atol=1e-10)
    assert np.allclose(q.solved_charge.array, reading.expected_charge.array, rtol=1e-9)
    assert np.allclose(q.solved_charge_through.array, reading.expected_charge_through.array, rtol=1e-9)
    assert np.allclose(np.bincount(g.prod_rule, reading.work.array), 1.0)


@pytest.mark.parametrize("make", BATTERY)
def test_agreement_criterion_and_residual(make):
    """II.30(b), (d): equal cross shares iff the law is the equal-share pricing at B; res ≥ 0, 0 iff."""
    g = make()
    A = scfg.StepCharge()
    p = g.price(charge=A)
    own = measure.cross_read(p, A)
    assert own.agrees and own.total_residual == pytest.approx(0, abs=1e-12)
    scaled = measure.cross_read(p, 3.0 * p.charge.array)  # one factor for all charges moves no law
    assert scaled.agrees and scaled.total_residual == pytest.approx(0, abs=1e-12)
    B = random_charge(g, 4)
    reading = measure.cross_read(p, B)
    assert np.all(reading.residual.array >= -1e-12)
    eq_B = g.price(charge=B)
    if np.allclose(eq_B.probabilities.array, p.probabilities.array, atol=1e-9):
        assert reading.agrees
    else:
        assert not reading.agrees and reading.total_residual > 0
        back = measure.cross_read(eq_B, p.charge.array)
        assert not back.agrees  # symmetric, II.30(b)
    theta = reading.work.array
    kl = np.log(g.n) + np.bincount(g.prod_rule, theta * np.log(theta))
    assert np.allclose(reading.residual.array, kl, atol=1e-12)
    v = measure.visits(p).array
    assert reading.total_residual == pytest.approx(v @ reading.residual.array)


def test_reading_depends_only_on_the_directions_of_the_charges():
    """II.30(c): rescaling γ changes nothing; rescaling γ′ scales Γ̄_{γ→γ′}, Γ̄_{γ→γ′} and fixes m_{γ→γ′}."""
    g = costs()
    p = g.price()
    B = random_charge(g, 5)
    base = measure.cross_read(p, B)
    scaled = measure.cross_read(p, 7.0 * B)
    assert np.allclose(scaled.expected_charge.array, 7.0 * base.expected_charge.array)
    assert np.allclose(scaled.shares.array, base.shares.array)
    assert scaled.total_residual == pytest.approx(base.total_residual)
    p7 = g.price(charge=7.0 * p.charge.array)
    assert np.allclose(measure.cross_read(p7, B).shares.array, base.shares.array)


def test_recharge_reading():
    """II.30(e): with Q the re-charged law (A = γ·e^h) and γ′ = γ, m_{γ→γ′} = Γ̄_{γ→γ′} Γ̄_γ / (Γ̄_{γ→γ′} Γ̄_γ)."""
    g = costs()
    p = g.price()
    q = p.recharge({("F", 1): -0.7, ("T", 0): 0.4})
    reading = measure.cross_read(q, p.charge)
    r = g.prod_rule
    formula = (reading.expected_charge_through.array * q.solved_charge.array[r]
               / (reading.expected_charge.array[r] * q.solved_charge_through.array))
    assert np.allclose(reading.shares.array, formula, rtol=1e-10)
    assert not reading.agrees
    assert measure.cross_read(p.recharge({("F", 1): 0.0}), p.charge).agrees


@pytest.mark.parametrize("make", [mutual, costs, expression])
def test_exchange_rate(make):
    """II.36(a): multiplicative across three accountings; xr_{γ→γ′} = h_γ / h_{γ′}; scales with B."""
    g = make()
    p = g.price(shares=random_shares(g, 6))
    A, B, C = (random_charge(g, k) for k in (7, 8, 9))
    e_ab, e_bc, e_ac = (measure.exchange_rate(p, x, y) for x, y in ((A, B), (B, C), (A, C)))
    assert e_ac == pytest.approx(e_ab * e_bc)
    assert e_ab * measure.exchange_rate(p, B, A) == pytest.approx(1.0)
    assert e_ab == pytest.approx(measure.entropy_rate(p, A) / measure.entropy_rate(p, B))
    assert measure.exchange_rate(p, A, 3 * B) == pytest.approx(3 * e_ab)
    H = measure.entropy(p)
    assert measure.entropy_rate(p) == pytest.approx(H / p.solved_charge[g.start])
    assert measure.entropy_rate(p, scfg.UnitCharge()) == pytest.approx(H / measure.expected_size(p))


@pytest.mark.parametrize("make", BATTERY)
def test_code_length_charge_gives_the_cross_entropy(make):
    """II.36(b): 𝔼_P[Γ_{1+ℓ_Q}] = 𝔼_P|τ| + H(s) + KL_s(P ‖ Q)."""
    g = make()
    p = g.price(shares=random_shares(g, 10))
    q = g.price(charge=random_charge(g, 11), shares=random_shares(g, 12))
    H, KL = measure.entropy(p), measure.divergence(p, q)
    assert measure.cross_entropy(p, q) == pytest.approx(H + KL, rel=1e-9, abs=1e-12)
    total = measure.cross_read(p, measure.code_length_charge(q)).expected_charge[g.start]
    assert total == pytest.approx(measure.expected_size(p) + H + KL, rel=1e-9)


def test_the_second_charge_is_required():
    p = costs().price()
    with pytest.raises(scfg.InvalidArgument):
        measure.cross_read(p, None)
