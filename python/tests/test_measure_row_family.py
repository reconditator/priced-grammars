"""The row family of the solved charges (II.14): `measure.row_family` and its readings."""

import math
import pathlib
import sys

import numpy as np
import pytest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent / "guarantees"))

import itertools

import oracle as O

import grammars
import scfg
from scfg import measure

SHAPES = [grammars.branching, grammars.mutual, grammars.chain, grammars.expression, grammars.tangled, grammars.acyclic]


def _priced(make, seed):
    g = make()
    rng = np.random.default_rng(seed)
    return g.price(charge=O.random_charge(g, rng, 0.5, 3.0), shares=O.random_shares(g, rng, 0.7))


def _rows(g, values, R):
    return values[g.prod_rule == R]


@pytest.mark.parametrize("make", SHAPES)
@pytest.mark.parametrize("seed", range(2))
def test_a_the_pricing_row_is_the_member_at_minus_one_and_psi_reads_the_fixed_point(make, seed):
    """II.14(a): P = ρ_{−1}; ψ(0) = 0, ψ(−1) = −ln Γ̄(R); ψ convex; ψ′ the member's mean of ln Γ̄(·)."""
    p = _priced(make, seed)
    g = p.grammar
    member = measure.row_family(p, -1.0)
    np.testing.assert_allclose(np.exp(member.log_member), p.probabilities.array, rtol=1e-12)
    np.testing.assert_allclose(member.psi.array, -np.log(p.solved_charge.array), atol=1e-12)
    np.testing.assert_allclose(measure.row_family(p, 0.0).psi.array, 0.0, atol=1e-14)
    for xi in (-2.5, -0.4, 1.3):
        here = measure.row_family(p, xi)
        h = 1e-5
        left, right = measure.row_family(p, xi - h).psi.array, measure.row_family(p, xi + h).psi.array
        np.testing.assert_allclose((right - left) / (2 * h), here.slope.array, atol=1e-7)
        assert np.all(left + right - 2 * here.psi.array >= -1e-12)  # convex
        log_sum = np.log(np.bincount(g.prod_rule, p.shares.array * p.solved_charge_through.array ** xi))
        np.testing.assert_allclose(log_sum, here.psi.array + np.log(g.n), atol=1e-12)


@pytest.mark.parametrize("make", SHAPES)
def test_b_the_lehmer_means_are_nondecreasing(make):
    """II.14(b): ξ ↦ L^m_ξ(R) is nondecreasing; L_0 is the harmonic reading Γ̄(R)/... at equal shares."""
    p = _priced(make, 3)
    values = [measure.row_family(p, xi).lehmer.array for xi in np.linspace(-4, 4, 17)]
    assert all(np.all(b >= a * (1 - 1e-12)) for a, b in itertools.pairwise(values))


@pytest.mark.parametrize("make", SHAPES)
@pytest.mark.parametrize("seed", range(2))
def test_c_the_two_divergences_and_the_bregman_gap(make, seed):
    """II.14(c): KL(P‖m/n) = ln Γ̄ − ⟨ln Γ̄(·)⟩, KL(m/n‖P) = ū^m(ln Γ̄(·)) − ln Γ̄, read against the direct
    sums; KL between members is ψ's Bregman gap; both vanish exactly at equal solved charges."""
    p = _priced(make, seed)
    g = p.grammar
    P = p.probabilities.array
    share_row = p.shares.array / g.n[g.prod_rule]
    direct_fwd = np.bincount(g.prod_rule, P * np.log(P / share_row))
    direct_rev = np.bincount(g.prod_rule, share_row * np.log(share_row / P))
    d = measure.row_share_divergences(p)
    np.testing.assert_allclose(d.forward.array, direct_fwd, atol=1e-12)
    np.testing.assert_allclose(d.reverse.array, direct_rev, atol=1e-12)
    np.testing.assert_allclose(measure.row_member_divergence(p, -1, 0).array, direct_fwd, atol=1e-12)
    np.testing.assert_allclose(measure.row_member_divergence(p, 0, -1).array, direct_rev, atol=1e-12)
    a, b = measure.row_family(p, 0.7), measure.row_family(p, -1.6)
    ra, rb = np.exp(a.log_member), np.exp(b.log_member)
    np.testing.assert_allclose(measure.row_member_divergence(p, 0.7, -1.6).array,
                               np.bincount(g.prod_rule, ra * np.log(ra / rb)), atol=1e-12)


def test_c_zero_exactly_at_equal_expected_charges():
    g = scfg.Grammar.from_text('S -> "a" | "b" | "c"')
    d = measure.row_share_divergences(g.price(charge=[2.0, 2.0, 2.0], shares={"S": [0.5, 1.0, 1.5]}))
    assert d.forward.array[0] == pytest.approx(0.0, abs=1e-15) and d.reverse.array[0] == pytest.approx(0.0, abs=1e-15)
    d = measure.row_share_divergences(g.price(charge=[1.0, 2.0, 2.0]))
    assert d.forward.array[0] > 1e-3 and d.reverse.array[0] > 1e-3


@pytest.mark.parametrize("make", SHAPES)
def test_d_the_renyi_divergence_is_a_chord_of_psi(make):
    """II.14(d): ln Σ P^k (m/n)^{1−k}/(k − 1) = [ψ(−k) − kψ(−1)]/(k − 1), tending to KL(P‖m/n) at k → 1."""
    p = _priced(make, 4)
    g = p.grammar
    P = p.probabilities.array
    share_row = p.shares.array / g.n[g.prod_rule]
    for k in (0.3, 2.0, 3.5):
        direct = np.log(np.bincount(g.prod_rule, P ** k * share_row ** (1 - k))) / (k - 1)
        np.testing.assert_allclose(measure.row_share_renyi(p, k).array, direct, atol=1e-12)
    np.testing.assert_allclose(measure.row_share_renyi(p, 1 + 1e-6).array,
                               measure.row_share_divergences(p).forward.array, atol=1e-5)
    np.testing.assert_allclose(measure.row_share_renyi(p, 1.0).array,
                               measure.row_share_divergences(p).forward.array, atol=0)


@pytest.mark.parametrize("make", SHAPES)
def test_e_power_sums_and_the_equal_share_identities(make):
    """II.14(e): Σ P^k = (Γ̄/n)^k Σ m^k Γ̄(·)^{−k}; at m ≡ 1, n Σ P² = L_0/L_{−1}; at every share vector, d_V = L_0(L_1 − L_0)."""
    p = _priced(make, 5)
    g = p.grammar
    for k in (0.5, 2.0, 3.0):
        np.testing.assert_allclose(measure.row_power_sum(p, k).array,
                                   np.bincount(g.prod_rule, p.probabilities.array ** k), rtol=1e-12)
    q = g.price(charge=p.charge.array)
    L = {xi: measure.row_family(q, xi).lehmer.array for xi in (-1, 0, 1)}
    np.testing.assert_allclose(g.n * measure.row_power_sum(q, 2).array, L[0] / L[-1], rtol=1e-12)
    for r in (p, q):
        L = {xi: measure.row_family(r, xi).lehmer.array for xi in (0, 1)}
        np.testing.assert_allclose(measure.row_variance(r).array, L[0] * (L[1] - L[0]), rtol=1e-9, atol=1e-12)


def test_the_orders_are_checked():
    p = grammars.branching().price()
    for bad in (math.inf, math.nan):
        with pytest.raises(scfg.InvalidArgument):
            measure.row_family(p, bad)
