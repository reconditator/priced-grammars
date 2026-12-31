"""Charge inference (G70) and the law of greatest entropy at a fixed expected charge (G81)."""

import math

import numpy as np
import pytest
from measure_oracle import enumerate_law, random_shares

import scfg
from grammars import BATTERY, acyclic, branching, costs, mutual, right_linear
from scfg import measure

# -- charge inference -----------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_inferred_charge_prices_the_law_at_equal_shares(make):
    """II.31(a), (c): at γ_{Γ̄*} the equal-share pricing is the law, with Γ̄_{γ,m} = Γ̄*; γ_{Γ̄*} ≥ 1/(n_R Q)."""
    g = make()
    for seed in (0, 1, 2):
        p = g.price(shares=random_shares(g, seed))
        found = measure.infer_charge(p)
        if not found.nonempty:  # the certificate, recomputed: E_ch(R,S) = n_R Q(ch(R)|R) c_ch(R)(S)
            sigma = [g.production_positions[key] for key in found.selection]
            A = (g.n[g.prod_rule] * p.probabilities.array)[sigma][:, None] * g.C[sigma]
            assert np.max(np.abs(np.linalg.eigvals(A))) >= 1
            continue
        assert found.selection_radius < 1
        q = g.price(charge=found.charge.array)
        assert np.allclose(q.probabilities.array, p.probabilities.array, atol=1e-10)
        assert np.allclose(q.solved_charge.array, found.solved_charge.array, rtol=1e-9)
        nQ = g.n[g.prod_rule] * p.probabilities.array
        assert np.all(found.charge.array >= 1 / nQ * (1 - 1e-10))
        for name, i in found.selection:  # equality at a maximising production of every rule
            k = g.production_positions[(name, i)]
            assert found.charge.array[k] == pytest.approx(1 / nQ[k], rel=1e-9)
        gbar_star = found.solved_charge.array
        T = np.full(len(g.rules), -np.inf)
        np.maximum.at(T, g.prod_rule, nQ * (g.C @ gbar_star))
        assert np.allclose(gbar_star, 1 + T, rtol=1e-10)  # Γ̄* = 𝟙 + T(Γ̄*)
        assert measure.divergence(p, q) == pytest.approx(0, abs=1e-10)  # II.36(c): zero on the cone


@pytest.mark.parametrize("make", BATTERY)
def test_equal_share_pricing_is_inferred_at_its_own_charge(make):
    """II.31(a): at Γ̄ = Γ̄_{γ,m} the candidate charge is the pricing's own charge."""
    g = make()
    p = g.price()
    assert measure.infer_charge(p).nonempty
    gamma = measure.candidate_charge(p, p.solved_charge.array).array
    assert np.allclose(gamma, p.charge.array, rtol=1e-9)


def test_region_is_a_convex_cone():
    """II.31(b): Γ̄ ↦ γ^cand_{Γ̄} is linear and the region is closed under positive combinations."""
    g = mutual()
    p = g.price(shares=random_shares(g, 3))
    gbar1 = measure.infer_charge(p).solved_charge.array
    gbar2 = gbar1 * np.random.default_rng(0).uniform(0.99, 1.01, len(gbar1))  # Γ̄* has slack (γ ≥ 1/(nQ))
    g1, g2 = (measure.candidate_charge(p, gbar).array for gbar in (gbar1, gbar2))
    assert np.all(g1 > 0) and np.all(g2 > 0)
    mix = measure.candidate_charge(p, 0.3 * gbar1 + 2.0 * gbar2).array
    assert np.allclose(mix, 0.3 * g1 + 2.0 * g2) and np.all(mix > 0)
    q = g.price(charge=g2)  # every member prices the law at equal shares, with Γ̄_{γ,m} the member
    assert np.allclose(q.probabilities.array, p.probabilities.array, atol=1e-10)
    assert np.allclose(q.solved_charge.array, gbar2, rtol=1e-9)


@pytest.mark.parametrize("q", [0.2, 0.45, 0.5, 0.6])
def test_witness_II_31e(q):
    """R → ⟨R⟩ | a with Q = (q, 1−q): nonempty iff q < 1/2, a ray; else the choice ⟨R⟩ certifies."""
    g = scfg.Grammar.from_text('R -> R | "a"')
    p = g.import_probabilities({"R": [q, 1 - q]})
    found = measure.infer_charge(p)
    assert found.nonempty == (q < 0.5)
    if q < 0.5:
        gbar = found.solved_charge["R"]
        assert found.charge[("R", 0)] == pytest.approx(gbar * (1 / (2 * q) - 1))
        assert found.charge[("R", 1)] == pytest.approx(gbar / (2 * (1 - q)))
    else:
        assert found.selection == (("R", 0),)
        assert found.selection_radius == pytest.approx(2 * q)


def test_empty_region_on_a_branching_law():
    g = branching()
    p = g.import_probabilities({"S": [0.45, 0.55]})  # choice S → S S: 2·0.45·2 = 1.8
    found = measure.infer_charge(p)
    assert not found.nonempty and found.selection_radius == pytest.approx(1.8)
    assert found.charge is None and found.solved_charge is None


def test_acyclic_region_is_never_empty():
    g = acyclic()
    for seed in range(5):
        assert measure.infer_charge(g.price(shares=random_shares(g, seed))).nonempty


# -- maximum entropy at a fixed expected charge ----------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_max_entropy_law_meets_the_target_and_names_its_entropy(make):
    """II.37(a), (b): Γ̄_{γ,m}(s) is the target; H = θc + ln Z_θ(s) = the measured entropy; shares by the chart."""
    g = make()
    p = g.price()
    target = 1.4 * p.solved_charge[g.start]
    found = measure.max_entropy(g, target)
    q = found.priced
    assert q.solved_charge[g.start] == pytest.approx(target, rel=1e-9)
    assert found.entropy == pytest.approx(measure.entropy(q), rel=1e-8)
    assert np.allclose(np.bincount(g.prod_rule, q.shares.array), g.n)
    assert found.theta > found.abscissa


@pytest.mark.parametrize("make", BATTERY)
def test_max_entropy_beats_every_pricing_at_the_same_charge(make):
    """II.37(a): H(P′) − θ 𝔼_{P′}[Γ] − ln Z = −KL(P′ ‖ Q_θ) ≤ 0 for every law P′ priced on the skeleton."""
    g = make()
    found = measure.max_entropy(g, 1.2 * g.price().solved_charge[g.start])
    q, theta = found.priced, found.theta
    log_Z = found.entropy - theta * q.solved_charge[g.start]
    for seed in range(4):
        other = g.price(shares=random_shares(g, seed))
        gap = measure.entropy(other) - theta * other.solved_charge[g.start] - log_Z
        assert gap == pytest.approx(-measure.divergence(other, q), abs=1e-8)
        assert gap <= 1e-10


@pytest.mark.parametrize("make", [acyclic, right_linear, branching, costs])
def test_max_entropy_likelihood_is_exponential_in_the_charge(make):
    """II.D20: P(τ) e^{θ Γ(τ)} is the same constant 1/Z_θ(s) at every derivation."""
    g = make()
    found = measure.max_entropy(g, 1.1 * g.price().solved_charge[g.start])
    q = found.priced
    log_Z = found.entropy - found.theta * q.solved_charge[g.start]
    for d, pr in enumerate_law(q, max_size=9, max_count=20_000)[:400]:
        value = math.log(pr) + found.theta * d.accumulated_charge(q.charge)
        assert value == pytest.approx(-log_Z, abs=1e-9)


def test_unit_charge_gives_the_flat_law():
    """II.37(d): at γ ≡ 1 the law weights a derivation by x^{|τ|}, x = e^{−θ}."""
    g = costs()
    found = measure.max_entropy(g, 6.0, charge=scfg.UnitCharge())
    q = found.priced
    sizes = {}
    for d, pr in enumerate_law(q, max_size=7, max_count=20_000):
        sizes.setdefault(d.size, set()).add(round(pr, 12))
    assert all(len(values) == 1 for values in sizes.values())
    assert measure.expected_size(q) == pytest.approx(6.0)


def test_max_entropy_range():
    g = acyclic()  # finite Der(s): both ends are masks and refused
    least, most = 2.0, 3.0  # S → A B (1 + 1 + 1) or "c" (1) with the step charge: min 1, max 3
    with pytest.raises(scfg.InvalidArgument):
        measure.max_entropy(g, 1.0)
    with pytest.raises(scfg.InvalidArgument):
        measure.max_entropy(g, most)
    found = measure.max_entropy(g, least)
    assert found.abscissa == -math.inf
    uniform = measure.max_entropy(g, (1 + 3 * 6) / 7)  # θ = 0: the uniform law on the 7 derivations
    assert uniform.theta == pytest.approx(0, abs=1e-9)
    assert uniform.entropy == pytest.approx(math.log(7))
    with pytest.raises(scfg.InvalidArgument):
        measure.max_entropy(branching(), 1.0)  # the cheapest derivation's charge itself


def test_targets_near_the_abscissa():
    """II.37(a), (c): every target is attained in principle; one the floats cannot reach is refused."""
    g = branching()
    found = measure.max_entropy(g, 1000.0)
    assert found.abscissa == pytest.approx(math.log(2), abs=1e-10)  # S → S S | a: 4^k shapes per 2k+1 nodes
    assert found.priced.solved_charge["S"] == pytest.approx(1000.0, rel=1e-7)
    with pytest.raises(scfg.SolveFailed):
        measure.max_entropy(g, 1e6)


# -- maxent refuses a law that underflows in floats
def test_max_entropy_below_the_float_range_is_read_in_logs():
    """`P(T → y) = e^{−500θ} P(T → x)` lies far below 1e-308: read through the chart in logs it keeps
    its share, and the target is met."""
    g = scfg.Grammar.from_text('S -> "a" S | T\nT -> "x" | "y" [cost=500]')
    law = measure.max_entropy(g, 2.0 + 1e-3)
    P = law.priced.probabilities
    assert P[("T", 1)] == 0.0
    assert P.log[3] - P.log[2] == pytest.approx(-500.0 * law.theta, rel=1e-12)
    assert law.priced.solved_charge["S"] == pytest.approx(2.001, rel=1e-9)
