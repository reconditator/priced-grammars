"""The solve's calculus: the sensitivity `dΓ̄` (III.20), the remainder and the error source (III.4),
the rate constant `υ_min` (III.6)."""

import math

import numpy as np
import pytest
from witnesses import W_III_3

import scfg
from grammars import BATTERY, chain, expression
from scfg import operator as op
from scfg import solve


def random_shares(g, rng):
    m = rng.uniform(0.2, 1.0, len(g.productions))
    return m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]


def random_charge(g, rng):
    return rng.uniform(0.3, 4.0, len(g.productions))


def setting(make, seed=0):
    rng = np.random.default_rng(seed)
    g = make()
    gamma, m = random_charge(g, rng), random_shares(g, rng)
    p = g.price(charge=gamma, shares=m)
    return g, gamma, m, p, rng


# ------------------------------------------------------------------------------- III.20: the sensitivity
@pytest.mark.parametrize("make", BATTERY)
def test_sensitivity_is_the_derivative_of_the_solution_map(make):
    """III.20, first clause: dΓ̄ = (I − J)^{-1}(∂_γΦ·dγ + ∂_mΦ·dm) is the Fréchet derivative of (γ, m) ↦ Γ̄_{γ,m}:
    a central difference along a random (dγ, dm) (dm not summing to zero per rule: unnormalised shares) matches."""
    g, gamma, m, p, rng = setting(make)
    dg, dm = rng.normal(size=len(gamma)), rng.normal(size=len(m))
    d = solve.sensitivity(p, dg, dm)
    h = 1e-6
    up = solve.solve(g, gamma + h * dg, m + h * dm).solved_charge
    down = solve.solve(g, gamma - h * dg, m - h * dm).solved_charge
    fd = (up - down) / (2 * h)
    assert np.allclose(d.array, fd, rtol=1e-6, atol=1e-8 * p.solved_charge.array.max())
    assert set(d) == set(g.rules)


@pytest.mark.parametrize("make", BATTERY)
def test_sensitivity_signs_and_linearity(make):
    """III.20, second and third clauses at first order: dΓ̄ ≥ 0 along dγ ≥ 0 and ≤ 0 along dm ≥ 0; the map is
    linear in (dγ, dm) (the fourth clause: the share part alone is the share differential's solve)."""
    g, gamma, m, p, rng = setting(make, 1)
    dg, dm = rng.uniform(0, 1, len(gamma)), rng.uniform(0, 1, len(m))
    a, b = solve.sensitivity(p, dgamma=dg).array, solve.sensitivity(p, dm=dm).array
    assert np.all(a >= 0) and np.all(b <= 0)
    both = solve.sensitivity(p, 2.0 * dg, -3.0 * dm).array
    assert np.allclose(both, 2.0 * a - 3.0 * b, rtol=1e-10, atol=1e-14)
    assert np.all(solve.sensitivity(p).array == 0.0)


@pytest.mark.parametrize("make", BATTERY)
def test_sensitivity_monotone_on_the_map(make):
    """III.20: Γ̄ is nondecreasing in every charge coordinate and nonincreasing in every unnormalised-share
    coordinate, on the map itself (finite raises)."""
    g, gamma, m, p, rng = setting(make, 2)
    base = p.solved_charge.array
    up_gamma = solve.solve(g, gamma * rng.uniform(1.0, 2.0, len(gamma)), m).solved_charge
    up_m = solve.solve(g, gamma, m * rng.uniform(1.0, 2.0, len(m))).solved_charge
    assert np.all(up_gamma >= base * (1 - 1e-12))
    assert np.all(up_m <= base * (1 + 1e-12))


@pytest.mark.parametrize("make", BATTERY)
def test_sensitivity_predictor_is_the_share_step_predictor(make):
    """III.20, last clause: Γ̄ + dΓ̄ along dm = m′ − m is III.19(e)'s first-order predictor (`share_step`)."""
    g, gamma, m, p, rng = setting(make, 3)
    m2 = random_shares(g, rng)
    step = solve.share_step(g, gamma, m, p.solved_charge.array, m2)
    pred = p.solved_charge.array + solve.sensitivity(p, dm=m2 - m).array
    assert np.allclose(pred, step.predictor, rtol=1e-11)


def test_sensitivity_reads_names_and_partial_directions():
    """Directions by name: `{(rule, i): v}` and `{rule: [...]}`; a production not named moves by zero."""
    g = expression()
    p = g.price()
    by_key = solve.sensitivity(p, dgamma={g.productions[0].key: 1.0})
    arr = np.zeros(len(g.productions))
    arr[0] = 1.0
    assert np.allclose(by_key.array, solve.sensitivity(p, dgamma=arr).array)
    rule = g.rules[0]
    row = [1.0] * g.n[0]
    full = np.zeros(len(g.productions))
    full[g.prod_rule == 0] = 1.0
    assert np.allclose(solve.sensitivity(p, dm={rule: row}).array, solve.sensitivity(p, dm=full).array)


def test_sensitivity_at_a_cut_pricing_is_the_cut_maps_derivative():
    """At a cut pricing (a family that reads the solution below, frozen) the solution map is the cut skeleton's at
    the frozen charge: the derivative matches a central difference of `solve(cut=True)`."""
    g = chain()
    p = scfg.priced.price(g, np.linspace(0.5, 2.0, len(g.productions)), None, cut=True)
    assert p.cut
    gamma, m = p.charge.array, p.shares.array
    rng = np.random.default_rng(4)
    dm = rng.normal(size=len(m))
    d = solve.sensitivity(p, dm=dm).array
    h = 1e-6
    fd = (solve.solve(g, gamma, m + h * dm, cut=True).solved_charge
          - solve.solve(g, gamma, m - h * dm, cut=True).solved_charge) / (2 * h)
    assert np.allclose(d, fd, rtol=1e-6)


# ------------------------------------------------------------------- III.4: the remainder and the source
def _supersolution(sys, gbar, rng):
    x = float(rng.choice([1.01, 1.5, 3.0])) * gbar
    for _ in range(4 * len(gbar)):
        r = int(rng.integers(0, len(gbar)))
        x[r] = op.operator(sys, x)[r]
    return x


@pytest.mark.parametrize("make", BATTERY)
def test_master_identity_at_every_trial_state(make):
    """III.4, first clause: Φ(x) = Γ̄ + J(x − Γ̄) − rem_x with rem_x ≥ 0, at random trial states (above, below,
    mixed, zero)."""
    g, gamma, m, p, rng = setting(make, 5)
    sys = solve.global_system(g, gamma, m)
    gbar = p.solved_charge.array
    J, _ = op.tangent(sys, gbar)
    for x in (gbar * rng.uniform(0.0, 3.0, len(gbar)), np.zeros(len(gbar)), 2 * gbar, gbar):
        rem = op.remainder(sys, x, gbar)
        assert np.all(rem >= 0)
        assert np.allclose(op.operator(sys, x), gbar + J @ (x - gbar) - rem, rtol=1e-11, atol=1e-12 * gbar.max())
    assert np.allclose(op.remainder(sys, gbar, gbar), 0.0, atol=1e-12 * gbar.max())


@pytest.mark.parametrize("make", BATTERY)
def test_error_source_clauses_at_supersolutions(make):
    """III.4 at a supersolution: e_x = (I − J)ξ + rem_x; src ≤ rem ≤ (1 + ξ^rel_∞) src; src = Γ̄·⟨(υ t − 1)²⟩
    with ⟨υ t⟩ = 1 and υ t ∈ [1/(1+ξ^rel_∞), 1 + ξ^rel_∞]; ‖src‖_Γ̄ ≤ (ξ^rel_∞)²/(1 + ξ^rel_∞)."""
    g, gamma, m, p, rng = setting(make, 6)
    sys = solve.global_system(g, gamma, m)
    gbar = p.solved_charge.array
    J, _ = op.tangent(sys, gbar)
    P = p.probabilities.array
    r = g.prod_rule
    for _ in range(3):
        x = _supersolution(sys, gbar, rng)
        assert solve.is_supersolution(sys, x)
        xi = x - gbar
        mu = float(np.max(np.abs(xi) / gbar))
        rem, src = op.remainder(sys, x, gbar), op.error_source(sys, x, gbar)
        assert np.allclose(x - op.operator(sys, x), xi - J @ xi + rem, rtol=1e-9, atol=1e-11 * gbar.max())
        tol = 1e-10 * gbar
        assert np.all(src <= rem + tol) and np.all(rem <= (1 + mu) * src + tol)
        ups = op.operator(sys, x)[r] / gbar[r] * p.solved_charge_through.array / op.through(sys, x)
        assert np.allclose(np.bincount(r, P * ups), 1.0, rtol=1e-11)
        assert np.allclose(src, gbar * np.bincount(r, P * (ups - 1) ** 2), rtol=1e-8, atol=1e-13 * gbar.max())
        assert np.all(ups >= 1 / (1 + mu) - 1e-12) and np.all(ups <= 1 + mu + 1e-12)
        assert np.max(src / gbar) <= mu**2 / (1 + mu) + 1e-12


# ---------------------------------------------------------------------------- III.6: the rate constant
@pytest.mark.parametrize("make", BATTERY)
def test_rate_constant_bounds_and_envelopes(make):
    """III.6(a): υ_min ∈ (0, 1], υ_min ≥ γ_min/Γ̄_max, υ_min ≥ γ_min/max B; (b): synchronous iteration from 0 and
    from aΓ̄ stays within (1 − υ_min)^j of Γ̄."""
    g, gamma, m, p, rng = setting(make, 7)
    sys = solve.global_system(g, gamma, m)
    gbar = p.solved_charge.array
    u = solve.rate_constant(sys, gbar)
    assert 0 < u <= 1
    assert u >= gamma.min() / gbar.max() * (1 - 1e-12)
    assert u >= gamma.min() / solve.structural_bound(g, gamma, m).max() * (1 - 1e-12)
    for a in (1.0, 3.0):
        lo, hi = np.zeros(len(gbar)), a * gbar
        for j in range(1, 30):
            lo, hi = op.operator(sys, lo), op.operator(sys, hi)
            assert np.all(gbar - lo <= (1 - u) ** j * gbar * (1 + 1e-9) + 1e-12)
            assert np.all(hi - gbar <= (1 - u) ** j * (a - 1) * gbar * (1 + 1e-9) + 1e-12)


@pytest.mark.parametrize("k", [3, 15, 99, 9999])
def test_witness_hub_attains_the_floor(k):
    """III.6(e), W-III.3: on the hub at the unit charge and equal shares, Γ̄ = √(k+1) and
    υ_min = γ_min/Γ̄_max = 1/√(k+1); Γ̄_max/γ_min = √(k+1) is arbitrarily large."""
    p = W_III_3.priced(k)
    g = p.grammar
    gbar = p.solved_charge.array
    assert gbar[0] == pytest.approx(math.sqrt(k + 1), rel=1e-10)
    sys = solve.global_system(g, p.charge.array, p.shares.array)
    u = solve.rate_constant(sys, gbar)
    assert u == pytest.approx(p.charge.array.min() / gbar.max(), rel=1e-12)
    assert u == pytest.approx(1 / math.sqrt(k + 1), rel=1e-10)
