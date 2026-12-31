"""The mean-shape operators and the rung axis: `operator.mean_shape_operator` and
`operator.rung_fixed_point` against I.17(a)–(h) and the existence clauses, with the witnesses W-I.17(e) and
W-I.17(h). Every law read here is a measurement; the only way back is the chart (IMPORT) or the shares (SHARES)."""

import numpy as np
import pytest
from witnesses import W_I_17_e, W_I_17_h

import scfg
from grammars import BATTERY
from scfg import operator as op
from scfg import solve

RUNGS = [-3.0, -1.5, -1.0, -0.6, -0.2]


def equal_system(g, seed=0):
    rng = np.random.default_rng(seed)
    gamma = rng.uniform(0.5, 3.0, len(g.productions))
    return gamma, solve.global_system(g, gamma, np.ones(len(g.productions)))


def law_dict(g, Q):
    return {name: [float(Q[i]) for i in np.flatnonzero(g.prod_rule == r)] for r, name in enumerate(g.rules)}


def shape_fixed_point(shape, x0, steps=20000):
    """A monotone shape's least fixed point by iteration from x0 = 0 (my own run, not the library's)."""
    x = x0
    for _ in range(steps):
        y = shape(x)
        if np.max(np.abs(y - x) / np.maximum(y, 1e-300)) < 1e-15:
            return y
        x = y
    return x


@pytest.mark.parametrize("make", BATTERY)
@pytest.mark.parametrize("r", RUNGS)
def test_rung_fixed_point_is_coherent_and_its_own_expected_charge(make, r):
    """I.17(a): at a rung fixed point x the induced law Q_x is proper, strictly positive, coherent with x
    (Σ_p Q_x(p|R) γ_x(p) = x(R)), subcritical, and its expected charge — read back through the chart by
    IMPORT at the same charge — is x. I.17(d): Φ_{u^r}(x) = Φ_{γ,m^r(x)}(x), m^r a share vector, 𝟙 at r = −1;
    pricing at the rung shares (SHARES) re-solves to x."""
    g = make()
    gamma, sys = equal_system(g)
    fp = op.rung_fixed_point(sys, r)
    x, Q = fp.expected_charge, fp.law
    assert fp.residual <= 1e-10
    assert np.all(Q > 0) and np.allclose(np.bincount(g.prod_rule, Q), 1.0)
    assert np.allclose(np.bincount(g.prod_rule, Q * op.through(sys, x)), x, rtol=1e-9)
    imported = g.import_probabilities(law_dict(g, Q), charge=gamma)
    assert imported.spectral_radius() < 1
    assert np.allclose(imported.solved_charge.array, x, rtol=1e-8)
    assert np.allclose(np.bincount(g.prod_rule, fp.shares), g.n)
    shifted = solve.System(sys.gamma, sys.C, fp.shares, sys.n, sys.rule_of)
    assert np.allclose(op.operator(shifted, x), op.mean_shape_operator(sys, r)(x), rtol=1e-11)
    assert np.allclose(g.price(charge=gamma, shares=fp.shares).solved_charge.array, x, rtol=1e-8)
    if r == -1.0:
        assert np.allclose(fp.shares, 1.0)


@pytest.mark.parametrize("make", BATTERY)
def test_every_shape_is_a_charged_operator_at_its_own_shares(make):
    """I.17(d), every shape: Φ_φ(x) = Φ_{γ,m^φ(x)}(x) with m^φ_p = n_R h(u_p)/Σ_q h(u_q), h(u) = uφ(u), a share vector;
    m^φ = 𝟙 at a rule exactly when h is constant there (the reciprocal shape)."""
    g = make()
    gamma, sys = equal_system(g, 1)
    rng = np.random.default_rng(1)
    x = rng.uniform(0.0, 5.0, len(g.rules))
    for phi in (lambda u: 1 / (1 + u), lambda u: np.exp(-u), lambda u: 2.0 / u, 0.7):
        shape = op.mean_shape_operator(sys, phi)
        m_phi = shape.shares(x)
        assert np.allclose(np.bincount(g.prod_rule, m_phi), g.n)
        harmonic = solve.System(sys.gamma, sys.C, m_phi, sys.n, sys.rule_of)
        assert np.allclose(shape(x), op.operator(harmonic, x), rtol=1e-12)
    assert np.allclose(op.mean_shape_operator(sys, lambda u: 2.0 / u).shares(x), 1.0)
    assert np.allclose(op.mean_shape_operator(sys, -1.0)(x), op.operator(sys, x), rtol=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_a_general_shape_fixed_point_is_coherent(make):
    """I.17(a) at the shape φ(u) = 1/(1 + u) (monotone, I.17(f) witness): its fixed point, found by my own
    iteration from zero, prices through the chart to a subcritical law whose expected charge is the fixed point."""
    g = make()
    gamma, sys = equal_system(g, 2)
    shape = op.mean_shape_operator(sys, lambda u: 1 / (1 + u))
    x = shape_fixed_point(shape, np.zeros(len(g.rules)))
    assert np.allclose(shape(x), x, rtol=1e-12)
    imported = g.import_probabilities(law_dict(g, shape.law(x)), charge=gamma)
    assert np.allclose(imported.solved_charge.array, x, rtol=1e-8)


@pytest.mark.parametrize("make", BATTERY)
def test_equal_contributions_only_at_the_reciprocal(make):
    """I.17(b): a fixed point gives equal contributions Q_x(p|R)u_p iff h(u) = uφ(u) is constant on each rule's
    production charges; then Q_x is the equal-share pricing's output. The harmonic rung does; r = −0.5 does not
    (on a rule whose production charges differ)."""
    g = make()
    gamma, sys = equal_system(g, 3)
    fp = op.rung_fixed_point(sys, -1.0)
    u = op.through(sys, fp.expected_charge)
    contrib = fp.law * u
    for rr in range(len(g.rules)):
        row = contrib[g.prod_rule == rr]
        assert np.allclose(row, row[0], rtol=1e-10)
    assert np.allclose(fp.law, g.price(charge=gamma).probabilities.array, rtol=1e-9)
    half = op.rung_fixed_point(sys, -0.5)
    u = op.through(sys, half.expected_charge)
    c = half.law * u
    for rr in range(len(g.rules)):
        sel = g.prod_rule == rr
        if np.ptp(u[sel]) > 1e-6 * u[sel].max():
            assert np.ptp(c[sel]) > 1e-9 * c[sel].max()


def test_rung_axis_monotone_and_bounded_only_at_minus_one():
    """I.17(c): monotone in the state iff r ∈ [−1, 0], bounded under one production charge sent to infinity iff
    r ≤ −1. Witnesses: `R -> "t" | R` with x ≤ y raising the operator for r ∈ [−1, 0] and lowering it at r = 0.5 or
    r = −2 somewhere; the bound at R with `t`'s charge fixed holds for r ≤ −1 and fails at r = −0.5."""
    g = scfg.Grammar.from_text('R -> "t" | R')
    sys = solve.global_system(g, np.array([1.0, 1.0]), np.ones(2))
    xs = np.linspace(0.0, 50.0, 201)
    for r in (-1.0, -0.5, 0.0):
        values = [op.mean_shape_operator(sys, r)(np.array([x]))[0] for x in xs]
        assert np.all(np.diff(values) >= -1e-12)
    lopsided = solve.global_system(g, np.array([100.0, 0.01]), np.ones(2))  # a cheap stay beside a dear exit
    for r, s in ((0.5, lopsided), (-2.0, sys)):
        values = [op.mean_shape_operator(s, r)(np.array([x]))[0] for x in np.linspace(0.0, 5.0, 201)]
        assert np.any(np.diff(values) < -1e-9)
    big = np.array([1e12])
    assert op.mean_shape_operator(sys, -1.0)(big)[0] <= 2.0 * 1.0 + 1e-9
    assert op.mean_shape_operator(sys, -3.0)(big)[0] <= 2.0 * 1.0 + 1e-9
    assert op.mean_shape_operator(sys, -0.5)(big)[0] > 1e5


@pytest.mark.parametrize("a, b", [(1.0, 3.0), (0.2, 7.0), (2.0, 2.0)])
def test_witness_two_terminals_forces_the_reciprocal(a, b):
    """I.17(e), W-I.17(e): one rule, two terminal productions at charges a, b: the production charges are a, b at
    every state; every shape has the fixed point (aφ(a) + bφ(b))/(φ(a) + φ(b)); contributions are equal iff
    aφ(a) = bφ(b) — true at φ = c/u, false at φ = u^{−1/2} when a ≠ b."""
    g = W_I_17_e.grammar()
    sys = solve.global_system(g, W_I_17_e.charge(a, b), np.ones(2))
    assert np.allclose(op.through(sys, np.array([5.0])), [a, b])
    for phi in (lambda u: 3.0 / u, lambda u: u**-0.5, lambda u: 1 / (1 + u)):
        shape = op.mean_shape_operator(sys, phi)
        fixed = (a * phi(a) + b * phi(b)) / (phi(a) + phi(b))
        assert shape(np.array([0.0]))[0] == pytest.approx(fixed)
        assert shape(np.array([fixed]))[0] == pytest.approx(fixed)
    recip = op.mean_shape_operator(sys, lambda u: 3.0 / u)
    c = recip.law(np.array([1.0])) * np.array([a, b])
    assert c[0] == pytest.approx(c[1])
    root = op.mean_shape_operator(sys, -0.5)
    c = root.law(np.array([1.0])) * np.array([a, b])
    assert (c[0] == pytest.approx(c[1])) == (a == b)


def test_witness_monotone_shape_is_not_bounded_by_n_min():
    """I.17(f) and its witness: φ(u) = 1/(1 + u) is positive and monotone, stays bounded with one production charge
    held, and is not c/u; so the n·min bound is the sharp clause: at production charges (ε, w) its value exceeds
    n_R·ε, which the reciprocal never does."""
    g = W_I_17_e.grammar()
    for eps, w in ((1e-6, 10.0), (1e-3, 1.0)):
        sys = solve.global_system(g, W_I_17_e.charge(eps, w), np.ones(2))
        shaped = op.mean_shape_operator(sys, lambda u: 1 / (1 + u))(np.array([0.0]))[0]
        assert shaped > 2 * eps
        assert op.mean_shape_operator(sys, lambda u: 1.0 / u)(np.array([0.0]))[0] <= 2 * eps * (1 + 1e-12)
    h = scfg.Grammar.from_text('R -> "t" | R')
    sys = solve.global_system(h, np.array([1.0, 1.0]), np.ones(2))
    shape = op.mean_shape_operator(sys, lambda u: 1 / (1 + u))
    xs = np.linspace(0.0, 1e6, 101)
    values = np.array([shape(np.array([x]))[0] for x in xs])
    assert np.all(np.diff(values) >= -1e-12) and values.max() <= 2.0 * (1 + 1.0)  # n_R (1 + B), B = γ(t)


@pytest.mark.parametrize("make", BATTERY)
@pytest.mark.parametrize("r", [-4.0, -2.0, -1.2, -0.8, -0.3, -0.05])
def test_harmonic_fixed_point_is_the_dividing_line(make, r):
    """I.17(g): at r ≥ −1 a rung fixed point is a supersolution of the charged operator and lies above Γ̄; at
    r ≤ −1 a subsolution, below Γ̄. I.17(h), existence: every r < 0 has a fixed point on every productive skeleton."""
    g = make()
    gamma, sys = equal_system(g, 4)
    x = op.rung_fixed_point(sys, r).expected_charge
    gbar = g.price(charge=gamma).solved_charge.array
    phi = op.operator(sys, x)
    if r >= -1:
        assert np.all(phi <= x * (1 + 1e-9)) and np.all(gbar <= x * (1 + 1e-9))
    else:
        assert np.all(phi >= x * (1 - 1e-9)) and np.all(x <= gbar * (1 + 1e-9))


@pytest.mark.parametrize("r", [0.0, 0.5, 2.0])
def test_witness_branching_has_no_rung_fixed_point_at_or_above_zero(r):
    """I.17(h), W-I.17(h): on `R -> "t" | R R` at every r ≥ 0 the rung value is at least the arithmetic mean of the production charges, which exceeds the state: no fixed point, and `rung_fixed_point` refuses; at r < 0 one exists."""
    g = W_I_17_h.grammar()
    gamma = np.array([1.5, 0.7])
    sys = solve.global_system(g, gamma, np.ones(2))
    shape = op.mean_shape_operator(sys, r)
    for x in (0.0, 1.0, 10.0, 1e6):
        u = op.through(sys, np.array([x]))
        assert shape(np.array([x]))[0] >= u.mean() * (1 - 1e-12) > x
    with pytest.raises(scfg.SolveFailed):
        op.rung_fixed_point(sys, r)
    assert op.rung_fixed_point(sys, -0.5).residual <= 1e-10
