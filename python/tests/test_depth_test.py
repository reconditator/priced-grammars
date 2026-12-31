"""The certificate frame of bounded depth: `certificate.depth_test` against III.13(a)–(f) on the
battery, and the witnesses of III.14: the two-cluster root `Z_K` (W-III.14(a)), the two-rule grammar
(W-III.14(b)), and the one-rule clause (c)."""

import numpy as np
import pytest
from witnesses import W_III_14_a, W_III_14_b

from grammars import BATTERY
from scfg import operator as op
from scfg import solve
from scfg.certificate import depth_test


def setting(make, seed):
    rng = np.random.default_rng(seed)
    g = make()
    gamma = rng.uniform(0.3, 4.0, len(g.productions))
    m = rng.uniform(0.2, 1.0, len(g.productions))
    m = m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
    p = g.price(charge=gamma, shares=m)
    return solve.global_system(g, gamma, m), p.solved_charge.array, rng


def supersolutions(sys, gbar, rng, count=3):
    out = []
    for _ in range(count):
        x = float(rng.choice([1.05, 1.5, 3.0, 10.0])) * gbar * rng.uniform(1.0, 1.3, len(gbar))
        x = np.maximum(x, op.operator(sys, x))  # still a supersolution: Φ is monotone
        for _ in range(4 * len(gbar)):
            r = int(rng.integers(0, len(gbar)))
            x[r] = op.operator(sys, x)[r]
        assert solve.is_supersolution(sys, x)
        out.append(x)
    return out


def close(a, b, gbar, rel=1e-9):
    return np.all(np.abs(a - b) <= rel * gbar.max())


@pytest.mark.parametrize("make", BATTERY)
def test_frame_a_b_d_at_supersolutions(make):
    """III.13(a): x − x⁺ = (I − D_x)^{-1}e_x is a fixed point of Ψ ↦ e_x + D_xΨ and majorises every feasible
    profile; (b): x⁺ − Γ̄ ≤ Jξ, 0 ≤ Ψ_2 ≤ ξ, and Ψ_2 feasible ⇒ 2(x⁺ − Γ̄) ≤ ξ^rel_∞Γ̄; (d): (I − D_x)^{-1}Ψ_def =
    Ψ_2 − (x − x⁺) ≤ 0, zero exactly where ξ = 0 or x⁺ − Γ̄ = Jξ."""
    sys, gbar, rng = setting(make, 0)
    for x in supersolutions(sys, gbar, rng):
        t = depth_test(sys, x, gbar, 1)
        tol = 1e-9 * gbar.max()
        assert close(t.target, t.error - (t.newton - gbar), gbar)
        assert close(t.target, t.residual + t.tangent_x @ t.target, gbar)
        for s in (0.0, 0.3, 1.0):
            psi = s * t.target
            assert t.feasible(psi, 1e-12) and np.all(psi <= t.target + tol)
        if t.feasible(t.profile, 1e-12):
            assert np.all(t.profile <= t.target + tol)
            assert np.all(2 * (t.newton - gbar) <= t.error_norm * gbar + tol)
        assert np.all(t.newton - gbar <= t.tangent_fixed @ t.error + tol)
        assert np.all(t.profile >= 0) and np.all(t.profile <= t.error + tol)
        lhs = solve.resolvent_solve(t.tangent_x, t.defect)
        assert close(lhs, t.profile - t.target, gbar)
        assert np.all(lhs <= tol)


@pytest.mark.parametrize("make", BATTERY)
@pytest.mark.parametrize("K", [0, 1, 2, 4])
def test_frame_c_telescoping_at_every_state(make, K):
    """III.13(c), a pure identity at every state (supersolution or not): 𝒮_KΨ_def = Ψ_2 − 𝒮_K e_x − D_x^KΨ_2,
    and the depth-K test holds at R iff (𝒮_KΨ_def)(R) ≤ 0."""
    sys, gbar, rng = setting(make, 1)
    for x in (gbar * rng.uniform(0.5, 2.0, len(gbar)), supersolutions(sys, gbar, rng, 1)[0]):
        t = depth_test(sys, x, gbar, K)
        rhs = t.profile - t.truncated_sum(t.residual) - t.power(t.profile, K)
        assert close(t.truncated_defect, rhs, gbar)
        assert close(t.truncated_defect, -t.slack, gbar)
        clear = np.abs(t.slack) > 1e-9 * gbar.max()
        assert np.array_equal(t.holds[clear], (t.truncated_defect <= 0)[clear])


@pytest.mark.parametrize("make", BATTERY)
def test_frame_e_mixed_depth_operators(make):
    """III.13(e): every mixed-depth operator is monotone, has the unique fixed point x − x⁺, contracts
    max_R |v(R)|/tot(R) by max_R(1 − 1/tot(R)) < 1, and a mixed-depth test holding everywhere certifies one bit."""
    sys, gbar, rng = setting(make, 2)
    for x in supersolutions(sys, gbar, rng, 2):
        t = depth_test(sys, x, gbar, 1)
        dep = rng.integers(1, 4, len(gbar))
        assert np.all(t.total > 0)
        factor = float(np.max(1 - 1 / t.total))
        assert factor < 1
        u = rng.uniform(0, 2, len(gbar)) * gbar
        v = u + rng.uniform(0, 1, len(gbar)) * gbar
        Tu, Tv = t.operator(dep, u), t.operator(dep, v)
        assert np.all(Tu <= Tv + 1e-9 * gbar.max())
        def dist(a, b):
            return float(np.max(np.abs(a - b) / t.total))
        assert dist(Tu, Tv) <= factor * dist(u, v) * (1 + 1e-9) + 1e-12 * gbar.max()
        assert close(t.operator(dep, t.target), t.target, gbar)
        w = np.zeros(len(gbar))
        for _ in range(2000):  # the fixed point is unique: iteration from 0 reaches it
            w = t.operator(dep, w)
        assert close(w, t.target, gbar, 1e-6)
        mixed = np.array([t.slack_at(int(d))[i] >= 0 for i, d in enumerate(dep)])
        if mixed.all():
            assert np.all(2 * (t.newton - gbar) <= t.error_norm * gbar + 1e-9 * gbar.max())


@pytest.mark.parametrize("make", BATTERY)
def test_frame_f_where_depth_one_can_fail_and_the_defect_cap(make):
    """III.13(f): υ_R ≤ 1 + ξ^rel_∞/2 ⇒ the depth-one test holds at R; Ψ_def ≤ (ξ^rel_∞)²/(16(1+ξ^rel_∞))·Γ̄."""
    sys, gbar, rng = setting(make, 3)
    for x in supersolutions(sys, gbar, rng):
        t = depth_test(sys, x, gbar, 1)
        mu = t.error_norm
        ups = op.operator(sys, x) / gbar
        quiet = ups <= 1 + mu / 2 - 1e-12
        assert np.all(t.slack[quiet] >= -1e-9 * gbar.max())
        assert np.all(t.defect <= mu**2 / (16 * (1 + mu)) * gbar + 1e-9 * gbar.max())


# ------------------------------------------------------------------------------------- III.14 witnesses
@pytest.mark.parametrize("K", [1, 2, 3, 5, 8])
def test_witness_two_cluster_root_defeats_every_depth_up_to_K(K):
    """III.14(a), W-III.14(a): on `Z_K` (Γ̄ ≡ 1000·61K exactly, at equal shares) the state x = (1 + ξ^rel)Γ̄,
    ξ^rel = (17/20, 1, 1/2), is a strict supersolution with ξ^rel_∞ = 1; the one-bit bound
    ‖x⁺ − Γ̄‖_Γ̄ ≤ 1/3 holds; and at the root every depth-k test, k ≤ K, fails by at least 0.011·Γ̄."""
    g, gamma, gbar, x = W_III_14_a.two_cluster_root(K)
    p = g.price(charge=gamma)  # the escape charges are a difference of near-equal reciprocals: 1e-8 relative
    assert np.allclose(p.solved_charge.array, gbar, rtol=1e-8)
    sys = solve.global_system(g, gamma, np.ones(len(gamma)))
    assert np.all(op.operator(sys, x) < x)
    for k in range(1, K + 1):
        t = depth_test(sys, x, gbar, k)
        assert t.error_norm == pytest.approx(1.0, abs=1e-12)
        assert float(np.max(np.abs(t.newton - gbar) / gbar)) <= 1 / 3
        assert t.slack[0] <= -0.011 * gbar[0]
        assert not t.certifies


def test_witness_depth_two_defeated_on_two_rules():
    """III.14(b), W-III.14(b): Γ̄ ≡ 10⁶, x = (3, 2)·10⁶ a supersolution with ξ^rel_∞ = 2; at X the depth-one and
    depth-two tests both fail."""
    g, gamma, gbar, x = W_III_14_b.instance()
    assert np.allclose(g.price(charge=gamma).solved_charge.array, gbar, rtol=1e-12)
    sys = solve.global_system(g, gamma, np.ones(len(gamma)))
    assert solve.is_supersolution(sys, x, 0.0)
    for K in (1, 2):
        t = depth_test(sys, x, gbar, K)
        assert t.error_norm == pytest.approx(2.0, abs=1e-12)
        assert not t.holds[0] and t.slack[0] < -1e-3 * gbar[0]


def test_one_rule_does_not_suffice():
    """III.14(c) on W-III.14(b)'s rule Y (it references only itself): Ψ_def(Y) ≤ 0 at every supersolution; < 0
    once ξ^rel_∞ > 0 is reached at Y; and the supersolution with ξ(Y) = 0 (x = Γ̄ at Y, (1 + μ)Γ̄ elsewhere) exists at
    every μ > 0 and has Ψ_def(Y) = 0. A rule of terminal productions only with ξ^rel_R = ξ^rel_∞ has Ψ_def(R) = 0."""
    g, gamma, gbar, _ = W_III_14_b.instance()
    sys = solve.global_system(g, gamma, np.ones(len(gamma)))
    rng = np.random.default_rng(5)
    for mu in (0.1, 1.0, 5.0):
        x = (1 + mu) * gbar
        t = depth_test(sys, x, gbar, 1)
        assert t.defect[1] < 0
        y = gbar * np.array([1 + mu, 1.0])
        assert solve.is_supersolution(sys, y, 1e-12)
        t = depth_test(sys, y, gbar, 1)
        assert t.error_norm == pytest.approx(mu) and abs(t.defect[1]) <= 1e-9 * gbar[1]
    for x in supersolutions(sys, gbar, rng):
        assert depth_test(sys, x, gbar, 1).defect[1] <= 1e-9 * gbar[1]
    # a rule of terminal productions only: R in `R -> "a" | "b"`, any μ
    from witnesses import W_I_17_e

    h = W_I_17_e.grammar()
    gamma_h = W_I_17_e.charge(1.0, 3.0)
    sys_h = solve.global_system(h, gamma_h, np.ones(2))
    gbar_h = h.price(charge=gamma_h).solved_charge.array
    for mu in (0.5, 2.0):
        t = depth_test(sys_h, (1 + mu) * gbar_h, gbar_h, 1)
        assert abs(t.defect[0]) <= 1e-12 * gbar_h[0]
