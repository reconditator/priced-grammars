"""G10 — no certificate of bounded depth certifies one bit (the library's frame).

Guarantee G10 (quoted):

    "Fair iteration converges at the global linear rate `1 − υ_min` (III.D8; warm starts included); Newton and policy
    iteration from any supersolution converge to `Γ̄` with their rate and one-bit-per-iteration bounds; … the
    supersolution certificate bounds `Γ̄`; no certificate of bounded depth can certify the one-bit bound on every
    admissible grammar; the stopping rule with tolerance in `(0, γ_min)` is sound; a Newton step from any trial
    state with `ρ(D_x) < 1` gives a supersolution."

Guarantee G10 (the clause quoted):

    "... no certificate of bounded depth can certify the one-bit bound on every admissible grammar ..."

(Chapter 5: III.D10 the frame, III.13 its soundness, III.14 the witnesses.) `test_g10_solver.py` checks III.14(b) on its
own oracle; here the library's `certificate.depth_test` is read against MY OWN frame
written from the Lean definitions (`chargedCertProfile`, `chargedDepthSlack`: Ψ_2 = max(ξ − ξ^rel_∞Γ̄/2, ξ − Jξ, 0),
slack = Σ_{k<K} D_x^k e_x + D_x^KΨ_2 − Ψ_2), and the family W-III.14(a) is built and checked member by member:
at `Z_K` every depth k ≤ K fails at the root by at least 0.011·Γ̄ while the one-bit bound holds (III.14(a)).
"""

import numpy as np
import pytest
from witnesses import W_III_14_a, W_III_14_b

import scfg.solve as S
from scfg.certificate import depth_test


def my_tangent(sys, x):
    """D_x(R,S) = (Φ(x)(R)²/n_R) Σ_{p∈R} m_p c_p(S)/γ_x(p)², dense (I.D7)."""
    C = sys.C.toarray() if hasattr(sys.C, "toarray") else np.asarray(sys.C, float)
    gamma_x = sys.gamma + C @ x
    D = np.zeros((sys.size, sys.size))
    np.add.at(D, sys.rule_of, (sys.m / gamma_x**2)[:, None] * C)
    return D * (S.operator(sys, x) ** 2 / sys.n)[:, None]


def my_frame(sys, gbar, x, K):
    """(Ψ_2, slack at depth K, x⁺), dense, from the Lean definitions."""
    Dx, J = my_tangent(sys, x), my_tangent(sys, gbar)
    xi = x - gbar
    mu = float(np.max(np.abs(xi) / gbar))
    psi = np.maximum(np.maximum(xi - mu * gbar / 2, xi - J @ xi), 0.0)
    e = x - S.operator(sys, x)
    trunc = sum((np.linalg.matrix_power(Dx, k) @ e for k in range(K)), np.zeros(len(x)))
    slack = trunc + np.linalg.matrix_power(Dx, K) @ psi - psi
    x_plus = x - np.linalg.solve(np.eye(len(x)) - Dx, e)
    return psi, slack, x_plus


@pytest.mark.parametrize("K", [1, 2, 3])
def test_library_frame_equals_mine(grammar, K):
    """The library's Ψ_2, depth-K slack and Newton step equal my own, at random supersolutions of the battery."""
    rng = np.random.default_rng(K)
    gamma = rng.uniform(0.3, 4.0, len(grammar.productions))
    m = np.ones(len(grammar.productions))
    sys = S.global_system(grammar, gamma, m)
    gbar = grammar.price(charge=gamma).solved_charge.array
    for scale in (1.1, 2.0, 7.0):
        x = scale * gbar
        r = int(rng.integers(0, len(gbar)))
        x[r] = S.operator(sys, x)[r]
        t = depth_test(sys, x, gbar, K)
        psi, slack, x_plus = my_frame(sys, gbar, x, K)
        assert np.allclose(t.profile, psi, atol=1e-10 * gbar.max())
        assert np.allclose(t.slack, slack, atol=1e-9 * gbar.max())
        assert np.allclose(t.newton, x_plus, rtol=1e-10)


@pytest.mark.parametrize("K", [1, 2, 4, 6, 10])
def test_no_bounded_depth_on_the_two_cluster_family(K):
    """III.14(a) on the member Z_K of W-III.14(a): a strict supersolution at ξ^rel_∞ = 1, the one-bit bound
    ‖x⁺ − Γ̄‖_Γ̄ ≤ (ξ^rel_∞)²/(2ξ^rel_∞ + 1) = 1/3 holds, and every certificate of depth at most K fails at the root by a
    margin ≥ 0.011·Γ̄ (my own frame and the library's agree)."""
    g, gamma, gbar, x = W_III_14_a.two_cluster_root(K)
    sys = S.global_system(g, gamma, np.ones(len(gamma)))
    assert np.max(np.abs(S.operator(sys, gbar) - gbar) / gbar) < 1e-12   # Γ̄ ≡ 1000·61K is the fixed point
    assert np.all(S.operator(sys, x) < x)
    for k in range(1, K + 1):
        _, slack, x_plus = my_frame(sys, gbar, x, k)
        assert slack[0] <= -0.011 * gbar[0]
        assert depth_test(sys, x, gbar, k).slack[0] == pytest.approx(slack[0], rel=1e-9)
        assert float(np.max(np.abs(x_plus - gbar) / gbar)) <= 1 / 3


def test_depth_two_defeated_through_the_library():
    """III.14(b) through `depth_test`: on W-III.14(b) the depth-one and depth-two tests fail at X."""
    g, gamma, gbar, x = W_III_14_b.instance()
    sys = S.global_system(g, gamma, np.ones(len(gamma)))
    for K in (1, 2):
        assert not depth_test(sys, x, gbar, K).holds[0]
