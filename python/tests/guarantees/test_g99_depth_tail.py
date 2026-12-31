"""G99 -- the depth tail: an a priori geometric bound read off the pricing, and the exact rate of a subcritical law.

Guarantee G99 (quoted):

    "The depth tail falls at least geometrically at a rate read off the pricing (I.47); at every rule its `n`-th root
    tends to the spectral radius of the mean matrix on the rules reached from it, the rule included, and at an
    irreducible mean matrix the tail stays within constant factors of the `n`-th power of the spectral radius (I.54)."

Chapter 3 and Appendix C: I.47(a)–(b), I.54(a)–(c) with W-I.54 and the periodic witness of (c). Lean:
`PricedGrammars.Book.ChapterI.depth_tail`, `PricedGrammars.Book.ChapterI.one_sub_iterate_evalReal_le`,
`PricedGrammars.Book.ChapterI.tendsto_sum_mul_tsum_lt_height_rowsLaw_div_pow`,
`PricedGrammars.Book.ChapterI.tsum_lt_height_rowsLaw_le_and_isTheta`,
`PricedGrammars.Book.ChapterI.witness_chainPair_not_twoSided`, `PricedGrammars.Book.ChapterI.witness_swapGrammar_survival_periodic`,
`PricedGrammars.Book.ChapterI.witness_swapGrammar_survival`. Public entry: `scfg.phases.depth_tail(grammar, Q, depth)`
(the tree iteration in complement form, `scfg.finishing.complement_iterate`).

Oracles (independent): the tail by my own plain iteration `1 − T_P^n(0)` (`tree_step` of `test_g105_phases`), and by
the heights of 3000 seeded draws per rule (`PricedGrammar.sample(rule=R)`; a finite sample, within 5 standard
errors); `M^n` by numpy powers of my own mean matrix; the solved charges, the charge per node and `γ_min` from the
pricing's own fields (the bound's inputs, not its subject); `ρ` and the Perron vectors by `numpy.linalg.eig`. Priced
grammars at random share vectors on every battery shape, at the step, unit and Diversity charges (each made concrete
by `charge.resolve` and priced on the full skeleton: I.47 states no cut arm). I.54 at safe laws of every cyclic
shape; its two-sided clause and (c) at the irreducible and the primitive ones, with the book's witnesses for the
reducible and the periodic case.
"""

from __future__ import annotations

import math

import numpy as np
import oracle as O
import pytest
from test_g105_phases import tree_step

import scfg
from scfg import charge as charges
from scfg import phases

FAMILIES = {"step": None, "unit": scfg.UnitCharge(), "diversity": scfg.DiversityCharge()}


def priced(g, family, seed):
    rng = np.random.default_rng([seed, len(g.productions)])
    gamma = charges.resolve(FAMILIES[family], g).values
    return g.price(charge=gamma, shares=O.random_shares(g, rng, 0.8)), gamma


def height(d) -> int:
    """The number of nodes on a longest root-to-leaf path (I.D27)."""
    return 1 + max((height(c) for c in d.children), default=0)


@pytest.mark.parametrize("family", sorted(FAMILIES))
def test_I47_a_the_depth_tail_of_a_safe_law(grammar, family):
    """I.47(a): at every priced grammar the probability of a node at depth `n` is `1 − Y_n(R)` (my plain iteration, and
    the heights of 3000 draws from each of the first three rules for `n ≤ 4`), and
    `1 − Y_n(R) ≤ Σ_S (M^n)(R, S) ≤ (Γ̄(R)/γ_min)(1 − min_{R′} d(R′)/Γ̄(R′))^n` for `n ≤ 60`, with
    `1 − min d/Γ̄ ≤ 1 − γ_min/max Γ̄ < 1`."""
    p, gamma = priced(grammar, family, 47)
    P = p.probabilities.array
    tail = phases.depth_tail(grammar, P, 60)
    y = np.zeros(len(grammar.n))
    for n in range(61):
        assert np.allclose(tail[n], 1 - y, atol=1e-12)
        y = tree_step(grammar, P, y)
    rng = np.random.default_rng(470)
    for R in range(min(3, len(grammar.n))):
        hs = np.array([height(d) for d in p.sample(3000, seed=rng, rule=grammar.rules[R])])
        for n in range(5):
            f = np.mean(hs > n)
            assert abs(f - tail[n, R]) <= 5 * math.sqrt(max(tail[n, R] * (1 - tail[n, R]), 1e-6) / len(hs))
    M = O.mean_matrix(grammar, P)
    gbar = p.solved_charge.array
    d = np.bincount(grammar.prod_rule, P * gamma, minlength=len(grammar.n))
    rate = 1 - np.min(d / gbar)
    assert rate <= 1 - gamma.min() / gbar.max() + 1e-15 and 1 - gamma.min() / gbar.max() < 1
    Mn = np.eye(len(grammar.n))
    for n in range(61):
        row = Mn.sum(axis=1)
        assert np.all(tail[n] <= row * (1 + 1e-12) + 1e-300)
        assert np.all(row <= gbar / gamma.min() * rate**n * (1 + 1e-9) + 1e-300)
        Mn = Mn @ M


def test_I47_b_the_classical_form(grammar):
    """I.47(b): `𝟙 − 𝔉^n(0) ≤ 𝔉′(𝟙)^n 𝟙` for the probabilistic system of every proper law, in every phase (the tree
    system at `Q`, its mean matrix `M_Q`), `n ≤ 40`."""
    from test_g105_phases import laws_in_every_phase

    for _, Q in laws_in_every_phase(grammar, seed=6):
        tail = phases.depth_tail(grammar, Q, 40)
        M, v = O.mean_matrix(grammar, Q), np.ones(len(grammar.n))
        for n in range(41):
            assert np.all(tail[n] <= v * (1 + 1e-12))
            v = M @ v


def left_vector(M, rho):
    """A non-negative left eigenvector of `M` at `ρ` (my own `numpy.linalg.eig`; None when the floats give none)."""
    w, U = np.linalg.eig(M.T)
    i = int(np.argmin(np.abs(w - rho)))
    u = U[:, i].real
    u = u * np.sign(u[np.argmax(np.abs(u))])
    return u if np.all(u >= -1e-10) else None


def horizon(rho, most):
    """The deepest depth (at most `most`) at which `ρ^n` stays far above the smallest double."""
    return int(min(most, 300 / -math.log(rho)))


def safe_cyclic_laws(g):
    out = []
    for family in ("step", "unit"):
        p, _ = priced(g, family, 54)
        P = p.probabilities.array
        if O.rho(O.mean_matrix(g, P)) > 1e-9:
            out.append(P)
    if not out:
        pytest.skip("an acyclic shape: rho = 0, every derivation has bounded height (I.54 reads 0 < rho)")
    return out


def test_I54_a_the_perron_projection_decays_monotonically(grammar):
    """I.54(a): for a non-negative left eigenvector `u` at `ρ`, `a_n/ρ^n` is non-increasing (to rounding, `n ≤ 300`) and,
    at a strictly positive `u`, converges to `c > 0` (the last 100 ratios within `1e-6` relative of each other)."""
    for P in safe_cyclic_laws(grammar):
        M = O.mean_matrix(grammar, P)
        rho = O.rho(M)
        u = left_vector(M, rho)
        if u is None:
            continue
        N = horizon(rho, 300)
        tail = phases.depth_tail(grammar, P, N)
        ratios = (tail @ np.clip(u, 0, None)) / rho ** np.arange(N + 1)
        assert np.all(np.diff(ratios) <= 1e-9 * ratios[:-1])
        if np.all(u > 1e-9):
            assert ratios[-1] > 0 and np.ptp(ratios[-N // 3:]) <= 1e-6 * ratios[-1]


def test_I54_b_every_rule(grammar):
    """I.54(b): with `u` strictly positive, `Q_R(a node at depth n) ≤ (Σ_T u_T/u_R) ρ^n` for every `n ≤ 300`; at an
    irreducible `M_Q` the ratio `Q_R(depth n)/ρ^n` stays within a fixed band (over `n ∈ [100, 300]` within the band its
    values on `[100, 150]` set, widened by a factor of two), and the rate read off the pricing is at least `ρ`."""
    from test_g105_phases import irreducible

    for family in ("step", "unit", "diversity"):
        p, gamma = priced(grammar, family, 540)
        P = p.probabilities.array
        M = O.mean_matrix(grammar, P)
        rho = O.rho(M)
        if rho < 1e-9:
            pytest.skip("an acyclic shape (rho = 0)")
        d = np.bincount(grammar.prod_rule, P * gamma, minlength=len(grammar.n))
        assert rho <= 1 - np.min(d / p.solved_charge.array) + 1e-12
        u = left_vector(M, rho)
        N = horizon(rho, 300)
        tail = phases.depth_tail(grammar, P, N)
        if u is not None and np.all(u > 1e-9):
            assert np.all(tail <= (u.sum() / u)[None, :] * rho ** np.arange(N + 1)[:, None] * (1 + 1e-9))
        if irreducible(grammar):
            ratio = tail / rho ** np.arange(N + 1)[:, None]
            lo, hi = ratio[N // 3:N // 2].min(axis=0), ratio[N // 3:N // 2].max(axis=0)
            assert np.all(ratio[N // 3:] >= 0.5 * lo) and np.all(ratio[N // 3:] <= 2 * hi) and np.all(lo > 0)


def test_I54_witness_the_reducible_case():
    """W-I.54: at `β = 1/2`, `Q_A(depth n) = (1/2)^n (1 + n/2)` exactly (no `c₂`); at `β = 1/4`, `Q_B(depth n) = (1/4)^n`
    and `Q_A(depth n) = 2(1/2)^n − (1/4)^n` (no `c₁`); `ρ = 1/2` at both."""
    from witnesses import W_I_54 as W

    g = W.grammar()
    n = np.arange(80)
    for beta in (0.5, 0.25):
        Q = W.law(beta)
        assert O.rho(O.mean_matrix(g, Q)) == pytest.approx(0.5)
        tail = phases.depth_tail(g, Q, 79)
        if beta == 0.5:
            assert np.allclose(tail[:, 0], 0.5**n * (1 + n / 2), rtol=1e-12, atol=0)
            assert tail[-1, 0] / 0.5**79 > 40  # grows like n/2: no constant bounds it
        else:
            assert np.allclose(tail[:, 1], 0.25**n, rtol=1e-12, atol=0)
            assert np.allclose(tail[:, 0], 2 * 0.5**n - 0.25**n, rtol=1e-12, atol=0)
            assert tail[-1, 1] / 0.5**79 < 1e-20  # falls like 2^{-n}: no positive constant bounds it below


def test_I54_c_primitive(grammar):
    """I.54(c): at a primitive `M_Q`, `Q_R(depth n)/ρ^n → c v_R`: at `n = 400` the ratios over `v_R` agree across the rules
    to `1e-6` relative (one constant `c`); the battery's periodic shape, and W-I.54(c) (ratios alternating `1`, `2`), show
    the clause fails without primitivity, the Kind witness at `(1/2, 1/2)` has `Q_A(depth n) = 2^{−n}` exactly."""
    from test_g105_phases import irreducible

    if not irreducible(grammar):
        pytest.skip("(c) reads an irreducible mean matrix")
    for P in safe_cyclic_laws(grammar):
        M = O.mean_matrix(grammar, P)
        w, V = np.linalg.eig(M)
        i = int(np.argmax(w.real))
        rho, v = w[i].real, np.abs(V[:, i].real)
        primitive = np.all(np.linalg.matrix_power((M > 0).astype(float), len(grammar.n) ** 2) > 0)
        N = horizon(rho, 400)
        tail = phases.depth_tail(grammar, P, N + 1)
        if primitive:
            c = tail[N] / rho**N / v
            assert np.ptp(c) <= 1e-6 * c.max()
        else:
            ratio = tail[:, 0] / rho ** np.arange(N + 2)
            assert abs(ratio[N] - ratio[N + 1]) > 1e-3 * ratio[N]  # the even and odd depths keep apart
    from witnesses import W_I_54_c as W

    g = W.grammar()
    ratio = phases.depth_tail(g, W.LAW, 30)[:, 0] / 0.25 ** np.arange(31)
    assert np.allclose(ratio[0::2], 1.0, rtol=1e-12) and np.allclose(ratio[1::2], 2.0, rtol=1e-12)
    assert np.allclose(phases.depth_tail(g, W.KIND_LAW, 30)[:, 0], 0.5 ** np.arange(31), rtol=1e-12)


def test_I54_c_primitive_on_several_rules():
    """I.54(c) on a second multi-rule primitive grammar (the battery's one, `costs`, runs in `test_I54_c_primitive`): the
    agreement of `Q_R(depth n)/(ρ^n v_R)` across the rules is read on VI.37(c)'s primitive grammar (the grammar
    `test_g105_limit_laws.EXTRA` adds), at safe laws priced at the step and the Diversity charge: one constant `c`, to
    1e-6 relative, at `n = 400`."""
    from test_g105_limit_laws import EXTRA

    g = scfg.Grammar.from_text(EXTRA["VI.37(c)"])
    for family in ("step", "diversity"):
        P = priced(g, family, 541)[0].probabilities.array
        M = O.mean_matrix(g, P)
        w, V = np.linalg.eig(M)
        i = int(np.argmax(w.real))
        rho, v = w[i].real, np.abs(V[:, i].real)
        N = horizon(rho, 400)
        c = phases.depth_tail(g, P, N)[N] / rho**N / v
        assert np.ptp(c) <= 1e-6 * c.max() and c.min() > 0
