"""G53 - share shrink toward any base grammar's shares keeps an a-priori safety margin.

Guarantee G53 (quoted):

    "Share shrink toward any base grammar's shares keeps an a-priori safety margin depending on the shrink
    coefficient and the base."

(VI.26, Lean `PricedGrammars.Book.ChapterVI.shrinkToward_base_margins`, `PricedGrammars.Book.ChapterVI.spectralRadius_le_retirementMargin_of_adaptMargin`: m' = (1 - lambda) m +
lambda m0; (a) m' >= lambda m0 > 0; (b) rho <= 1 - delta_ret(lambda theta_{m0}) at every charge, theta the witness share
of III.D11 (the depth-lowering share `PricedGrammars.Skeleton.witnessShare`); (c) Γ̄ <= B_{gamma, lambda m0}, rho <= 1 - γ_min / max B; (d) at m0 = 1 this implies
VI.17; (e) one skeleton and one charge.)

Checked on every battery shape at random charges, with bases and inputs from log-normal laws (spread 1 and 2.5),
near-face inputs and an external base read through IMPORT (`import_probabilities`):
  * shares exactly (1 - lambda) m + lambda m0 for a base given as a pricing, as a share vector, and as an imported
    law; every share >= lambda m0 > 0 (strictly positive although the input may be a near-face share vector);
  * `witness_share(g, m0)` equals my own theta_{m0}: III.D11's max over DEPTH-LOWERING choices (one production per
    rule, every rule it references of strictly smaller productive depth, I.D1) of min_R m0_{p_R}/n_R — not the larger
    max over every finishing selection; on `S -> A | x`, `A -> S | y` at m0 = (1.9, 0.1; 1, 1) it is 0.05 (the
    finishing-selection value is 0.5) and the margin at lambda = 1 is 1 - sqrt(1 - 0.05^2);
    `shrink_margin(g, lam, toward)` equals 1 - ... = delta_ret(lam theta, |V|) of my formula and depends on the base
    and lambda, not on the input or the charge;
  * the spectral radius of every shrunk pricing (my own solver) is at most 1 minus that margin;
  * the charge-aware margin: Γ̄ <= B_{gamma, lambda m0} along every depth-lowering choice (B of I.D9 computed by me;
    the Lean's `shrinkStructuralBound` is B along one such choice) and rho <= 1 - γ_min / max B;
  * (d) toward equal shares the margin is at least that of `shrink_margin(g, lam)` (equal shares as base);
  * (e) a base at another charge is refused;
  * a masked `Estimate` (a closed share vector with zeros, from a tiny corpus) may be shrunk toward a base: the result
    is strictly positive on the whole skeleton, within the margin;
  * WITNESS (VI.26, VI.15(c)): interpolating the output ROWS toward a base can be supercritical (the two laws of the
    G44 witness, midpoint radius 1.1), while shrinking the shares toward the base's shares is safe.
"""

import math

import l3oracle as L
import numpy as np
import oracle as O
import pytest
from test_g45_shrink_margin import near_face

import scfg

LAMS = (1.0, 0.5, 0.2, 0.05)


def _pair(g, seed, spread):
    rng = np.random.default_rng([seed, 41])
    gamma = O.random_charge(g, rng, 1e-3, 1e3)
    return gamma, O.random_shares(g, rng, spread), O.random_shares(g, rng, spread), near_face(g, rng)


@pytest.mark.parametrize("lam", LAMS)
@pytest.mark.parametrize("seed", range(2))
@pytest.mark.parametrize("spread", [1.0, 2.5])
def test_shrink_toward_a_base_is_exact_and_within_the_margin(grammar, lam, seed, spread):
    g = grammar
    gamma, m, m0, face = _pair(g, seed, spread)
    base = g.price(charge=gamma, shares=m0)
    theta = L.witness_share(g, m0)
    assert scfg.moves.witness_share(g, m0) == pytest.approx(theta, rel=1e-12)
    mg = scfg.moves.shrink_margin(g, lam, base)
    assert mg.margin == pytest.approx(L.delta_ret(lam * theta, len(g.n)), rel=1e-9)
    assert scfg.moves.shrink_margin(g, lam, m0).margin == pytest.approx(mg.margin, rel=1e-12)  # share vector form
    sels = list(L.depth_lowering_selections(g))
    for src in (m, face):
        p = g.price(charge=gamma, shares=src)
        for toward in (base, m0):
            s = scfg.moves.shrink(p, lam, toward=toward)
            m2 = s.shares.array
            assert np.allclose(m2, (1 - lam) * src + lam * m0, rtol=1e-12, atol=1e-14)
            assert np.all(m2 >= lam * m0 - 1e-15) and np.all(m2 > 0)
            assert L.is_share_vector(g, m2)
            gbar = L.robust_solve(g, gamma, m2)
            P, _ = O.output(g, gamma, m2, gbar)
            r = O.rho(O.mean_matrix(g, P))
            assert r < 1.0 and r <= 1.0 - mg.margin + 1e-12, (r, mg)
            c = gamma.min()
            for sel in sels:
                B = L.structural_bound(g, gamma, lam * m0, sel)
                assert np.all(gbar <= B * (1 + 1e-9))
                assert r <= 1.0 - c / B.max() + 1e-12
        assert np.allclose(p.shrink(lam, toward=base).shares.array, scfg.moves.shrink(p, lam, toward=base).shares.array)


@pytest.mark.parametrize("lam", LAMS)
def test_toward_equal_shares_margin_is_at_least_the_charge_free_one(grammar, lam):
    g = grammar
    ones = np.ones(len(g.productions))
    assert L.witness_share(g, ones) >= 1.0 / g.n.max() - 1e-15  # theta_1 >= 1/n_max
    assert scfg.moves.shrink_margin(g, lam, ones).margin >= scfg.moves.shrink_margin(g, lam).margin - 1e-18


def test_witness_share_is_the_depth_lowering_share_on_the_probe():
    """III.D11 / VI.26(b) on `S -> A | x`, `A -> S | y` at m0 = (1.9, 0.1; 1, 1): the depth-lowering productions are
    `S -> x` and `A -> y` (S and A both have depth one), so theta = min(0.1/2, 1/2) = 0.05, while the best FINISHING
    selection (`S -> A`, `A -> y`) would give 0.5; the margin at lambda = 1 is delta_ret(0.05, 2) = 1 - sqrt(1 - 0.05^2)
    = 0.0012507822…, and every shrunk pricing obeys rho <= 1 - that margin."""
    g = scfg.Grammar.from_text('S -> A | "x"\nA -> S | "y"')
    m0 = np.array([1.9, 0.1, 1.0, 1.0])
    assert L.witness_share(g, m0) == pytest.approx(0.05, rel=1e-15)
    assert L.finishing_witness_share(g, m0) == pytest.approx(0.5, rel=1e-15)
    assert scfg.moves.witness_share(g, m0) == pytest.approx(0.05, rel=1e-12)
    want = 1.0 - math.sqrt(1.0 - 0.05**2)
    assert want == pytest.approx(0.0012507822, abs=1e-10)
    assert L.delta_ret(0.05, 2) == pytest.approx(want, rel=1e-12)
    for lam in (1.0, 0.4):
        assert scfg.moves.shrink_margin(g, lam, m0).margin == pytest.approx(L.delta_ret(lam * 0.05, 2), rel=1e-9)
    rng = np.random.default_rng(53)
    for _ in range(20):
        gamma = O.random_charge(g, rng, 1e-3, 1e3)
        p = g.price(charge=gamma, shares=O.random_shares(g, rng, 2.0))
        s = scfg.moves.shrink(p, 1.0, toward=m0)
        assert L.own_rho_of_priced(s)[0] <= 1.0 - want + 1e-12


@pytest.mark.parametrize("seed", range(3))
def test_external_base_read_through_import(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 1, rho_max=0.8)
    base = g.import_probabilities(O.law_dict(g, inst.P), charge=inst.gamma)  # m0 = chi^{-1}(Q_base)
    assert np.allclose(base.shares.array, O.read_off(g, inst.gamma, inst.P), rtol=1e-7)
    rng = np.random.default_rng(seed)
    p = g.price(charge=inst.gamma, shares=O.random_shares(g, rng, 1.5))
    for lam in (0.3, 0.9):
        s = scfg.moves.shrink(p, lam, toward=base)
        assert np.allclose(s.shares.array, (1 - lam) * p.shares.array + lam * base.shares.array, rtol=1e-9)
        assert L.own_rho_of_priced(s)[0] <= 1.0 - scfg.moves.shrink_margin(g, lam, base).margin + 1e-12


def test_a_base_at_another_charge_is_refused():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    p = g.price(charge=np.array([1.0, 1.0]))
    q = g.price(charge=np.array([2.0, 0.5]))
    with pytest.raises(scfg.InvalidArgument):
        scfg.moves.shrink(p, 0.3, toward=q)


@pytest.mark.parametrize("seed", range(3))
def test_masked_estimate_is_shrunk_into_the_open_simplex(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 1, rho_max=0.8)
    trees, _, _ = L.draw_corpus(g, inst.P, 2, 90 + seed, inst.gamma)
    fit = scfg.estimate(g, trees, charge=inst.gamma)
    rng = np.random.default_rng(seed)
    m0 = O.random_shares(g, rng, 1.0)
    base = g.price(charge=inst.gamma, shares=m0)
    for lam in (0.5, 0.1):
        s = scfg.moves.shrink(fit, lam, toward=base)  # an Estimate in, an Estimate out
        assert not s.masked
        want = (1 - lam) * fit.shares.array + lam * m0
        assert np.allclose(s.shares.array, want, rtol=1e-10, atol=1e-14)
        assert np.all(s.shares.array >= lam * m0 - 1e-15)
        assert L.own_rho_of_priced(s.priced)[0] <= 1.0 - scfg.moves.shrink_margin(g, lam, base).margin + 1e-12


def test_witness_row_interpolation_toward_a_base_is_unsafe_share_interpolation_is_safe():
    g = scfg.Grammar.from_text('R1 -> R2 R2 | ε\nR2 -> R1 R1 | ε')
    m, base_m = np.array([1.98, 0.02, 1.68, 0.32]), np.array([1.68, 0.32, 1.98, 0.02])
    _, P1, *_ = L.own(g, np.ones(4), m)
    _, P0, *_ = L.own(g, np.ones(4), base_m)
    assert O.rho(O.mean_matrix(g, 0.5 * P1 + 0.5 * P0)) == pytest.approx(1.1, abs=1e-9)  # rows toward the base: critical+
    s = scfg.moves.shrink(g.price(shares=m), 0.5, toward=g.price(shares=base_m))
    assert L.own_rho_of_priced(s)[0] < 1.0
    assert L.own_rho_of_priced(s)[0] <= 1.0 - scfg.moves.shrink_margin(g, 0.5, base_m).margin + 1e-12


# ------------------------------------------------------------------------------- `moves.shrink_bound` (VI.26(c))
@pytest.mark.parametrize("lam", (0.5, 0.2))
def test_charge_aware_margin_toward_a_base_reported_by_shrink_bound(grammar, lam):
    """VI.26(c) through `moves.shrink_bound(g, lam, m0, gamma)`: the bound is my B_{gamma, lambda m0} along one
    depth-lowering choice (the Lean's `shrinkStructuralBound`); every shrunk pricing toward m0 (my own solver) has Γ̄ <= B and rho <= 1 - γ_min / max B."""
    g = grammar
    gamma, m0, m, face = _pair(g, 5, 1.0)
    out = scfg.moves.shrink_bound(g, lam, m0, gamma)
    B = out.bound.array
    assert any(np.allclose(B, L.structural_bound(g, gamma, lam * m0, sel), rtol=1e-9)
               for sel in L.depth_lowering_selections(g))
    assert out.explicit_bound is None and out.spectral_radius_bound == pytest.approx(1 - gamma.min() / B.max())
    for x in (m, face):
        m2 = (1 - lam) * x + lam * m0
        gbar = O.solve_fixed_point(g, gamma, m2)
        P, _ = O.output(g, gamma, m2, gbar)
        assert np.all(gbar <= B * (1 + 1e-9))
        assert O.rho(O.mean_matrix(g, P)) <= out.spectral_radius_bound + 1e-12
