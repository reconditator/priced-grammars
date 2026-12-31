"""G105 -- the dial: a law read at every share scale above its spectral radius, through the thinned grammar, to both ends.

Guarantee G105 (quoted):

    "A law's read-off at share scale `𝔰` above its spectral radius (I.43) is, at share scale at least one, the share
    read-off of the law thinned to retention `1/𝔰`, added up over the thinned copies of each production; its gap to
    its spectral radius is exact; and as `𝔰` falls to the spectral radius the read-off converges at every production,
    to a named limit, which at each component of top spectral radius is the share vector of the size-biased production
    law (I.44)."

Clauses: I.D22 (share scale, discounted expected charge), I.D23 (the chart at a share scale, its read-off), I.D24 (the
thinned skeleton, the thinned law), I.D25 (Perron vectors, the size-biased production law and its share vector);
I.43(a)–(f); I.44(a)–(f). Lean: `PricedGrammars.Book.ChapterI.lawFamily_prices`, `PricedGrammars.Book.ChapterI.lawFamily_bij`,
`PricedGrammars.Book.ChapterI.shareScale_lawFamilyShares`, `PricedGrammars.Book.ChapterI.shareScaleChart_bijection`,
`PricedGrammars.Book.ChapterI.componentRadius_isInf_shareScale`, `PricedGrammars.Book.ChapterI.realRadius_lt_one_iff_shareScale`,
`PricedGrammars.Book.ChapterI.shareScale_sub_chargePerNode_div_bounds`,
`PricedGrammars.Book.ChapterI.sizeBiasedLaw_eq_zero_iff_isExit_and_sizeBiasedShares`,
`PricedGrammars.Book.ChapterI.hasSum_discountedExpectedCharge_pos`, `PricedGrammars.Book.ChapterI.thinned_chart`,
`PricedGrammars.Book.ChapterI.shareScale_exact_gap`, `PricedGrammars.Book.ChapterI.tendsto_shareScaleReadOff_atTop`,
`PricedGrammars.Book.ChapterI.tendsto_shareScaleReadOff_sizeBiasedShares`,
`PricedGrammars.Book.ChapterI.tendsto_nhdsGT_of_poleOrder_eq_zero`,
`PricedGrammars.Book.ChapterI.tendsto_sub_smul_discountedExpectedCharge`, `PricedGrammars.Book.ChapterI.leadingCoeff_pos_and_tendsto`,
`PricedGrammars.Book.ChapterI.tendsto_shareScaleReadOff_nhdsGT`,
`PricedGrammars.Book.ChapterI.exists_tendsto_shareScaleReadOff_of_realRadius_eq_zero`, and the witnesses
`PricedGrammars.Book.ChapterI.witness_branchOrHalt_critical_path`, `PricedGrammars.Book.ChapterI.witness_branchOrHalt_super_path`,
`PricedGrammars.Book.ChapterI.witness_irredPair_path`, `PricedGrammars.Book.ChapterI.witness_crossPair_lawFamily`,
`PricedGrammars.Book.ChapterI.witness_mirrorPair_secondEigenvalue_differs`. Public entry: `scfg.dial`.

Coverage: every battery shape, at four charge families through `charge.resolve` (the step charge, the unit charge, a
random fixed charge, the Diversity charge — a component family, read on the full grammar: I.43 and I.44 state no cut
arm), and at laws of every phase: safe (`ρ = 0.6`), critical (`ρ = 1`) and supercritical (`ρ = 1.3`), on every shape
whose components allow it (I.42(c): only a branching component reaches `ρ ≥ 1`). The caller's laws are built HERE as
test input (`law_at_radius`: random rows with the stays scaled and the scale bisected to the target radius); the
package only reads them.

Oracles (independent): `oracle.py`'s own mean matrix, spectral radius and harmonic fixed point at unnormalised shares;
the Neumann series summed term by term; a Richardson extrapolation of the read-off along the dial against the block
formulas of the near end; the chart's read-off of the thinned law on the thinned grammar (a reading; the thinned
law is never installed, I.D24) and my own solve of its expected charges, against the read-off; derivation heights by my own recursion.
NOT CHECKED: I.43(a) the uniqueness of the pair `(Q, y)` (one pair is constructed); I.43(b)'s "only if" at a critical law (the solve is singular there; it is checked at a supercritical one); I.44(e) real-analyticity (not a finite property: the Richardson extrapolation assumes it); I.44(c) the preconditioning of `G^thin` at another start.
"""

import functools
import zlib

import numpy as np
import oracle as O
import pytest

import scfg
from scfg import charge, chart, dial, graph
from scfg.families.diversity import DiversityCharge

PHASES = {"safe": 0.6, "critical": 1.0, "super": 1.3}
CHARGES = ("step", "unit", "fixed", "diversity")


def law_at_radius(g, target, seed=0, tries=40):
    """Test input: a strictly positive proper law with `ρ(M_Q) = target` (random rows, the stays scaled by `e^t`,
    `t` bisected; the rows redrawn until the scale brackets the target), or None when no draw reaches it."""
    rng = np.random.default_rng([seed, zlib.crc32(g.to_text().encode())])
    for _ in range(tries):
        w = np.exp(rng.normal(0.0, 1.5, len(g.productions)))

        def law(t, w=w):
            x = w * np.where(g.stays, np.exp(t), 1.0)
            return x / np.bincount(g.prod_rule, x)[g.prod_rule]

        def r(t, law=law):
            return O.rho(O.mean_matrix(g, law(t)))

        lo, hi = -40.0, 40.0
        if not (r(lo) < target < r(hi)):
            continue
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if r(mid) < target else (lo, mid)
        return law(hi)
    cyclic = [c for c in g.condensation if c.cyclic]
    assert (not cyclic) if target < 1 else not any(c.kind == "branching" for c in cyclic), "no law drawn on a shape that carries one (I.42(c))"
    return None


def charge_spec(g, kind, seed=0):
    rng = np.random.default_rng([seed, 7, zlib.crc32(g.to_text().encode())])
    return {"step": None, "unit": scfg.UnitCharge(), "fixed": O.random_charge(g, rng, 0.2, 5.0),
            "diversity": DiversityCharge()}[kind]


def gamma_of(g, spec):
    return np.asarray(charge.resolve(spec, g).values, dtype=float)


def law_or_skip(g, phase):
    Q = law_at_radius(g, PHASES[phase])
    if Q is None:
        pytest.skip(f"no strictly positive law of radius {PHASES[phase]} on this shape (I.42(c))")
    return Q


def per_node(g, Q, gamma):
    return np.bincount(g.prod_rule, Q * gamma, minlength=len(g.rules))


def neumann(M, d, s, terms=4000):
    """`Σ_k 𝔰^{−(k+1)} M^k d`, summed term by term (my own)."""
    total, term = np.zeros_like(d), d / s
    for _ in range(terms):
        total += term
        term = M @ term / s
        if np.max(np.abs(term)) < 1e-17 * np.max(total):
            break
    return total


def scales_above(rho):
    return (rho + 0.25, 1.0 + 1.5 * rho, 3.0 + rho)


# ------------------------------------------------------------------------------------------------ I.D22, I.44(b), (d)
@pytest.mark.parametrize("phase", PHASES)
@pytest.mark.parametrize("kind", CHARGES)
def test_discounted_expected_charge_is_the_neumann_series(grammar, kind, phase):
    """I.D22, I.44(b) first sentence: `Γ̄^{γ,𝔰}_Q = (𝔰I − M_Q)^{-1} d = Σ_k 𝔰^{−(k+1)} M^k d`, finite and positive for every
    `𝔰 > ρ`, and through a production `γ(p) + Σ_S c_p(S) Γ̄(S)`; refused at `𝔰 < ρ`."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_or_skip(g, phase)
    gamma, M = gamma_of(g, spec), O.mean_matrix(g, Q)
    rho = O.rho(M)
    for s in scales_above(rho):
        y = dial.discounted_expected_charge(g, Q, s, spec)
        assert np.all(y > 0)
        assert np.allclose(y, neumann(M, per_node(g, Q, gamma), s), rtol=1e-10)
        assert np.allclose(dial.discounted_expected_charge_through(g, Q, s, spec), gamma + g.C @ y, rtol=1e-12)
    if rho > 0.1:
        with pytest.raises(scfg.errors.Refused):
            dial.discounted_expected_charge(g, Q, 0.9 * rho, spec)


@pytest.mark.parametrize("phase", PHASES)
@pytest.mark.parametrize("kind", CHARGES)
def test_exact_gap_at_every_left_perron_vector(grammar, kind, phase):
    """I.44(d): for a left Perron vector `u` of `M_Q` (reducible included), `(𝔰 − ρ)⟨u, Γ̄^{γ,𝔰}⟩ = ⟨u, d⟩ > 0`; at a safe
    law and `𝔰 = 1`, `1 − ρ = ⟨u, d⟩/⟨u, Γ̄^γ_Q⟩` with `Γ̄^γ_Q` the chart's expected charge."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_or_skip(g, phase)
    gamma, M = gamma_of(g, spec), O.mean_matrix(g, Q)
    w, U = np.linalg.eig(M.T)
    k = int(np.argmax(w.real))
    rho, u = float(w[k].real), np.abs(U[:, k].real)
    assert np.allclose(u @ M, rho * u, atol=1e-10)
    d = per_node(g, Q, gamma)
    for s in scales_above(rho):
        lhs = (s - rho) * (u @ dial.discounted_expected_charge(g, Q, s, spec))
        assert lhs == pytest.approx(u @ d, rel=1e-9) and u @ d > 0
    if phase == "safe":
        expected = O.expected_charge_of_law(g, gamma, Q)
        assert 1 - rho == pytest.approx((u @ d) / (u @ expected), rel=1e-9)


# ----------------------------------------------------------------------------------------- I.D23, I.43(c)
@pytest.mark.parametrize("phase", PHASES)
@pytest.mark.parametrize("kind", CHARGES)
def test_chart_at_a_share_scale_is_a_bijection_inverted_by_its_read_off(grammar, kind, phase):
    """I.D23, I.43(c): at every `𝔰 > ρ` the read-off is a share vector, the chart at `𝔰` (the pricing output at `𝔰m′`, my
    own fixed point) gives `Q` back with fixed point `Γ̄_{γ,𝔰m′} = Γ̄^{γ,𝔰}_Q`, and its image has `ρ < 𝔰`; a random share
    vector goes there and back; `𝔰 = 1` at a safe law is `chart.read_off`; every law lies in the image at some `𝔰`."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_or_skip(g, phase)
    gamma = gamma_of(g, spec)
    rho = O.rho(O.mean_matrix(g, Q))
    rng = np.random.default_rng(3)
    for s in scales_above(rho):
        m = dial.read_off_at_scale(g, Q, s, spec)
        assert np.all(m > 0) and np.allclose(np.bincount(g.prod_rule, m), g.n, rtol=1e-12)
        x = O.solve_fixed_point(g, gamma, s * m)
        P, _ = O.output(g, gamma, s * m, x)
        assert np.allclose(P, Q, atol=1e-10)
        assert np.allclose(x, dial.discounted_expected_charge(g, Q, s, spec), rtol=1e-9)
        assert np.allclose(dial.chart_at_scale(g, m, s, spec), Q, atol=1e-10)
        m2 = O.random_shares(g, rng)
        Q2 = dial.chart_at_scale(g, m2, s, spec)
        assert O.rho(O.mean_matrix(g, Q2)) < s
        assert np.allclose(dial.read_off_at_scale(g, Q2, s, spec), m2, rtol=1e-8)
    if phase == "safe":
        assert np.allclose(dial.read_off_at_scale(g, Q, 1.0, spec), chart.read_off(g, Q, gamma), rtol=1e-10)


# ------------------------------------------------------------------------------------------- I.43(a), (b), (d), (e)
@pytest.mark.parametrize("phase", PHASES)
@pytest.mark.parametrize("kind", CHARGES)
def test_the_family_of_a_law_prices_it_and_reads_its_share_scale(grammar, kind, phase):
    """I.43(a): `m^y` prices `Q` with fixed point `y` (my own fixed point and output), and every unnormalised `m` is
    `m^y` at `(P_{γ,m}, Γ̄_{γ,m})`; (b): `ms(m^y) = (d + M_Q y)/y`, and `m^y` is a share vector exactly at `y = Γ̄^γ_Q`,
    which exists iff `ρ < 1` (at `ρ ≥ 1` the solve of `(I − M) y = d` has no positive solution)."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_or_skip(g, phase)
    gamma, M = gamma_of(g, spec), O.mean_matrix(g, Q)
    d = per_node(g, Q, gamma)
    rng = np.random.default_rng(5)
    for _ in range(3):
        y = np.exp(rng.normal(0, 1, len(g.rules)))
        m = dial.law_family_shares(g, Q, y, spec)
        x = O.solve_fixed_point(g, gamma, m)
        assert np.allclose(x, y, rtol=1e-9)
        assert np.allclose(O.output(g, gamma, m, x)[0], Q, atol=1e-10)
        assert np.allclose(dial.share_scale(g, m), (d + M @ y) / y, rtol=1e-12)
        mu = np.exp(rng.normal(0, 1, len(g.productions)))  # any unnormalised shares
        xu = O.solve_fixed_point(g, gamma, mu)
        assert np.allclose(dial.law_family_shares(g, O.output(g, gamma, mu, xu)[0], xu, spec), mu, rtol=1e-9)
    if phase == "safe":
        m = dial.law_family_shares(g, Q, O.expected_charge_of_law(g, gamma, Q), spec)
        assert np.allclose(dial.share_scale(g, m), 1.0, rtol=1e-10)
    elif phase == "super":
        assert np.any(np.linalg.solve(np.eye(len(g.rules)) - M, d) <= 0)


@pytest.mark.parametrize("phase", PHASES)
@pytest.mark.parametrize("kind", CHARGES)
def test_spectral_radius_is_the_least_share_scale_on_every_component(grammar, kind, phase):
    """I.43(d): at every `m` pricing `Q` (the family at random `y`), every component has a rule with `ms > ρ(M_Q|_C)`;
    along `y|_C = t·v_C` the largest `ms` on `C` falls to `ρ_C` at the rate `1/t` (finite form of the infimum, never
    attained); at a safe law some shares of scale at most one price `Q` (the read-off), at a law that is not safe all
    pricing shares carry `ms > 1` at a rule of a component of radius at least one."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_or_skip(g, phase)
    gamma, M = gamma_of(g, spec), O.mean_matrix(g, Q)
    rng = np.random.default_rng(9)
    comps = [np.array(c.rules) for c in g.condensation]
    radii = [O.rho(M[np.ix_(c, c)]) for c in comps]
    for _ in range(4):
        ms = dial.share_scale(g, dial.law_family_shares(g, Q, np.exp(rng.normal(0, 2, len(g.rules))), spec))
        for c, r in zip(comps, radii):
            assert ms[c].max() > r
        if phase != "safe":
            assert any(ms[c].max() > 1 and r >= 1 - 1e-9 for c, r in zip(comps, radii))
    for c, r in zip(comps, radii):
        if not g.condensation[g.component_of[c[0]]].cyclic:
            continue
        v = dial.perron_vectors(g, Q, int(c[0])).right[c]
        gaps = []
        for t in (1e2, 1e4):
            y = np.ones(len(g.rules))
            y[c] = t * v
            gaps.append(dial.share_scale(g, dial.law_family_shares(g, Q, y, spec))[c].max() - r)
        assert gaps[0] > gaps[1] > 0 and gaps[0] / gaps[1] == pytest.approx(100, rel=0.05)
    if phase == "safe":
        assert np.all(dial.share_scale(g, chart.read_off(g, Q, gamma)) <= 1 + 1e-12)


@pytest.mark.parametrize("kind", CHARGES)
def test_growth_rate_bounds_from_any_unnormalised_shares(grammar, kind):
    """I.43(e): at random unnormalised shares (share scales from below to well above one), `d + M_Q Γ̄ = ms ⊙ Γ̄` and
    `min_R(ms_R − d/Γ̄) ≤ ρ(M_Q) ≤ max_R(ms_R − d/Γ̄)`, `ρ` by my own eigenvalues."""
    g, spec = grammar, charge_spec(grammar, kind)
    gamma = gamma_of(g, spec)
    rng = np.random.default_rng(11)
    for spread in (0.3, 1.0, 2.0):
        m = np.exp(rng.normal(0, spread, len(g.productions)))
        b = dial.growth_rate_bounds(g, m, spec)
        M = O.mean_matrix(g, b.law)
        d = per_node(g, b.law, gamma)
        assert np.allclose(d + M @ b.fixed_point, b.scale * b.fixed_point, rtol=1e-9)
        assert b.lower - 1e-9 <= O.rho(M) <= b.upper + 1e-9


# --------------------------------------------------------------------------------------------- I.D24, I.44(c)
@pytest.mark.parametrize("phase", PHASES)
@pytest.mark.parametrize("kind", CHARGES)
def test_the_thinned_grammar_charts_the_read_off(grammar, kind, phase):
    """I.D24, I.44(c): for `𝔰 > max(1, ρ)` the thinned law is proper and strictly positive on `G^thin` (built through the
    gate: productive), `n^thin_R = Σ_p 2^{k_p}`, its mean matrix is `M_Q/𝔰` (my own), so it is safe; at the charge lifted through
    forgetting its expected charges (my own solve) are `𝔰Γ̄^{γ,𝔰}_Q`, and its shares summed over the kept sets
    give the read-off: `m′(𝔰)_p/n_R = Σ_A m^thin_{(p,A)}/n^thin_R`, `m^thin` the chart's read-off on `G^thin`
    (a reading: the thinned law is never installed, I.D24). At `𝔰 = 1` (safe) `m′(1) = χ_γ^{-1}(Q)`."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_or_skip(g, phase)
    gamma = gamma_of(g, spec)
    rho = O.rho(O.mean_matrix(g, Q))
    th = dial.thinned_skeleton(g)
    G = th.grammar
    assert set(G.rules) == set(g.rules)
    nthin = np.array([sum(2 ** int(g.C[p].sum()) for p in np.flatnonzero(g.prod_rule == R)) for R in range(len(g.rules))])
    order = [G.rule_index(name) for name in g.rules]
    assert np.array_equal(G.n[order], nthin)
    assert np.array_equal(np.bincount(th.origin, minlength=len(g.productions)), 2 ** np.asarray(g.C.sum(axis=1)).ravel())
    for s in (max(1.0, rho) + 0.3, 2 * max(1.0, rho) + 1):
        Qt = dial.thinned_law(th, Q, s)
        assert np.all(Qt > 0) and np.allclose(np.bincount(G.prod_rule, Qt), 1.0, atol=1e-12)
        Mt = O.mean_matrix(G, Qt)
        assert np.allclose(Mt[np.ix_(order, order)], O.mean_matrix(g, Q) / s, atol=1e-12)
        expected = O.expected_charge_of_law(G, th.lift(gamma), Qt)  # finite: the thinned law is safe (my own solve)
        assert expected is not None and O.rho(Mt) < 1
        y = dial.discounted_expected_charge(g, Q, s, spec)
        assert np.allclose(expected[order], s * y, rtol=1e-8)
        m = dial.read_off_at_scale(g, Q, s, spec)
        m_thin = chart.read_off(G, Qt, th.lift(gamma))  # I.21(a) on G^thin: a reading, nothing installed (I.D24)
        nthin_p = G.n[G.prod_rule][np.searchsorted(th.origin, np.arange(len(g.productions)))]
        assert np.allclose(th.forget(m_thin) / nthin_p, m / g.n[g.prod_rule], rtol=1e-8)
    if phase == "safe":
        assert np.allclose(dial.read_off_at_scale(g, Q, 1.0, spec), chart.read_off(g, Q, gamma), rtol=1e-10)


# --------------------------------------------------------------------------------------------- I.D25, I.44(a)
@pytest.mark.parametrize("phase", PHASES)
def test_size_biased_law_is_a_proper_exitless_row_on_every_cyclic_component(grammar, phase):
    """I.D25, I.44(a): at every cyclic component `C` the Perron vectors are strictly positive eigenvectors of `M_Q|_C` at
    `ρ_C` (my own matrix); `Q^sb_C` is a proper row at every `R ∈ C`, zero exactly at the exits; `m^sb_C` sums to `n_R`
    and its support is not productive (my own productivity pass on the support: no rule of `C` finishes)."""
    g = grammar
    Q = law_or_skip(g, phase)
    M = O.mean_matrix(g, Q)
    cyclic = [c for c in g.condensation if c.cyclic]
    if not cyclic:
        pytest.skip("no cyclic component")
    for c in cyclic:
        C = np.array(c.rules)
        pf = dial.perron_vectors(g, Q, int(C[0]))
        B = M[np.ix_(C, C)]
        assert pf.radius == pytest.approx(O.rho(B), rel=1e-10)
        assert np.all(pf.right[C] > 0) and np.all(pf.left[C] > 0)
        assert np.allclose(B @ pf.right[C], pf.radius * pf.right[C], atol=1e-12)
        assert np.allclose(pf.left[C] @ B, pf.radius * pf.left[C], atol=1e-12)
        sb = dial.size_biased_law(g, Q, int(C[0]))
        on = np.isin(g.prod_rule, C)
        assert np.all(np.isnan(sb[~on])) and np.all(sb[on] >= 0)
        assert np.allclose(np.bincount(g.prod_rule[on], sb[on], minlength=len(g.rules))[C], 1.0, atol=1e-12)
        exits = on & ~g.stays
        assert np.all(sb[exits] == 0) and np.all(sb[on & g.stays] > 0)
        msb = dial.size_biased_shares(g, Q, int(C[0]))
        keep = np.flatnonzero(~on | (np.nan_to_num(msb) > 0))
        depth, _ = graph.productivity(g.C_sparse[keep], g.prod_rule[keep], len(g.rules))
        assert np.all(depth[C] < 0)


# ------------------------------------------------------------------------------------------------- I.44(e)
@pytest.mark.parametrize("phase", PHASES)
@pytest.mark.parametrize("kind", CHARGES)
def test_far_end_of_the_dial(grammar, kind, phase):
    """I.44(e)(i): as `𝔰 → ∞`, `m′(𝔰)_p → n_R Q(p|R)γ(p)/d(R)`; finite form: the distance falls like `1/𝔰`."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_or_skip(g, phase)
    gamma = gamma_of(g, spec)
    far = dial.far_end_shares(g, Q, spec)
    r = g.prod_rule
    assert np.allclose(far, g.n[r] * Q * gamma / per_node(g, Q, gamma)[r])
    err = [np.max(np.abs(dial.read_off_at_scale(g, Q, s, spec) - far)) for s in (1e3, 1e5)]
    assert err[1] <= err[0] / 50 + 1e-12


def richardson(g, Q, spec, rho, h):
    """`3m′(ρ + h) − 3m′(ρ + 2h) + m′(ρ + 3h)`: the near-end limit to `O(h³)` along the read-off (analytic in `𝔰 − ρ`)."""
    m = [dial.read_off_at_scale(g, Q, rho + k * h, spec) for k in (1, 2, 3)]
    return 3 * m[0] - 3 * m[1] + m[2]


@pytest.mark.parametrize("phase", PHASES)
@pytest.mark.parametrize("kind", CHARGES)
def test_near_end_of_the_dial_converges_at_every_rule(grammar, kind, phase):
    """I.44(e)(ii), `ρ > 0`: the near-end limit (block formulas: `pole_order`, `leading_coefficient`) is the limit of the
    read-off (against a Richardson extrapolation of `m′` at `ρ + h`, `ρ + 2h`, `ρ + 3h`); `(𝔰 − ρ)^{ord(R)} Γ̄^{γ,𝔰}(R) → lc(R) > 0`
    (relative distance falling like `𝔰 − ρ`); at a rule of a component of radius `ρ` the limit is `m^sb_C(Q)`; at a rule
    with `ord(R) = 0` it is the read-off at share scale `ρ` on the sub-skeleton reachable from `R`; at an irreducible
    `M_Q`, `(𝔰 − ρ)Γ̄ → v⟨u, d⟩/⟨u, v⟩`."""
    g, spec = grammar, charge_spec(grammar, kind)
    Q = law_or_skip(g, phase)
    gamma = gamma_of(g, spec)
    rho = dial.radius(g, Q)
    if not rho > 0:
        pytest.skip("ρ = 0: the near end is I.44(e)(iii)")
    near = dial.near_end_shares(g, Q, spec)
    assert np.allclose(np.bincount(g.prod_rule, near), g.n, rtol=1e-9) and np.all(near >= -1e-12)
    assert np.allclose(near, richardson(g, Q, spec, rho, 1e-5 * rho), atol=1e-6)
    order, lc = dial.pole_order(g, Q), dial.leading_coefficient(g, Q, spec)
    assert np.all(lc > 0)
    rel = [np.max(np.abs(h ** order * dial.discounted_expected_charge(g, Q, rho + h, spec) / lc - 1))
           for h in (1e-3 * rho, 1e-5 * rho)]
    assert rel[1] < rel[0] / 20 + 1e-7
    M = O.mean_matrix(g, Q)
    for c in g.condensation:
        C = np.array(c.rules)
        on = np.isin(g.prod_rule, C)
        if c.cyclic and O.rho(M[np.ix_(C, C)]) > rho * (1 - 1e-9):
            assert np.allclose(near[on], dial.size_biased_shares(g, Q, int(C[0]))[on], atol=1e-9)
    for R in np.flatnonzero(order == 0):
        sub = scfg.Grammar({name: [(p.body, {"cost": p.cost}) for p in g.rule(name)] for name in g.rules},
                           start=g.rules[R])
        keep = np.array([g.production_positions[p.key] for p in sub.productions])
        here = np.flatnonzero(g.prod_rule == R)
        sub_here = np.flatnonzero(sub.prod_rule == sub.rule_index(g.rules[R]))
        at_rho = dial.read_off_at_scale(sub, Q[keep], rho, gamma[keep])
        assert np.allclose(near[here], at_rho[sub_here], rtol=1e-9)
    if len(g.condensation) == 1 and g.condensation[0].cyclic:  # irreducible
        pf = dial.perron_vectors(g, Q, 0)
        d = per_node(g, Q, gamma)
        h = 1e-6 * rho
        limit = pf.right * (pf.left @ d) / (pf.left @ pf.right)
        assert np.allclose(h * dial.discounted_expected_charge(g, Q, rho + h, spec), limit, rtol=1e-4)


def heights(g):
    """The greatest height from each rule of an acyclic grammar, and per production `1 + max` over its references."""
    @functools.cache
    def h_rule(name):
        return max(h_prod(p) for p in g.rule(name))

    def h_prod(p):
        return 1 + max((h_rule(r) for r in p.refs), default=0)

    return {name: h_rule(name) for name in g.rules}, np.array([h_prod(p) for p in g.productions])


@pytest.mark.parametrize("kind", CHARGES)
def test_near_end_at_radius_zero_is_the_tallest_derivation(kind):
    """I.44(e)(iii), `ρ = 0` (no cyclic component): as `𝔰 ↓ 0` the read-off converges (distance falling like `𝔰`) to a
    closed share vector whose support is exactly the productions beginning a derivation of greatest height from their
    rule (heights by my own recursion). On the battery's acyclic shape and on a deeper acyclic grammar."""
    from grammars import acyclic

    deeper = scfg.Grammar.from_text('S -> A B | "c" | B\nA -> "a" | B B\nB -> "b1" | D | "b3"\nD -> "x" | "y"')
    for g in (acyclic(), deeper):
        spec = charge_spec(g, kind)
        Q = O.normalise_shares(g, np.exp(np.random.default_rng(1).normal(0, 1, len(g.productions)))) / g.n[g.prod_rule]
        near = dial.near_end_shares(g, Q, spec)
        assert np.allclose(np.bincount(g.prod_rule, near), g.n) and np.all(near >= 0)
        hr, hp = heights(g)
        tallest = hp == np.array([hr[g.productions[k].rule] for k in range(len(g.productions))])
        assert np.array_equal(near > 0, tallest)
        err = [np.max(np.abs(dial.read_off_at_scale(g, Q, s, spec) - near)) for s in (1e-3, 1e-5)]
        assert err[1] < err[0] / 50 + 1e-12


# ------------------------------------------------------------------------------------------- I.43(f), I.44(f)
def test_witnesses_of_the_family_and_the_path():
    """I.43(f)(i): on `S → ⟨S⟩⟨S⟩ | ε` at `(1/2, 1/2)` `m^y = ((1 + 2y)/y, 1/y)`, scale `1 + 1/y`; at `(0.6, 0.4)` scale
    `1.7` gives `y = 2`, `m = (3, 2/5)`, and (e) reads `ρ = 1.2`; I.12(c)'s `(4, 1)` is `y = (√17 − 1)/4` of the law of stay
    `(9 − √17)/8`, at scale `5/2`. I.43(f)(ii): `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` at stays `1/√2` is critical, scale one at `B`
    and `1 + (1 + √2)/y(A)` at `A` along `y(B) = 1 + y(A)/√2`. I.44(f)(i): `Γ̄ = 1/(𝔰 − 1)`, `𝔰m′ = (𝔰 + 1, 𝔰 − 1)`,
    `(2.25, 0.25)` at `1.25`, ends `(2, 0)` and `(1, 1)`; at `(0.6, 0.4)`: `𝔰m′ = (1.2𝔰 + 0.96, 0.8𝔰 − 0.96)`, `(3, 2/5)` at
    `1.7`, ends `(2.4, 0) = ρ·m^sb` and `(1.2, 0.8)`."""
    unit = scfg.UnitCharge()
    g = scfg.Grammar.from_text("S -> S S | ε")
    crit, sup = np.array([0.5, 0.5]), np.array([0.6, 0.4])
    for y in (0.5, 2.0, 7.0):
        assert np.allclose(dial.law_family_shares(g, crit, [y], unit), [(1 + 2 * y) / y, 1 / y])
        assert dial.share_scale(g, dial.law_family_shares(g, crit, [y], unit))[0] == pytest.approx(1 + 1 / y)
        assert dial.share_scale(g, dial.law_family_shares(g, sup, [y], unit))[0] == pytest.approx(1.2 + 1 / y)
    m = dial.law_family_shares(g, sup, [2.0], unit)
    assert np.allclose(m, [3, 0.4])
    b = dial.growth_rate_bounds(g, m, unit)
    assert np.allclose(b.fixed_point, 2.0) and b.lower == pytest.approx(1.2) and b.upper == pytest.approx(1.2)
    stay = (9 - np.sqrt(17)) / 8
    assert np.allclose(dial.law_family_shares(g, [stay, 1 - stay], [(np.sqrt(17) - 1) / 4], unit), [4, 1])
    assert dial.share_scale(g, [4, 1])[0] == 2.5
    g2 = scfg.Grammar.from_text('A -> B B | "a"\nB -> A | "b"')
    Q2 = np.array([1 / np.sqrt(2), 1 - 1 / np.sqrt(2)] * 2)
    assert dial.radius(g2, Q2) == pytest.approx(1.0)
    for yA in (0.3, 1.0, 4.0):
        ms = dial.share_scale(g2, dial.law_family_shares(g2, Q2, [yA, 1 + yA / np.sqrt(2)], unit))
        assert ms == pytest.approx([1 + (1 + np.sqrt(2)) / yA, 1.0])
    for s in (1.25, 1.7, 3.0):
        assert dial.discounted_expected_charge(g, crit, s, unit)[0] == pytest.approx(1 / (s - 1))
        assert np.allclose(s * dial.read_off_at_scale(g, crit, s, unit), [s + 1, s - 1])
        assert np.allclose(s * dial.read_off_at_scale(g, sup, s, unit), [1.2 * s + 0.96, 0.8 * s - 0.96])
    assert np.allclose(1.25 * dial.read_off_at_scale(g, crit, 1.25, unit), [2.25, 0.25])
    assert np.allclose(1.7 * dial.read_off_at_scale(g, sup, 1.7, unit), [3, 0.4])
    assert np.allclose(dial.near_end_shares(g, crit, unit), [2, 0]) and np.allclose(dial.far_end_shares(g, crit, unit), 1)
    assert np.allclose(1.2 * dial.near_end_shares(g, sup, unit), [2.4, 0])
    assert np.allclose(dial.size_biased_shares(g, sup, 0), [2, 0])
    assert np.allclose(dial.far_end_shares(g, sup, unit), [1.2, 0.8])


def test_witness_critical_irreducible_pair():
    """I.44(f)(ii): `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a` at `(0.4, 0.3, 0.3)`, `B → ⟨A⟩ | b` at `(6/7, 1/7)`: `M_Q = ((0.4, 0.7), (6/7, 0))`,
    critical, `v ∝ (1, 6/7)`, `m^sb = A (78/35, 27/35, 0)`, `B (2, 0)`; at `𝔰 = 1.001` the unnormalised shares are
    `A (2.229802, 0.772351, 0.000847)`, `B (2.001686, 0.000314)` (within `1/20000`, as the Lean statement bounds them)."""
    g = scfg.Grammar.from_text('A -> A B | B | "a"\nB -> A | "b"')
    Q = np.array([0.4, 0.3, 0.3, 6 / 7, 1 / 7])
    unit = scfg.UnitCharge()
    assert np.allclose(O.mean_matrix(g, Q), [[0.4, 0.7], [6 / 7, 0]])
    assert dial.radius(g, Q) == pytest.approx(1.0, abs=1e-12)
    pf = dial.perron_vectors(g, Q, "A")
    assert np.allclose(pf.right / pf.right[0], [1, 6 / 7])
    msb = [78 / 35, 27 / 35, 0, 2, 0]
    assert np.allclose(dial.size_biased_shares(g, Q, "B"), msb)
    assert np.allclose(dial.near_end_shares(g, Q, unit), msb)
    got = 1.001 * dial.read_off_at_scale(g, Q, 1.001, unit)
    assert np.all(np.abs(got - [2.229802, 0.772351, 0.000847, 2.001686, 0.000314]) <= 1 / 20000)


def test_witness_what_the_discounted_expected_charges_do_not_fix():
    """I.44(f)(iii): `A → ⟨A⟩⟨A⟩ | ⟨B⟩⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | ⟨A⟩⟨A⟩ | b`, rows `(α, 3/4 − α, 1/4)` at `α = 5/8, 7/10`:
    `ρ = 3/2`, `𝟙` a right and left Perron vector, `Γ̄^{γ,𝔰} = g/(𝔰 − 3/2)` at a constant charge `g`; the second eigenvalue
    is `1` and `13/10`; the read-offs at `A` at the unit charge differ at every `𝔰 > 3/2` (sampled)."""
    g = scfg.Grammar.from_text('A -> A A | B B | "a"\nB -> B B | A A | "b"')
    laws = {a: np.array([a, 0.75 - a, 0.25] * 2) for a in (5 / 8, 7 / 10)}
    for a, Q in laws.items():
        M = O.mean_matrix(g, Q)
        assert dial.radius(g, Q) == pytest.approx(1.5)
        assert np.allclose(M @ np.ones(2), 1.5) and np.allclose(np.ones(2) @ M, 1.5)
        assert np.allclose(M @ [1, -1], (1.0 if a == 5 / 8 else 1.3) * np.array([1, -1]))
        for gc in (1.0, 2.5):
            for s in (1.6, 2.0, 5.0):
                assert np.allclose(dial.discounted_expected_charge(g, Q, s, np.full(6, gc)), gc / (s - 1.5))
    for s in (1.5 + 1e-3, 1.6, 2.0, 5.0, 50.0):
        m1, m2 = (dial.read_off_at_scale(g, laws[a], s, scfg.UnitCharge())[:3] for a in laws)
        assert np.max(np.abs(m1 - m2)) > 1e-6


def test_pole_order_two_on_a_chain_of_equal_radii():
    """I.44(e)(ii) at a reducible `M_Q` (W-I.54's law): `A → ⟨A⟩ | ⟨B⟩ | a` at `(1/2, 1/4, 1/4)`, `B → ⟨B⟩ | b` at
    `(β, 1 − β)`. At `β = 1/2` both components have radius `ρ = 1/2`: `ord(A) = 2`, `ord(B) = 1`, and
    `(𝔰 − ρ)^2 Γ̄^{γ,𝔰}(A) → lc(A)` (exactly `1/4` at the unit charge: `Γ̄(A) = (1 + Γ̄(B)/4)/(𝔰 − 1/2)`,
    `Γ̄(B) = 1/(𝔰 − 1/2)`); at `β = 1/4`, `ord(A) = 1`, `ord(B) = 0`."""
    g = scfg.Grammar.from_text('A -> A | B | "a"\nB -> B | "b"')
    unit = scfg.UnitCharge()
    Q = np.array([0.5, 0.25, 0.25, 0.5, 0.5])
    order = dict(zip(g.rules, dial.pole_order(g, Q)))
    assert order == {"A": 2, "B": 1}
    lc = dict(zip(g.rules, dial.leading_coefficient(g, Q, unit)))
    assert lc["A"] == pytest.approx(1 / 4) and lc["B"] == pytest.approx(1.0)
    for h in (1e-4, 1e-6):
        y = dict(zip(g.rules, dial.discounted_expected_charge(g, Q, 0.5 + h, unit)))
        assert h**2 * y["A"] == pytest.approx(1 / 4, rel=10 * h)
    assert np.allclose(dial.near_end_shares(g, Q, unit), richardson(g, Q, unit, 0.5, 1e-5), atol=1e-6)
    near = np.array([0.5, 0.25, 0.25, 0.5 - 1e-6, 0.5 + 1e-6])  # a radius a millionth below is another radius
    assert dict(zip(g.rules, dial.pole_order(g, near))) == {"A": 1, "B": 0}
    Q4 = np.array([0.5, 0.25, 0.25, 0.25, 0.75])
    assert dict(zip(g.rules, dial.pole_order(g, Q4))) == {"A": 1, "B": 0}
    assert np.allclose(dial.near_end_shares(g, Q4, unit), richardson(g, Q4, unit, 0.5, 1e-5), atol=1e-6)
