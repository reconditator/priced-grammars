"""G44 - share mixing and per-rule share assembly stay subcritical along the whole segment.

Guarantee G44 (quoted):

    "Share mixing and per-rule share assembly stay subcritical along the whole segment; the same moves on
    probabilities can go supercritical (witnesses of spectral radius 1.1 and 1.8)."

(VI.15.)

Checked, on every shape of the battery at random charges (1e-3..1e3 ratio) and random shares (log-normal spread up to
3, i.e. near the faces), with my own solver as the judge of safety (the library's `spectral_radius` is not trusted):
  * `mix(p, q, t)` has shares exactly t m_p + (1-t) m_q for 21 values of t in [0, 1] (the ends return p and q); its
    re-solved pricing is proper and has spectral radius < 1 along the whole segment; same for a three-way
    `coefficients=` mixture;
  * `assemble` takes each named rule's share row from its source and every other row from the base, and is safe at
    every one of up to 16 random assignments of rules to sources;
  * joint mixing of (charge, shares) in (charge cone x simplex) is safe (priced at the mixed charge and shares; charges
    1e-2..1e2 and spread 2 here, because my own solver's Picard-Newton iteration does not converge within its budget at
    ratios of 1e6 with shares near the faces: a limit of the oracle, not a finding);
  * the apportionment m_p / n_R = P(p|R) Γ̄(p) / Γ̄(R) of the mixture is the convex combination of the two
    apportionments: shares mix the apportionments, never the output rows (VI.15(b));
  * WITNESSES (VI.15(c)) on R1 -> (R2 R2) | () , R2 -> (R1 R1) | () at the unit charge, shares
    m = (1.98, 0.02; 1.68, 0.32) and its mirror (outputs (0.9, 0.1; 0.2, 0.8) and (0.2, 0.8; 0.9, 0.1)): each has radius
    sqrt(0.72); the midpoint of the two OUTPUT laws has radius 1.1 (supercritical), the output assembled from one row
    of each has radius 1.8; along the share segment the radius never exceeds (15 - sqrt(42))/10, with equality at the
    midpoint; the library's `mix` of the two pricings is the share mixture, with these radii.
The mixture of closed share vectors (plug-in fits with zeros) is priced by its mask; the cut arm (VI.15 (C)) is
tested at three component-supplied families.
"""

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg

TS = np.linspace(0.0, 1.0, 21)


def _two(g, seed, spread):
    rng = np.random.default_rng([seed, 4])
    gamma = O.random_charge(g, rng, 1e-3, 1e3)
    return gamma, O.random_shares(g, rng, spread), O.random_shares(g, rng, spread), O.random_shares(g, rng, spread)


@pytest.mark.parametrize("spread", [1.0, 3.0])
@pytest.mark.parametrize("seed", range(3))
def test_share_mixture_is_exact_and_safe_along_the_segment(grammar, seed, spread):
    g = grammar
    gamma, m1, m2, m3 = _two(g, seed, spread)
    p, q = g.price(charge=gamma, shares=m1), g.price(charge=gamma, shares=m2)
    for t in TS:
        mx = scfg.mix(p, q, float(t))
        assert np.allclose(mx.shares.array, t * m1 + (1 - t) * m2, rtol=1e-12, atol=1e-14)
        assert np.allclose(mx.charge.array, gamma)
        rho, P = L.own_rho_of_priced(mx)
        assert rho < 1.0
    r3 = g.price(charge=gamma, shares=m3)
    for coef in ([0.2, 0.3, 0.5], [1 / 3, 1 / 3, 1 / 3], [0.0, 0.5, 0.5]):
        mx = scfg.mix(p, q, r3, coefficients=coef)
        want = coef[0] * m1 + coef[1] * m2 + coef[2] * m3
        assert np.allclose(mx.shares.array, want, rtol=1e-12, atol=1e-14)
        assert L.own_rho_of_priced(mx)[0] < 1.0


@pytest.mark.parametrize("seed", range(3))
def test_mixture_mixes_apportionments_not_output_rows(grammar, seed):
    g = grammar
    gamma, m1, m2, _ = _two(g, seed + 10, 1.0)
    gbar1, P1, gbar_prod1, *_ = L.own(g, gamma, m1)
    gbar2, P2, gbar_prod2, *_ = L.own(g, gamma, m2)
    t = 0.37
    mx = scfg.mix(g.price(charge=gamma, shares=m1), g.price(charge=gamma, shares=m2), t)
    gr = mx.grammar
    Wm = O.solve_fixed_point(gr, gamma, mx.shares.array)
    Pm, wm = O.output(gr, gamma, mx.shares.array, Wm)
    def app(P, gbar_prod, gbar):
        return P * gbar_prod / gbar[g.prod_rule]
    a1, a2, am = app(P1, gbar_prod1, gbar1), app(P2, gbar_prod2, gbar2), app(Pm, wm, Wm)
    assert np.allclose(am, t * a1 + (1 - t) * a2, atol=1e-10)  # the fraction of the solved charge carried by p
    assert np.allclose(am * g.n[g.prod_rule], mx.shares.array, atol=1e-10)
    # and the output rows are NOT the mixture of the output rows (unless the two coincide)
    if np.max(np.abs(P1 - P2)) > 1e-3:
        assert np.max(np.abs(Pm - (t * P1 + (1 - t) * P2))) > 1e-8


@pytest.mark.parametrize("seed", range(3))
def test_assembly_takes_rows_from_the_named_sources_and_is_safe(grammar, seed):
    g = grammar
    gamma, m1, m2, m3 = _two(g, seed + 20, 3.0)
    ps = [g.price(charge=gamma, shares=m) for m in (m1, m2, m3)]
    ms = [m1, m2, m3]
    rng = np.random.default_rng(seed)
    rows = L.rows_of(g)
    for _ in range(16):
        pick = rng.integers(-1, 3, len(g.rules))  # -1: leave the base's row
        sources = {g.rules[r]: ps[k] for r, k in enumerate(pick) if k >= 0}
        out = scfg.moves.assemble(sources, base=ps[0])
        want = m1.copy()
        for r, k in enumerate(pick):
            if k >= 0:
                want[rows[r]] = ms[k][rows[r]]
        assert np.allclose(out.shares.array, want, rtol=1e-12, atol=1e-14)
        assert L.own_rho_of_priced(out)[0] < 1.0


@pytest.mark.parametrize("seed", range(3))
def test_joint_mixing_of_charge_and_shares_is_safe(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 9])
    g1, g2 = O.random_charge(g, rng, 1e-2, 1e2), O.random_charge(g, rng, 1e-2, 1e2)
    m1, m2 = O.random_shares(g, rng, 2.0), O.random_shares(g, rng, 2.0)
    for t in TS:
        pr = g.price(charge=(1 - t) * g1 + t * g2, shares=(1 - t) * m1 + t * m2)
        assert L.own_rho_of_priced(pr)[0] < 1.0


# ---------------------------------------------------------------------------------------- the witnesses
WIT = 'R1 -> R2 R2 | ε\nR2 -> R1 R1 | ε'


def _wit():
    g = scfg.Grammar.from_text(WIT)
    m = np.array([1.98, 0.02, 1.68, 0.32])
    mirror = np.array([1.68, 0.32, 1.98, 0.02])
    return g, m, mirror, np.ones(4)


def test_probability_moves_are_unsafe_witness():
    g, m, mirror, gam = _wit()
    gbar1, P1, _, _, r1 = L.own(g, gam, m)
    gbar2, P2, _, _, r2 = L.own(g, gam, mirror)
    assert pytest.approx([0.9, 0.1, 0.2, 0.8], abs=1e-12) == P1
    assert r1 == pytest.approx(np.sqrt(0.72), abs=1e-9) and r2 == pytest.approx(np.sqrt(0.72), abs=1e-9)
    mid = (P1 + P2) / 2  # mixing probabilities
    assert O.rho(O.mean_matrix(g, mid)) == pytest.approx(1.1, abs=1e-9)
    asm = np.array([P1[0], P1[1], P2[2], P2[3]])  # assembling rows: R1 from the first law, R2 from the second
    assert O.rho(O.mean_matrix(g, asm)) == pytest.approx(1.8, abs=1e-9)
    # neither is a pricing at any charge: the chart reads off nothing (no subcritical law to read)
    assert O.read_off(g, gam, mid) is None and O.read_off(g, gam, asm) is None


def test_the_same_moves_on_shares_are_safe_witness():
    g, m, mirror, gam = _wit()
    p, q = g.price(shares=m), g.price(shares=mirror)
    bound = (15 - np.sqrt(42)) / 10
    radii = []
    for t in np.linspace(0, 1, 101):
        mx = scfg.mix(p, q, float(t))
        rho, _ = L.own_rho_of_priced(mx)
        radii.append(rho)
        assert rho <= bound + 1e-9
    radii = np.array(radii)
    assert radii[50] == pytest.approx(bound, abs=1e-9)  # equality at the midpoint
    assert np.argmax(radii) == 50
    assert radii[0] == pytest.approx(np.sqrt(0.72), abs=1e-9)
    # share assembly: one row of each, the share vector (1.98, 0.02; 1.98, 0.02), is safe
    a = scfg.moves.assemble({"R2": q}, base=p)
    assert a.shares.array == pytest.approx([1.98, 0.02, 1.98, 0.02])
    assert L.own_rho_of_priced(a)[0] < 1.0
    a2 = scfg.moves.assemble({"R1": q}, base=p)
    assert L.own_rho_of_priced(a2)[0] < 1.0


@pytest.mark.parametrize("seed", range(3))
def test_mixture_of_closed_share_vectors_priced_by_mask(grammar, seed):
    """VI.15(a): a mixture of closed share vectors (zeros: masks, here the plug-in fits of small corpora) whose union
    support is productive is the convex combination of the share vectors, with zeros kept, priced by its mask: the
    masked set is the intersection of the two masks, the surviving shares are positive, and the pricing is safe."""
    g = grammar
    keys = [(x.rule, x.index) for x in g.productions]
    inst = L.thin(g, seed=seed + 1)
    trees, _, _ = L.draw_corpus(g, inst.P, 12, seed + 3, inst.gamma)
    a = scfg.estimate(g, trees[:3], charge=inst.gamma)
    b = scfg.estimate(g, trees[2:7], charge=inst.gamma)
    ma = np.array([a.shares[k] for k in keys], float)
    mb = np.array([b.shares[k] for k in keys], float)
    for t in (0.0, 0.25, 0.5, 1.0):
        mx = scfg.mix(a, b, t)
        want = t * ma + (1 - t) * mb
        got = np.array([mx.shares[k] for k in keys], float)
        assert np.allclose(got, want, rtol=1e-12, atol=1e-14)
        zeros = {k for k, v in zip(keys, want) if v == 0}
        assert set(mx.masked) == zeros
        assert np.all(mx.priced.shares.array > 0)
        assert L.own_rho_of_priced(mx.priced)[0] < 1.0
        # the surviving rows keep their production counts: shares sum to n_R on every surviving rule
        tot = {}
        for k, v in zip(keys, want):
            tot[k[0]] = tot.get(k[0], 0.0) + v
        for r, name in enumerate(g.rules):
            assert tot[name] == pytest.approx(g.n[r], rel=1e-9)


# ------------------------------------------------------------------------------------------------- the cut arm (VI.15 (C))
import l4families as F  # noqa: E402
import l4oracle as L4  # noqa: E402

CUT_FAMS = {"below": F.BelowCharge, "diversity": scfg.DiversityCharge, "kcomp": F.KComp}


def _cut_safe(p):
    """My own judge at a cut pricing: the cut skeleton's fixed point and output, the cut law proper, positive and
    subcritical on the FULL grammar."""
    L4.check_pricing(p)
    g = p.grammar
    return O.rho(O.mean_matrix(g, p.probabilities.array))


@pytest.mark.parametrize("fam", sorted(CUT_FAMS))
@pytest.mark.parametrize("seed", range(2))
def test_cut_arm_mixture_is_exact_and_safe_along_the_segment(grammar, fam, seed):
    """Every convex combination of share vectors at a frozen component-supplied charge is the share mixture, and the
    pricing on the cut skeleton is safe (its cut law subcritical on G) along the whole segment."""
    g = grammar
    rng = np.random.default_rng([seed, 44])
    m1, m2, m3 = (O.random_shares(g, rng, 2.0) for _ in range(3))
    fam_ = CUT_FAMS[fam]()
    p, q, r = (g.price(charge=fam_, shares=m) for m in (m1, m2, m3))
    assert p.cut and np.allclose(p.charge.array, q.charge.array)
    for t in np.linspace(0.0, 1.0, 11):
        mx = scfg.mix(p, q, float(t))
        assert mx.cut
        assert np.allclose(mx.shares.array, t * m1 + (1 - t) * m2, rtol=1e-12, atol=1e-14)
        assert np.allclose(mx.charge.array, p.charge.array, rtol=1e-12)          # the frozen charge is not re-read
        assert _cut_safe(mx) < 1.0
    mx = scfg.mix(p, q, r, coefficients=[0.2, 0.3, 0.5])
    assert np.allclose(mx.shares.array, 0.2 * m1 + 0.3 * m2 + 0.5 * m3, rtol=1e-12)
    assert _cut_safe(mx) < 1.0


@pytest.mark.parametrize("fam", sorted(CUT_FAMS))
def test_cut_arm_mixture_mixes_apportionments_and_assembly_is_safe(grammar, fam):
    """VI.15(b) at the cut triple: m_p/n_R = P(p|R) Γ̄^cut(p)/Γ̄^cut(R) of the mixture is the convex combination of the two
    apportionments (my own cut solver); and a per-rule assembly of rows from three sources is safe."""
    g = grammar
    rng = np.random.default_rng(17)
    ms = [O.random_shares(g, rng, 1.5) for _ in range(3)]
    fam_ = CUT_FAMS[fam]()
    ps = [g.price(charge=fam_, shares=m) for m in ms]
    gam = ps[0].charge.array
    gc = L4.cut_grammar(g)
    t = 0.37
    mx = scfg.mix(ps[0], ps[1], t)
    Wm = O.solve_fixed_point(gc, gam, mx.shares.array)
    Pm, wm = O.output(gc, gam, mx.shares.array, Wm)
    def appor(m, gbar, P, gbar_prod):
        return P * gbar_prod / gbar[g.prod_rule]
    got = appor(mx.shares.array, Wm, Pm, wm)
    want = []
    for m in ms[:2]:
        gbar = O.solve_fixed_point(gc, gam, m)
        P, gbar_prod = O.output(gc, gam, m, gbar)
        want.append(appor(m, gbar, P, gbar_prod))
    # m_p / n_R = P Γ̄(·) / Γ̄ at the cut triple of each pricing; the mixture's shares mix them exactly
    assert np.allclose(got * g.n[g.prod_rule], mx.shares.array, rtol=1e-9)
    assert np.allclose(mx.shares.array, t * ms[0] + (1 - t) * ms[1], rtol=1e-12)
    for k in (0, 1):
        assert np.allclose(want[k] * g.n[g.prod_rule], ms[k], rtol=1e-9)
    rows = L.rows_of(g)
    for _ in range(6):
        pick = rng.integers(-1, 3, len(g.rules))
        sources = {g.rules[r]: ps[k] for r, k in enumerate(pick) if k >= 0}
        out = scfg.moves.assemble(sources, base=ps[0])
        exp = ms[0].copy()
        for r, k in enumerate(pick):
            if k >= 0:
                exp[rows[r]] = ms[k][rows[r]]
        assert np.allclose(out.shares.array, exp, rtol=1e-12)
        assert _cut_safe(out) < 1.0


# ------------------------------------------------------------------------------- joint mixing as a call (VI.15(a))
@pytest.mark.parametrize("seed", range(2))
def test_joint_mixing_as_an_operation_is_exact_and_safe(grammar, seed):
    """`mix(p, q, t, charges=True)` is the pricing at `(tγ + (1 - t)γ', tm + (1 - t)m')`: my own solver at those
    coordinates gives its solved charges, and its radius is below one along the whole segment."""
    g = grammar
    rng = np.random.default_rng([seed, 15])
    g1, g2 = O.random_charge(g, rng, 1e-2, 1e2), O.random_charge(g, rng, 1e-2, 1e2)
    m1, m2 = O.random_shares(g, rng, 2.0), O.random_shares(g, rng, 2.0)
    p, q = g.price(charge=g1, shares=m1), g.price(charge=g2, shares=m2)
    for t in TS:
        out = scfg.mix(p, q, t, charges=True)
        gamma, m = t * g1 + (1 - t) * g2, t * m1 + (1 - t) * m2
        assert np.allclose(out.charge.array, gamma, rtol=1e-13) and np.allclose(out.shares.array, m, rtol=1e-12)
        gbar = O.solve_fixed_point(g, gamma, m)
        assert np.allclose(out.solved_charge.array, gbar, rtol=1e-8)
        assert L.own_rho_of_priced(out)[0] < 1.0
