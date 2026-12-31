"""G62 -- one law priced in a second accounting: the cross-reading and its agreement criterion.

Guarantee G62 (quoted):

    "One law priced in a second accounting: the cross expected charges are one linear solve and the cross shares are
    the law's unique share vector at the second charge; the cross shares are all equal exactly when the law is the
    equal-share pricing at the second charge — so for the equal-share pricing at the first charge, exactly when the
    two accountings' equal-share pricings coincide, and then symmetrically; the cross shares and the residuals depend
    only on the directions of the two charges; the agreement residual is the visit-weighted divergence of the work
    distribution from the uniform row."

Chapters 4 and 9: II.D15 (Γ̄_{γ→γ′} = Γ̄^{γ′}_Q, Γ̄_{γ→γ′}(p) = γ′(p) + sum_S c_p(S) Γ̄_{γ→γ′}(S), m_{γ→γ′} = chart^{-1}_γ′(Q), work
distribution theta_R = m_{γ→γ′}/n_R, res_R = ln n_R - H(theta_R), res_s = sum_R v^Q_s(R) res_R), II.30 (a)-(e).

Oracles (independent): `oracle.py`'s own fixed point, pricing output and chart read-off: Γ̄_{γ→γ′} =
(I - M_Q)^{-1} d^{γ′} solved by me; m_{γ→γ′} = n_R Q Γ̄(·)/Γ̄ by my formula; "the law is the equal-share pricing at B" decided
by solving my own equal-share fixed point at B and comparing the output with Q. Exact constructions for the "iff":
two charges that are NOT proportional but price the same law (two members of the inference cone, written from the
candidate-charge formula γ^cand_{Γ̄} = Γ̄/(n Q) - sum c Γ̄), and a re-charge of a one-production rule (law unchanged).

Checked on every battery shape for 3 seeded (A, B) pairs of random positive charges (ratio 25) and share vectors.
The cut-pricing arm (II.27(b): a cut pricing is read through its cut law) is checked on every
battery shape at the below-reading charge (`test_cross_reading_of_a_cut_pricing_reads_its_drawn_law`).
"""

import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import measure

SEEDS = range(3)


def equal_share_law(g, B):
    gbar = O.solve_fixed_point(g, B, np.ones(len(B)))
    return O.output(g, B, np.ones(len(B)), gbar)[0]


@pytest.mark.parametrize("seed", SEEDS)
def test_cross_expected_charges_are_one_linear_solve_and_cross_shares_the_chart_read_off(grammar, seed):
    """II.30(a): Γ̄_{γ→γ′} = (I - M_Q)^{-1} d^{γ′}; Γ̄_{γ→γ′}; m_{γ→γ′} = n_R Q Γ̄(·)/Γ̄ (unique); pricing at B with these
    shares reproduces Q, Γ̄_{γ→γ′} and Γ̄_{γ→γ′}; shares are positive with row sums n_R."""
    g = grammar
    A = X.make(g, seed)
    Bch = O.random_charge(g, np.random.default_rng(seed + 31), 0.2, 5.0)
    p = A.priced()
    cr = measure.cross_read(p, Bch)
    dB = np.bincount(g.prod_rule, A.P * Bch, minlength=len(g.n))
    gbar_AB = np.linalg.solve(np.eye(len(g.n)) - A.M, dB)
    gbar_prod_AB = Bch + g.C @ gbar_AB
    m_AB = g.n[g.prod_rule] * A.P * gbar_prod_AB / gbar_AB[g.prod_rule]
    assert O.rel(cr.expected_charge.array, gbar_AB) < 1e-9
    assert O.rel(cr.expected_charge_through.array, gbar_prod_AB) < 1e-9
    assert O.rel(cr.shares.array, m_AB) < 1e-9
    assert O.rel(cr.charge.array, Bch) < 1e-14
    assert O.rel(cr.shares.array, O.read_off(g, Bch, A.P)) < 1e-9
    assert np.all(cr.shares.array > 0)
    assert O.rel(np.bincount(g.prod_rule, cr.shares.array, minlength=len(g.n)), g.n) < 1e-9
    # the pricing at B with the cross shares IS the law
    back = g.price(charge=Bch, shares=cr.shares.array)
    assert O.rel(back.probabilities.array, A.P) < 1e-8
    assert O.rel(back.solved_charge.array, gbar_AB) < 1e-8
    assert O.rel(back.solved_charge_through.array, gbar_prod_AB) < 1e-8
    # Γ̄_{γ→γ′} is the expected B-charge: the library's own accumulated() reads the same solve
    assert measure.accumulated(p, Bch) == pytest.approx(gbar_AB[g.start_index], rel=1e-9)
    assert p.cross_read(Bch).total_residual == pytest.approx(cr.total_residual, rel=1e-14, abs=1e-14)
    # uniqueness: any other share vector at B prices a different law
    m2 = O.normalise_shares(g, cr.shares.array * np.exp(np.random.default_rng(3).normal(0, 0.3, len(Bch))))
    if np.any(g.n > 1):
        assert np.max(np.abs(g.price(charge=Bch, shares=m2).probabilities.array - A.P)) > 1e-6


@pytest.mark.parametrize("seed", SEEDS)
def test_work_distribution_and_residual(grammar, seed):
    """II.D15, II.30(d): theta = m_{γ→γ′}/n_R is a probability row; res_R = ln n_R - H(theta_R) = KL(theta || uniform) >= 0,
    zero iff the row of cross shares is equal; res_s = sum_R v^Q_s(R) res_R from every start."""
    g = grammar
    A = X.make(g, seed)
    Bch = O.random_charge(g, np.random.default_rng(seed + 41), 0.2, 5.0)
    p = A.priced()
    for s, name in enumerate(g.rules):
        cr = measure.cross_read(p, Bch, start=name)
        m_AB = O.read_off(g, Bch, A.P)
        theta = m_AB / g.n[g.prod_rule]
        assert O.rel(cr.work.array, theta) < 1e-9
        assert np.max(np.abs(np.bincount(g.prod_rule, cr.work.array, minlength=len(g.n)) - 1)) < 1e-9
        res = np.log(g.n) + np.bincount(g.prod_rule, theta * np.log(theta), minlength=len(g.n))
        res_kl = np.bincount(g.prod_rule, theta * np.log(theta * g.n[g.prod_rule]), minlength=len(g.n))
        assert np.max(np.abs(res - res_kl)) < 1e-12
        assert np.max(np.abs(cr.residual.array - res)) < 1e-9
        assert np.all(res >= -1e-12)
        v = X.visits_oracle(g, A.M, s)
        assert cr.total_residual == pytest.approx(float(v @ res), rel=1e-8, abs=1e-12)
        assert cr.start == name


@pytest.mark.parametrize("seed", SEEDS)
def test_cross_shares_are_all_equal_exactly_when_the_law_is_the_equal_share_pricing_at_B(grammar, seed):
    """II.30(b): m_{γ→γ′} = 1 iff Q is the equal-share pricing at B -- positive instances (the law IS the equal-share
    pricing at B; and at B proportional to A), negative instances (random pair of unrelated accountings)."""
    g = grammar
    A = X.make(g, seed, equal_shares=True)          # Q = equal-share pricing at A
    p = A.priced()
    cr_self = measure.cross_read(p, A.gamma)
    assert cr_self.agrees and np.max(np.abs(cr_self.shares.array - 1)) < 1e-9 and cr_self.total_residual < 1e-12
    for c in (0.01, 3.0, 1e4):                      # the cross shares depend only on the directions of the charges
        cr = measure.cross_read(p, A.gamma * c)
        assert cr.agrees and np.max(np.abs(cr.shares.array - 1)) < 1e-9
    # unrelated accountings: iff the equal-share pricings coincide, which they do not
    rng = np.random.default_rng(seed + 400)
    Bch = O.random_charge(g, rng, 0.2, 5.0)
    same = np.max(np.abs(equal_share_law(g, Bch) - A.P)) < 1e-7
    cr = measure.cross_read(p, Bch)
    assert cr.agrees == same
    assert (np.max(np.abs(cr.shares.array - 1)) < 1e-7) == same
    # symmetric: the equal-share pricing at B read at A
    q = g.price(charge=Bch)
    cr2 = measure.cross_read(q, A.gamma)
    assert cr2.agrees == same


def _cone_charge(g, Q, gbar):
    """II.D17: γ^cand_{Γ̄}(p) = Γ̄(R)/(n_R Q(p|R)) - sum_S c_p(S) Γ̄(S)."""
    return gbar[g.prod_rule] / (g.n[g.prod_rule] * Q) - g.C @ gbar


@pytest.mark.parametrize("seed", SEEDS)
def test_agreement_for_charges_that_are_not_proportional_but_price_the_same_law(grammar, seed):
    """II.30(b) with II.31: two inferred charges γ^cand_{Γ̄1}, γ^cand_{Γ̄2} (Γ̄2 not proportional to Γ̄1) have the same
    equal-share pricing Q; then m_{γ→γ′} = 1 and m_{γ′→γ} = 1, symmetrically, the agreement residual is 0 -- though the
    charges are not proportional (so 'the same direction' is sufficient but not necessary)."""
    g = grammar
    if len(g.n) == 1:
        pytest.skip("one rule: the cone of inferred charges is one ray (dimension = number of rules), every member proportional")
    A = X.make(g, seed, equal_shares=True)
    rng = np.random.default_rng(seed + 55)
    gbar1 = A.solved_charge
    d = gbar1 * rng.normal(0, 1, len(gbar1))                       # a random direction in solved-charge space
    gd = _cone_charge(g, A.P, d)                             # γ^cand is linear: γ^cand_{Γ̄1 + t d} = γ^cand_{Γ̄1} + t γ^cand_d
    neg = gd < 0
    t = 0.5 * min(1.0, float(np.min(A.gamma[neg] / -gd[neg])) if neg.any() else 1.0, float(np.min(0.5 * gbar1 / np.abs(d))))
    gbar2 = gbar1 + t * d
    g2 = _cone_charge(g, A.P, gbar2)
    assert np.all(gbar2 > 0) and np.all(g2 > 0)
    assert np.max(np.abs(g2 / A.gamma - (g2 / A.gamma)[0])) > 1e-8, "the second charge is proportional to the first"
    assert O.rel(_cone_charge(g, A.P, gbar1), A.gamma) < 1e-8          # γ^cand_{Γ̄} = the charge itself
    assert np.max(np.abs(equal_share_law(g, g2) - A.P)) < 1e-8      # my own check: the same law at charge g2
    p1 = A.priced()
    p2 = g.price(charge=g2)
    cr12 = measure.cross_read(p1, g2)
    cr21 = measure.cross_read(p2, A.gamma)
    for cr in (cr12, cr21):
        assert cr.agrees and np.max(np.abs(cr.shares.array - 1)) < 1e-7
        assert cr.total_residual == pytest.approx(0.0, abs=1e-10)
    # and the charges are genuinely different directions


@pytest.mark.parametrize("seed", SEEDS)
def test_scale_laws(grammar, seed):
    """II.30(c): rescaling γ changes nothing; rescaling γ′ by c scales Γ̄_{γ→γ′}, Γ̄_{γ→γ′} by c and leaves the cross shares
    and the residual fixed."""
    g = grammar
    A = X.make(g, seed)
    Bch = O.random_charge(g, np.random.default_rng(seed + 9), 0.2, 5.0)
    base = measure.cross_read(A.priced(), Bch)
    scaledA = measure.cross_read(g.price(charge=A.gamma * 12.5, shares=A.m), Bch)
    assert O.rel(scaledA.expected_charge.array, base.expected_charge.array) < 1e-9
    assert O.rel(scaledA.shares.array, base.shares.array) < 1e-9
    assert scaledA.total_residual == pytest.approx(base.total_residual, rel=1e-8, abs=1e-12)
    for c in (0.05, 40.0):
        sb = measure.cross_read(A.priced(), Bch * c)
        assert O.rel(sb.expected_charge.array, c * base.expected_charge.array) < 1e-9
        assert O.rel(sb.expected_charge_through.array, c * base.expected_charge_through.array) < 1e-9
        assert O.rel(sb.shares.array, base.shares.array) < 1e-9
        assert sb.total_residual == pytest.approx(base.total_residual, rel=1e-8, abs=1e-12)


def test_unit_charge_object_and_the_expected_size_reading():
    """The second accounting can be the unit charge: Γ̄_{A->unit} is the expected size from each rule."""
    import grammars as G
    g = G.costs()                  # costs on several productions: the step charge is not the unit charge
    p = g.price()
    cr = measure.cross_read(p, scfg.UnitCharge())
    M = p.mean_matrix()
    size = np.linalg.solve(np.eye(len(g.n)) - M, np.ones(len(g.n)))
    assert O.rel(cr.expected_charge.array, size) < 1e-9
    assert measure.accumulated(p, scfg.UnitCharge()) == pytest.approx(measure.expected_size(p), rel=1e-9)
    assert not cr.agrees           # the step-charge pricing is not the size-balanced pricing here (positive residual)
    assert cr.total_residual > 1e-6


@pytest.mark.parametrize("seed", SEEDS)
def test_recharge_reading(grammar, seed):
    """II.30(e): Q the equal-share pricing at A = gamma e^h, B = gamma: Γ̄_{γ→γ′} is the expected gamma-charge
    under the re-charged law (my solve with the re-charged law's output); m_{γ→γ′}(p) = Γ̄_{γ→γ′}(p) Γ̄_γ(R) /
    (Γ̄_{γ→γ′}(R) Γ̄_γ(p)); res_s = 0 iff the re-charged law is the law before the re-charge (checked via the divergence)."""
    g = grammar
    I = X.make(g, seed, equal_shares=True)
    p0 = I.priced()
    rng = np.random.default_rng(seed + 123)
    h = rng.normal(0, 0.6, len(I.gamma))
    ph = p0.recharge(h)
    gam_h = I.gamma * np.exp(h)
    Wh = O.solve_fixed_point(g, gam_h, np.ones(len(h)))
    Ph, wh = O.output(g, gam_h, np.ones(len(h)), Wh)
    cr = measure.cross_read(ph, I.gamma)
    gbar_AB = np.linalg.solve(np.eye(len(g.n)) - O.mean_matrix(g, Ph), np.bincount(g.prod_rule, Ph * I.gamma, minlength=len(g.n)))
    assert O.rel(cr.expected_charge.array, gbar_AB) < 1e-8
    gbar_prod_AB = I.gamma + g.C @ gbar_AB
    form = gbar_prod_AB * Wh[g.prod_rule] / (gbar_AB[g.prod_rule] * wh)
    assert O.rel(cr.shares.array, form) < 1e-8
    kl = measure.divergence(p0, ph)
    assert (cr.total_residual < 1e-8) == (kl < 1e-8), (cr.total_residual, kl)


def test_a_recharge_that_leaves_the_law_in_place_has_zero_residual():
    """II.30(e): 'a nonzero h can leave the law in place': S -> A has one production, so its charge cannot move the
    law; the re-charged pricing read at the old charge agrees (res = 0), although the solved charges moved."""
    g = scfg.Grammar.from_text('S -> A\nA -> "a" | "b"')
    p0 = g.price(charge=[1.0, 2.0, 3.0])
    ph = p0.recharge({("S", 0): 0.9})
    assert ph.solved_charge["S"] != pytest.approx(p0.solved_charge["S"], rel=1e-3)
    assert measure.divergence(p0, ph) == pytest.approx(0.0, abs=1e-12)
    cr = measure.cross_read(ph, p0.charge.array)
    assert cr.agrees and cr.total_residual == pytest.approx(0.0, abs=1e-12)
    # a re-charge that does move the law: positive residual and positive divergence
    pm = p0.recharge({("A", 0): -0.9})
    assert measure.divergence(p0, pm) > 1e-4
    assert measure.cross_read(pm, p0.charge.array).total_residual > 1e-5


@pytest.mark.parametrize("seed", SEEDS)
def test_cross_reading_of_a_cut_pricing_reads_its_drawn_law(grammar, seed):
    """II.27(b): at a cut pricing (a charge reading the pricing below each component) the law
    priced in the second accounting is the cut law Q: Γ̄_{γ→γ′} = (I - M_Q)^{-1} d^{γ′}, the cross shares are what my
    chart reads off Q at γ′, and pricing the full skeleton at γ′ with them gives Q back."""
    import l4families as F

    g = grammar
    p = g.price(charge=F.BelowCharge())
    assert p.cut
    Q = p.probabilities.array
    Bch = O.random_charge(g, np.random.default_rng(seed + 61), 0.2, 5.0)
    cr = measure.cross_read(p, Bch)
    M = O.mean_matrix(g, Q)
    gbar_AB = np.linalg.solve(np.eye(len(g.n)) - M, np.bincount(g.prod_rule, Q * Bch, minlength=len(g.n)))
    assert O.rel(cr.expected_charge.array, gbar_AB) < 1e-9
    assert O.rel(cr.shares.array, O.read_off(g, Bch, Q)) < 1e-9
    back = g.price(charge=Bch, shares=cr.shares.array)
    assert O.rel(back.probabilities.array, Q) < 1e-8
