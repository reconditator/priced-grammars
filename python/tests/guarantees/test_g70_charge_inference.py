"""G70 -- charge inference: at which charge is a given law the equal-share pricing output?

Guarantee G70 (quoted):

    "Charge inference: the charges at which a given strictly positive subcritical law is the equal-share pricing are
    exactly the candidate charges of the solved-charge vectors that keep them positive — a convex cone with one
    dimension per rule, parametrised by the solved charges one wants the grammar to have; it is nonempty exactly
    when every one-production-per-rule selection is transient (always on an acyclic skeleton), and a selection that
    is not is a finite certificate that no charge explains the law as balanced."

Chapters 4 and 9: II.D17 (γ^cand_{Γ̄}(p) = Γ̄(R)/(n_R Q(p|R)) - sum_S c_p(S) Γ̄(S); inference region; choice matrix
E_ch(R,S) = n_R Q(ch(R)|R) c_{ch(R)}(S)), II.31 (a) γ^cand_{Γ̄} is the family of charges at which Q is the equal-share pricing output, Γ̄_γ = Γ̄;
(b) shape: open convex cone, Γ̄ -> γ^cand_{Γ̄} linear and injective, sum_p Q γ^cand_{Γ̄} = ((I - M_Q) Γ̄); (c) nonempty iff every
choice matrix has radius < 1; then Γ̄ = 1 + T(Γ̄) has a unique positive solution Γ̄*, gamma_{Γ̄*}(p) >= 1/(n_R Q(p|R))
with equality at a maximising production of every rule; (d) a choice with rho(E_ch) >= 1 is a certificate;
(e) the witness R -> R x | a with Q = (q, 1-q): nonempty iff q < 1/2.

Oracles (independent): all choice enumerated and their radii by my own eigenvalues (`moracle.max_selection_radius`),
my own value iteration for Γ̄ = 1 + T(Γ̄), my own equal-share fixed point at a candidate charge (`oracle.py`), my own
read-off formula of the chart. Laws are random strictly positive subcritical laws (Dirichlet rows, rejection on rho < 0.97,
`oracle.random_subcritical_law`) entered through `Grammar.import_probabilities`, and pricing outputs of random
(charge, shares).

Checked on every battery shape at 6 seeded laws each (choice counts are small: at most 45). "Exactly" clauses
are checked in both directions on the instances found (nonempty and empty), plus the exact witness.
"""


import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import measure

SEEDS = range(6)


def law(g, seed, sharp=None):
    rng = np.random.default_rng([seed, 7, len(g.productions)])
    sharp = (0.4, 1.0, 3.0)[seed % 3] if sharp is None else sharp
    P = O.random_subcritical_law(g, rng, sharp=sharp)
    if P is None:
        pytest.skip("no subcritical strictly positive law found by rejection")
    return P


def nonempty_law(g, seed):
    """A strictly positive subcritical law near an equal-share pricing output (that output with every row perturbed
    by a log-normal factor, renormalised): mostly nonempty region, but not itself the equal-share output at the original charge."""
    I = X.make(g, seed + 300, rho_max=0.7, equal_shares=True)
    rng = np.random.default_rng([seed, 11])
    P = I.P * np.exp(rng.normal(0, 0.08, len(I.P)))
    P = P / np.bincount(g.prod_rule, P)[g.prod_rule]
    return P


def priced_law(g, P):
    return g.import_probabilities(O.law_dict(g, P))


def my_optimal_expected_charge(g, Q, maxit=2_000_000):
    """Γ̄ = 1 + T(Γ̄), T(Γ̄)(R) = max_p n_R Q(p|R) sum_S c_p(S) Γ̄(S), by value iteration from 1 (monotone)."""
    gbar = np.ones(len(g.n))
    for _ in range(maxit):
        t = g.n[g.prod_rule] * Q * (g.C @ gbar)
        T = np.zeros(len(g.n))
        np.maximum.at(T, g.prod_rule, t)
        new = 1.0 + T
        if np.max(np.abs(new - gbar) / new) < 1e-15:
            return new
        gbar = new
    return None


def cone_charge(g, Q, gbar):
    return gbar[g.prod_rule] / (g.n[g.prod_rule] * Q) - g.C @ gbar


@pytest.mark.parametrize("seed", SEEDS)
def test_nonempty_exactly_when_every_selection_is_transient(grammar, seed):
    """II.31(c), (d): lib.nonempty == (max over choice of rho(E_ch) < 1); when empty the returned choice is a
    certificate: its matrix (my own) has radius >= 1, equal to the reported selection_radius."""
    g = grammar
    Q = nonempty_law(g, seed) if seed % 2 else law(g, seed)       # odd seeds: near-equal-share laws (mostly nonempty)
    p = priced_law(g, Q)
    rmax, _ = X.max_selection_radius(g, Q)
    if abs(rmax - 1) < 1e-8:
        pytest.skip("a choice is critical to within 1e-8")
    found = measure.infer_charge(p)
    assert found.nonempty == (rmax < 1)
    idx = {(pr.rule, pr.index): i for i, pr in enumerate(g.productions)}
    sel = tuple(idx[k] for k in found.selection)
    assert len(sel) == len(g.n) and all(g.prod_rule[s] == r for r, s in enumerate(sel))      # one production per rule
    if not found.nonempty:
        assert found.solved_charge is None and found.charge is None
        r_sel = O.rho(X.selection_matrix(g, Q, sel))
        assert r_sel >= 1 - 1e-9
        assert found.selection_radius == pytest.approx(r_sel, rel=1e-7)
    else:
        assert found.selection_radius < 1


@pytest.mark.parametrize("seed", SEEDS)
def test_optimal_expected_charge_and_the_inferred_charge(grammar, seed):
    if seed % 2 == 1:
        return _optimal_expected_charge_check(grammar, nonempty_law(grammar, seed))
    return _optimal_expected_charge_check(grammar, law(grammar, seed))


def _optimal_expected_charge_check(g, Q):
    """II.31(c), (a): Γ̄* solves Γ̄ = 1 + T(Γ̄); gamma_{Γ̄*} = my candidate formula, >= 1/(n_R Q) with equality at a maximising
    production in every rule (the returned choice is one); the equal-share pricing at gamma_{Γ̄*} IS the law, with
    solved charges Γ̄*."""
    rmax, _ = X.max_selection_radius(g, Q)
    if rmax >= 1 - 1e-8:
        pytest.skip("empty region: nothing to infer")
    p = priced_law(g, Q)
    found = measure.infer_charge(p)
    assert found.nonempty
    gbar_star = my_optimal_expected_charge(g, Q)
    assert gbar_star is not None
    assert O.rel(found.solved_charge.array, gbar_star) < 1e-8
    gam = cone_charge(g, Q, gbar_star)
    assert O.rel(found.charge.array, gam) < 1e-8
    assert np.all(gam > 0)
    lower = 1.0 / (g.n[g.prod_rule] * Q)
    assert np.all(gam >= lower * (1 - 1e-9))
    for r in range(len(g.n)):
        ps = np.flatnonzero(g.prod_rule == r)
        assert np.min(gam[ps] / lower[ps]) == pytest.approx(1.0, abs=1e-8)       # equality at some production of every rule
    idx = {(pr.rule, pr.index): i for i, pr in enumerate(g.productions)}
    for k in found.selection:                                                      # ... the returned choice maximises
        assert gam[idx[k]] == pytest.approx(lower[idx[k]], rel=1e-8)
    # the equal-share pricing at the inferred charge is the law, with Γ̄_{γ,m} = Γ̄*
    back = g.price(charge=found.charge.array)
    assert O.rel(back.probabilities.array, Q) < 1e-7
    assert O.rel(back.solved_charge.array, gbar_star) < 1e-7
    gbar_mine = O.solve_fixed_point(g, gam, np.ones(len(gam)))
    assert O.rel(gbar_mine, gbar_star) < 1e-7
    # the library's candidate_charge reads the same formula for any Γ̄
    assert O.rel(measure.candidate_charge(p, gbar_star).array, gam) < 1e-8


@pytest.mark.parametrize("seed", range(3))
def test_pricing_outputs_at_equal_shares_are_always_in_the_nonempty_case(grammar, seed):
    """II.31(a): a pricing output at equal shares is the equal-share pricing at its own charge, so the region is nonempty
    and contains Γ̄_{γ,m}: every choice matrix has radius < 1, and γ^cand_{Γ̄} = the charge."""
    g = grammar
    I = X.make(g, seed, rho_max=0.97, equal_shares=True)
    p = I.priced()
    rmax, _ = X.max_selection_radius(g, I.P)
    assert rmax < 1
    found = measure.infer_charge(p)
    assert found.nonempty
    assert O.rel(measure.candidate_charge(p, I.solved_charge).array, I.gamma) < 1e-8
    assert np.max(np.abs(cone_charge(g, I.P, I.solved_charge) - I.gamma)) < 1e-8 * I.gamma.max()
    back = g.price(charge=found.charge.array)
    assert O.rel(back.probabilities.array, I.P) < 1e-7


@pytest.mark.parametrize("seed", SEEDS)
def test_nonempty_selection_radius_agrees_with_my_pricing_for_random_shares(grammar, seed):
    """A pricing output at random SHARES is also a law on the skeleton: lib and oracle agree on emptiness."""
    g = grammar
    I = X.make(g, seed, rho_max=0.97, spread=1.5)
    rmax, _ = X.max_selection_radius(g, I.P)
    if abs(rmax - 1) < 1e-8:
        pytest.skip("critical")
    assert measure.infer_charge(I.priced()).nonempty == (rmax < 1)


@pytest.mark.parametrize("seed", range(4))
def test_the_cone_every_member_prices_the_law_at_its_own_expected_charges(grammar, seed):
    """II.31(a), (b): for Γ̄ in the region (Γ̄* plus a random direction, kept positive), γ^cand_{Γ̄} > 0, the equal-share
    pricing at γ^cand_{Γ̄} has output Q and solved charges Γ̄; γ^cand_{Γ̄} is linear and injective in Γ̄; the cone is convex."""
    g = grammar
    Q = nonempty_law(g, seed) if seed % 2 else law(g, seed)
    rmax, _ = X.max_selection_radius(g, Q)
    if rmax >= 1 - 1e-8:
        pytest.skip("empty region")
    gbar1 = my_optimal_expected_charge(g, Q)
    rng = np.random.default_rng(seed + 66)
    members = [gbar1]
    for _ in range(3):
        d = gbar1 * rng.normal(0, 1, len(gbar1))
        gd = cone_charge(g, Q, d)
        g1 = cone_charge(g, Q, gbar1)
        neg = gd < 0
        t = 0.5 * min(1.0, float(np.min(g1[neg] / -gd[neg])) if neg.any() else 1.0, float(np.min(0.5 * gbar1 / np.abs(d))))
        members.append(gbar1 + t * d)
    for gbar in members:
        gam = cone_charge(g, Q, gbar)
        assert np.all(gam > 0)
        back = g.price(charge=gam)
        assert O.rel(back.probabilities.array, Q) < 1e-7
        assert O.rel(back.solved_charge.array, gbar) < 1e-7
        assert O.rel(measure.candidate_charge(priced_law(g, Q), gbar).array, gam) < 1e-8
    # linear in Γ̄
    a, b = 0.37, 1.9
    Ea, Eb = members[1], members[2]
    assert np.max(np.abs(cone_charge(g, Q, a * Ea + b * Eb) - a * cone_charge(g, Q, Ea) - b * cone_charge(g, Q, Eb))) < 1e-9 * np.max(cone_charge(g, Q, Ea))
    # Sum_p Q γ^cand_{Γ̄} = ((I - M_Q) Γ̄)(R)
    M = O.mean_matrix(g, Q)
    for gbar in members:
        assert np.max(np.abs(np.bincount(g.prod_rule, Q * cone_charge(g, Q, gbar), minlength=len(g.n)) - (np.eye(len(g.n)) - M) @ gbar)) < 1e-9 * gbar.max()
    # convex: midpoints of cone members are in the cone
    for gbar in members[1:]:
        assert np.all(cone_charge(g, Q, 0.5 * (gbar1 + gbar)) > 0)
    # injective on all of R^V: the matrix of Γ̄ -> γ^cand_{Γ̄} has full column rank = number of rules ("one dimension per rule")
    cols = np.array([cone_charge(g, Q, np.eye(len(g.n))[i]) for i in range(len(g.n))]).T
    assert np.linalg.matrix_rank(cols) == len(g.n)


@pytest.mark.parametrize("seed", range(4))
def test_a_charge_outside_the_cone_does_not_price_the_law(grammar, seed):
    """II.31(a) 'exactly', both directions, on a law Q whose cone is NONEMPTY: a positive charge of the form
    γ^cand_{Γ̄} (Γ̄ in the region) prices Q at equal shares; a positive charge NOT of that form (checked by my own
    least squares: its distance to the range of Γ̄ -> γ^cand_{Γ̄} is bounded away from zero) prices a different law."""
    g = grammar
    if not np.any(g.n > 1):
        pytest.skip("every rule has one production: the map Γ̄ -> γ^cand_{Γ̄} is onto, no charge lies outside")
    Q = nonempty_law(g, seed)
    rmax, _ = X.max_selection_radius(g, Q)
    if rmax >= 1 - 1e-8:
        pytest.skip("empty region for this near-equal-share law")
    gbar = my_optimal_expected_charge(g, Q)
    assert gbar is not None
    gam_in = cone_charge(g, Q, gbar)
    assert np.all(gam_in > 0)
    # the converse: the cone member prices the law
    assert O.rel(g.price(charge=gam_in).probabilities.array, Q) < 1e-7
    # a charge outside the cone: gam_in plus a direction orthogonal to the range of the (linear) candidate map
    A = np.array([cone_charge(g, Q, np.eye(len(g.n))[i]) for i in range(len(g.n))]).T
    rng = np.random.default_rng(seed + 1)
    r = rng.normal(0, 1, len(gam_in))
    r_perp = r - A @ np.linalg.lstsq(A, r, rcond=None)[0]
    assert np.linalg.norm(r_perp) > 1e-6 * np.linalg.norm(r)
    t = 0.5 * float(np.min(gam_in / np.abs(r_perp)))
    gam = gam_in + t * r_perp
    assert np.all(gam > 0)
    resid = gam - A @ np.linalg.lstsq(A, gam, rcond=None)[0]
    assert np.linalg.norm(resid) > 1e-4 * np.linalg.norm(gam)            # not of the form γ^cand_{Γ̄}, any Γ̄
    P_gam = g.price(charge=gam).probabilities.array
    assert np.max(np.abs(P_gam - Q)) > 1e-6


def test_acyclic_skeleton_is_always_nonempty():
    import grammars as G
    g = G.acyclic()
    for seed in range(8):
        Q = law(g, seed)
        assert X.max_selection_radius(g, Q)[0] == 0.0         # every choice matrix is nilpotent
        assert measure.infer_charge(priced_law(g, Q)).nonempty


@pytest.mark.parametrize("q,nonempty", [(0.2, True), (0.4, True), (0.49, True), (0.5, False), (0.6, False), (0.9, False)])
def test_witness_II31e_stay_probability_below_one_half(q, nonempty):
    """II.31(e): R -> R x | a with Q = (q, 1-q): A_stay = (2q): the region is nonempty iff q < 1/2. At q < 1/2 the region is
    the ray Γ̄ > 0 with γ^cand_{Γ̄}(stay) = Γ̄(1/(2q) - 1), γ^cand_{Γ̄}(a) = Γ̄/(2(1-q)); Γ̄* = 1/(1 - 2q)."""
    g = scfg.Grammar.from_text('R -> R "x" | "a"')
    p = g.import_probabilities({"R": [q, 1 - q]})
    found = measure.infer_charge(p)
    assert found.nonempty == nonempty
    if nonempty:
        gbar = 1 / (1 - 2 * q)
        assert found.solved_charge["R"] == pytest.approx(gbar, rel=1e-9)
        assert found.charge[("R", 0)] == pytest.approx(gbar * (1 / (2 * q) - 1), rel=1e-9)
        assert found.charge[("R", 1)] == pytest.approx(gbar / (2 * (1 - q)), rel=1e-9)
        for t in (0.3, 7.0):                                      # one ray: every positive multiple works
            assert measure.candidate_charge(p, [t * gbar])[("R", 1)] == pytest.approx(t * gbar / (2 * (1 - q)), rel=1e-9)
            back = g.price(charge=[t * gbar * (1 / (2 * q) - 1), t * gbar / (2 * (1 - q))])
            assert back.probability("R", 0) == pytest.approx(q, abs=1e-9)
    else:
        assert found.selection == (("R", 0),)
        assert found.selection_radius == pytest.approx(2 * q, rel=1e-9)
        assert found.selection_radius >= 1.0


def test_no_charge_explains_a_law_that_has_no_inferred_charge():
    """II.31(d) consequence on the witness q = 0.6: the equal-share pricing at EVERY positive charge draws the stay
    production with probability < 1/2 (the stay's solved charge through it exceeds the rule's), so no cost accounting explains
    Q = (0.6, 0.4) as balanced. 2000 random charges over 6 decades."""
    g = scfg.Grammar.from_text('R -> R "x" | "a"')
    rng = np.random.default_rng(0)
    worst = 0.0
    for gam in np.exp(rng.uniform(np.log(1e-3), np.log(1e3), (2000, 2))):
        gbar = O.solve_fixed_point(g, gam, np.ones(2))
        P, _ = O.output(g, gam, np.ones(2), gbar)
        worst = max(worst, P[0])
    assert worst < 0.5


def test_cross_reading_of_a_law_without_an_inferred_charge_never_agrees():
    """II.31(d): when the region is empty, the cross shares at any charge are never all equal (II.30(b))."""
    g = scfg.Grammar.from_text('R -> R "x" | "a"')
    p = g.import_probabilities({"R": [0.6, 0.4]})
    assert not measure.infer_charge(p).nonempty
    rng = np.random.default_rng(1)
    for gam in np.exp(rng.uniform(np.log(1e-2), np.log(1e2), (200, 2))):
        cr = measure.cross_read(p, gam)
        assert not cr.agrees and cr.total_residual > 1e-9
