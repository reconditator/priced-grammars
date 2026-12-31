"""G4 — canonicity of the equal-share pricing.

Guarantee G4 (quoted):

    "Canonicity: the equal-share pricing — the charge-balanced pricing — is the unique proper subcritical law under
    which every production of every rule carries an equal share of the rule's solved charge (at the unit charge,
    size-balanced: each production contributes equally to the expected derivation size); each rule's solved charge is
    the Itakura–Saito centroid of the solved charges through its productions, weighted by the shares. Why this mean
    and no other: every fixed point of every mean shape is coherent (every rung below zero has one, and a rung at or
    above zero can have none: stated witness, I.17(h)), but only the reciprocal makes each production's share-weighted
    contribution equal, is the one monotone mean shape under the `n·min` bound, and is the one rung whose operator is
    monotone and bounded — the harmonic mean is forced, not chosen (I.17)."

(Chapter 2, I.16: (a) equal contributions Q(p|R) Γ̄^γ_Q(p) within every rule; (b) at share vector m the contributions
stand in the ratios m_p : m_q; (c) Γ̄(R) = argmin_{y>0} sum_p m_p IS(y, Γ̄(p)), IS(a,b) = a/b - ln(a/b) - 1.)

Clauses and checks:
  * balance: the contributions Q(p|R) Γ̄^γ_Q(p) are equal within each rule, with Γ̄^γ_Q computed from the law's own
    expected charge Γ̄^γ_Q (a linear solve of (I - M) x = d in the oracle, NOT the library's Γ̄);
  * ratios m_p : m_q at general shares (I.16(b));
  * size-balanced at the unit charge, checked by MONTE CARLO as well: the mean of size * 1[root production = p]
    is the same for every production p of the start rule (within 4.5 standard errors);
  * Itakura–Saito centroid: Γ̄(R) minimises sum_p m_p IS(y, Γ̄(p)) (numerical minimisation, scipy);
  * UNIQUENESS ("the unique proper subcritical law"): a universally quantified clause, checked by running a
    randomly-started least-squares search for subcritical laws with equal contributions (rows free, in
    softmax coordinates) on small grammars; every converged solution must equal the library's pricing.
    This is evidence on many random starts, not a proof.
  * WHY THIS MEAN (I.17), with my own mean-shape operator Φ_φ written from I.D17 (the package has no rung object: no
    operation uses one, I.D17): (a) every shape's fixed point (rungs −3 … −0.2 and 1/(1+u), by my own iteration from
    zero) is coherent on the battery; (b), (e) equal contributions only at the reciprocal (the two-terminal witness);
    (c) on the rung axis only r = −1 is monotone and bounded; (f) the reciprocal is the one monotone shape under the
    n·min bound (witness 1/(1+u)); (g) Γ̄ is the dividing line between the rungs above and below −1; (h) no fixed point
    at r ≥ 0 on R -> t | <R><R>, fixed points at r < 0 found by my own iteration; (d) every shape is the package's
    charged operator (`scfg.solve.operator`) at its own shares m^φ(x).
"""

import numpy as np
import oracle as O
import pytest
from scipy.optimize import least_squares, minimize_scalar

import scfg
from grammars import acyclic, branching, epsilon, left_linear, middle_linear, mutual, mutual_linear, right_linear, ternary
from scfg.operator import System, global_system, mean_shape_operator


def contributions(g, gamma, P):
    """Q(p|R) Γ̄^γ_Q(p) with Γ̄^γ_Q(p) = gamma(p) + sum_S c_p(S) Γ̄^γ_Q(S); also Γ̄^γ_Q."""
    gbar_Q = O.expected_charge_of_law(g, gamma, P)
    assert gbar_Q is not None
    return P * (gamma + g.C @ gbar_Q), gbar_Q


@pytest.mark.parametrize("seed", range(3))
def test_equal_shares_give_equal_contributions_within_every_rule(grammar, seed):
    g = grammar
    rng = np.random.default_rng(10 + seed)
    gamma = O.random_charge(g, rng) if seed else 1.0 + g.cost
    p = g.price(charge=gamma)                                   # equal shares by default
    assert np.allclose(p.shares.array, 1.0)
    P = p.probabilities.array
    contrib, gbar_Q = contributions(g, gamma, P)
    for r in range(len(g.n)):
        c = contrib[g.prod_rule == r]
        assert np.allclose(c, c[0], rtol=1e-8)
        assert c[0] == pytest.approx(gbar_Q[r] / g.n[r], rel=1e-8)   # each carries 1/n_R of Γ̄^γ_Q(R)
    assert O.rel(gbar_Q, p.solved_charge.array) < 1e-7              # the law's own expected charge is Γ̄


@pytest.mark.parametrize("seed", range(3))
def test_contributions_stand_in_the_ratio_of_the_shares(grammar, seed):
    """I.16(b): P_{gamma,m} has contributions in the ratios m_p : m_q within every rule."""
    g = grammar
    rng = np.random.default_rng(20 + seed)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 1.5)
    P = g.price(charge=gamma, shares=m).probabilities.array
    contrib, gbar_Q = contributions(g, gamma, P)
    for r in range(len(g.n)):
        idx = g.prod_rule == r
        assert np.allclose(contrib[idx] / contrib[idx].sum(), m[idx] / g.n[r], rtol=1e-7)


def test_size_balanced_at_the_unit_charge(grammar):
    """Unit charge: every production contributes equally to the expected derivation size."""
    g = grammar
    p = g.price(charge=scfg.UnitCharge())
    ones = np.ones(len(g.productions))
    P = p.probabilities.array
    contrib, L = contributions(g, ones, P)                       # L: expected size from each rule
    for r in range(len(g.n)):
        c = contrib[g.prod_rule == r]
        assert np.allclose(c, L[r] / g.n[r], rtol=1e-8)
    assert O.rel(L, p.solved_charge.array) < 1e-7


@pytest.mark.parametrize("make", [acyclic, right_linear, branching, mutual, middle_linear])
def test_size_balanced_monte_carlo(make):
    """Independent of every formula: from the start rule, 𝔼[size ; root production = p] is the same for all
    productions p of the start rule (the empirical contribution of p)."""
    g = make()
    p = g.price(charge=scfg.UnitCharge())
    N = 40000
    draws = p.sample(N, seed=99)
    k = int(g.n[g.start_index])
    size = np.array([d.size for d in draws], dtype=float)
    idx = np.array([d.production.index for d in draws])
    contrib = np.array([np.sum(size * (idx == j)) / N for j in range(k)])
    # standard error of each contribution mean
    se = np.array([np.std(size * (idx == j), ddof=1) / np.sqrt(N) for j in range(k)])
    assert np.all(np.abs(contrib - contrib.mean()) <= 4.5 * np.sqrt(se ** 2 + se.mean() ** 2) + 1e-12)
    # and each equals Γ̄(start)/n_start
    gbar0 = p.solved_charge[g.rules[g.start_index]]
    assert np.all(np.abs(contrib - gbar0 / k) <= 4.5 * se + 1e-12)


@pytest.mark.parametrize("seed", range(3))
def test_expected_charge_is_the_itakura_saito_centroid_of_the_expected_charges_through(grammar, seed):
    g = grammar
    rng = np.random.default_rng(30 + seed)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 1.5)
    p = g.price(charge=gamma, shares=m)
    gbar, gbar_prod = p.solved_charge.array, p.solved_charge_through.array
    for r in range(len(g.n)):
        idx = g.prod_rule == r
        mr, wr = m[idx], gbar_prod[idx]

        def f(t):                                                # t = ln y
            y = np.exp(t)
            return float(np.sum(mr * (y / wr - np.log(y / wr) - 1.0)))

        res = minimize_scalar(f, bracket=(np.log(wr.min()), np.log(wr.max()) + 1e-3), tol=1e-12)
        assert np.exp(res.x) == pytest.approx(gbar[r], rel=1e-5)
        assert f(np.log(gbar[r])) <= f(np.log(gbar[r]) + 1e-3) and f(np.log(gbar[r])) <= f(np.log(gbar[r]) - 1e-3)
        # and the closed form of the centroid: harmonic mean weighted by shares
        assert gbar[r] == pytest.approx(mr.sum() / np.sum(mr / wr), rel=1e-9)


def test_witness_one_production_rule_is_trivially_balanced():
    g = scfg.Grammar.from_text('S -> "a"')
    p = g.price()
    assert p.probability("S", 0) == 1.0 and p.solved_charge["S"] == pytest.approx(1.0)


# ------------------------------------------------------------------------------------- uniqueness
SMALL = [acyclic, right_linear, left_linear, middle_linear, branching, ternary, mutual_linear, mutual, epsilon]


def _softmax_rows(g, t):
    e = np.exp(t - t.max())
    s = np.bincount(g.prod_rule, e)
    return e / s[g.prod_rule]


@pytest.mark.parametrize("make", SMALL)
def test_no_other_subcritical_law_has_equal_contributions(make):
    """Uniqueness, evidence: random starts of a least-squares search over proper laws (rows in softmax
    coordinates) for a SUBCRITICAL law with equal contributions in every rule. Every solution found is the
    library's equal-share pricing."""
    g = make()
    gamma = 1.0 + g.cost
    target = g.price(charge=gamma).probabilities.array
    rng = np.random.default_rng(404)
    found = 0

    def resid(t):
        P = _softmax_rows(g, t)
        M = O.mean_matrix(g, P)
        if O.rho(M) >= 0.999:
            return np.full(len(P), 10.0)
        contrib = P * (gamma + g.C @ np.linalg.solve(np.eye(len(g.n)) - M, np.bincount(g.prod_rule, P * gamma)))
        out = []
        for r in range(len(g.n)):
            c = contrib[g.prod_rule == r]
            out.extend(list((c - c.mean()) / c.mean()))
        return np.array(out)

    for _ in range(25):
        P0 = O.random_subcritical_law(g, rng, sharp=2.0)
        if P0 is None:
            continue
        t0 = np.log(P0)
        sol = least_squares(resid, t0, xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=400)
        P = _softmax_rows(g, sol.x)
        if sol.cost < 1e-18 and O.rho(O.mean_matrix(g, P)) < 0.999:
            found += 1
            assert np.allclose(P, target, atol=1e-6), (P, target)
    assert found >= 3        # the search is not vacuous: it did converge from several random starts


def test_a_generic_subcritical_law_is_not_balanced(grammar):
    """Converse direction of 'unique': random subcritical laws other than the pricing are unbalanced."""
    g = grammar
    if np.all(g.n == 1):
        pytest.skip("every rule has one production: every law is balanced")
    rng = np.random.default_rng(55)
    gamma = 1.0 + g.cost
    target = g.price(charge=gamma).probabilities.array
    for _ in range(5):
        P = O.random_subcritical_law(g, rng)
        if P is None or np.allclose(P, target, atol=1e-3):
            continue
        contrib, _ = contributions(g, gamma, P)
        spread = max(np.ptp(contrib[g.prod_rule == r]) / contrib[g.prod_rule == r].mean() for r in range(len(g.n)))
        assert spread > 1e-6


# ------------------------------------------------------------------------------------------ the real grammars
@pytest.mark.parametrize("seed", range(2))
def test_real_grammars_equal_shares_give_equal_contributions_and_shares_set_the_ratios(real_grammar, seed):
    """G4 on c / java / python / plsql, contributions from my own linear solve (not the library's Γ̄)."""
    g = real_grammar
    rng = np.random.default_rng(60 + seed)
    gamma = 1.0 + g.cost if seed == 0 else O.random_charge(g, rng, 1e-2, 1e2)
    m = np.ones(len(g.productions)) if seed == 0 else O.random_shares(g, rng, 1.0)
    P = g.price(charge=gamma, shares=m).probabilities.array
    contrib, gbar_Q = contributions(g, gamma, P)
    rows = g.prod_rule
    tot = np.bincount(rows, contrib)
    assert np.allclose(contrib / tot[rows], m / g.n[rows], rtol=1e-6)      # I.16(a)/(b)
    assert np.allclose(tot, gbar_Q, rtol=1e-8)                                  # each row carries all of Γ̄^γ_Q(R)


# ------------------------------------------------------------------------- I.17: why the harmonic mean (G4's last sentence)
# My own mean-shape operator, written from I.D17: Φ_φ(x)(R) = Σ_p u_p φ(u_p) / Σ_p φ(u_p), u_p = γ_x(p) = γ(p) + Σ_S c_p(S) x(S),
# at equal shares. The package has no rung object and needs none (I.D17: "no operation of the program uses a rung
# operator"); these tests are the oracle's, tied to the package only through its harmonic pricing Γ̄.
RUNGS_MONOTONE = (-1.0, -0.5, -0.2)        # r in [-1, 0]
RUNGS_BELOW = (-1.5, -3.0)                 # r < -1: fixed points exist, the operator is not monotone


def payloads(g, gamma, x):
    return gamma + np.asarray(g.C, dtype=float) @ x


def shape_operator(g, gamma, x, phi):
    u = payloads(g, gamma, x)
    f = phi(u)
    return np.bincount(g.prod_rule, u * f, minlength=len(g.n)) / np.bincount(g.prod_rule, f, minlength=len(g.n))


def my_shape_fixed_point(g, gamma, phi, cap=200_000):
    """My own iteration x <- Φ_φ(x) from zero; None when it does not settle within `cap` steps."""
    x = np.zeros(len(g.n))
    for _ in range(cap):
        y = shape_operator(g, gamma, x, phi)
        if not np.all(np.isfinite(y)) or np.max(y) > 1e12:
            return None
        if np.max(np.abs(y - x) / y) < 1e-14:
            return y
        x = y
    return None


def rung(r):
    return lambda u: u ** r


SHAPES = [("rung -1 (harmonic)", rung(-1.0)), ("rung -0.5", rung(-0.5)), ("rung -0.2", rung(-0.2)),
          ("rung -1.5", rung(-1.5)), ("rung -3", rung(-3.0)), ("1/(1+u)", lambda u: 1.0 / (1.0 + u))]


@pytest.mark.parametrize("name, phi", SHAPES, ids=[s[0] for s in SHAPES])
def test_every_shape_is_coherent(grammar, name, phi):
    """I.17(a): "every fixed point x ≥ 0 of Φ_φ is coherent: the law it induces, Q_x(p|R) := φ(u_p) / Σ_{q∈R} φ(u_q), is
    proper, strictly positive and subcritical, and its expected charge is x" (G4: "every fixed point of
    every mean shape is coherent")."""
    g = grammar
    gamma = O.random_charge(g, np.random.default_rng(170), 0.5, 2.0)
    x = my_shape_fixed_point(g, gamma, phi)
    assert x is not None, name
    f = phi(payloads(g, gamma, x))
    Q = f / np.bincount(g.prod_rule, f, minlength=len(g.n))[g.prod_rule]
    assert np.allclose(np.bincount(g.prod_rule, Q), 1.0) and np.all(Q > 0)
    assert O.rho(O.mean_matrix(g, Q)) < 1
    assert O.rel(O.expected_charge_of_law(g, gamma, Q), x) < 1e-9
    package = mean_shape_operator(global_system(g, gamma, np.ones(len(gamma))), phi)
    assert O.rel(package(x), x) < 1e-9 and np.allclose(package.law(x), Q, rtol=1e-9)


@pytest.mark.parametrize("name, phi", SHAPES, ids=[s[0] for s in SHAPES])
def test_equal_contributions_only_at_the_reciprocal(name, phi):
    """I.17(b), (e): Q_x has equal contributions Q_x(p|R)·u_p within every rule iff h(u) = u·φ(u) is constant on the
    payloads; the witness of (e): one rule with two terminal productions at charges a ≠ b, payloads a and b at every
    state, so equal contributions force h(a) = h(b) — only φ = c/u (G4: "only the reciprocal makes each production's
    share-weighted contribution equal")."""
    g = scfg.Grammar.from_text('R -> "a" | "b"')
    gamma = np.array([1.0, 7.0])
    x = shape_operator(g, gamma, np.zeros(1), phi)
    f = phi(gamma)
    contrib = f / f.sum() * gamma
    equal = abs(contrib[0] - contrib[1]) <= 1e-12 * contrib.max()
    assert equal == name.startswith("rung -1 ")
    if equal:  # the law is the equal-share pricing at gamma
        assert np.allclose(f / f.sum(), g.price(charge=gamma).probabilities.array, rtol=1e-12)
        assert x[0] == pytest.approx(g.price(charge=gamma).solved_charge.array[0], rel=1e-12)


def two_terminals(*charges):
    """One rule at equal shares whose productions reference nothing: their payloads are their charges."""
    k = len(charges)
    return System(np.array(charges), np.zeros((k, 1)), np.ones(k), np.array([float(k)]), np.zeros(k, dtype=int))


@pytest.mark.parametrize("r", [-3.0, -1.5, -1.0, -0.5, -0.2, 0.0, 0.5, 1.0])
def test_on_the_rung_axis_only_the_harmonic_rung_is_monotone_and_bounded(r):
    """I.17(c): "Φ_φ is monotone in the state at every production count iff r ∈ [−1, 0], and bounded when every
    payload but one is sent to infinity iff r ≤ −1; both iff r = −1" — on one rule R -> <S> | t with the
    payload of <S> moved (two productions suffice for the failures)."""
    def value(u1, u2):  # the package's rung operator on one rule with two terminal productions, charged u1 and u2
        return mean_shape_operator(two_terminals(u1, u2), r)(np.zeros(1))[0]

    assert value(2.0, 5.0) == pytest.approx((2.0 * rung(r)(2.0) + 5.0 * rung(r)(5.0)) / (rung(r)(2.0) + rung(r)(5.0)))
    grid = np.geomspace(1e-3, 1e3, 400)
    monotone = all(np.all(np.diff([value(u1, u2) for u1 in grid]) >= -1e-12 * value(grid[-1], u2))
                   for u2 in (1e-2, 1.0, 1e2))
    assert monotone == (-1.0 <= r <= 0.0)
    far = value(1.0, 1e12)
    assert (far <= 2.0 + 1e-6) == (r <= -1.0)  # bounded by n·u_1 when the other payload is sent to infinity


def test_the_reciprocal_is_the_one_monotone_shape_under_the_n_min_bound():
    """I.17(f): Φ_φ is monotone and satisfies Φ_φ(x)(R) ≤ n_R·min_p u_p iff φ = c/u; witness: φ(u) = 1/(1 + u) is
    monotone and stays bounded when one payload is sent to infinity, and is not the reciprocal — it breaks n·min
    (G4: "is the one monotone shape under the n·min bound")."""
    def witness(u):
        return 1.0 / (1.0 + u)
    def value(phi, u):
        got = float(mean_shape_operator(two_terminals(*u), phi)(np.zeros(1))[0])
        assert got == pytest.approx(float(np.sum(u * phi(u)) / np.sum(phi(u))), rel=1e-12)
        return got
    grid = np.geomspace(1e-3, 1e3, 300)
    for phi in (rung(-1.0), witness):
        assert np.all(np.diff([value(phi, np.array([u1, 5.0])) for u1 in grid]) >= -1e-12)  # monotone
    assert value(witness, np.array([1.0, 1e12])) < 3.0                                     # bounded
    for u in (np.array([1.0, 100.0]), np.array([0.1, 3.0, 50.0])):
        assert value(rung(-1.0), u) <= len(u) * u.min() * (1 + 1e-12)
    assert value(witness, np.array([1.0, 100.0])) > 2 * 1.0                                # n·min broken


@pytest.mark.parametrize("r", RUNGS_MONOTONE[1:] + RUNGS_BELOW)
def test_the_harmonic_fixed_point_is_the_dividing_line(grammar, r):
    """I.17(g): "At equal shares a fixed point of the rung operator at r ≥ −1 is ... ≥ Γ̄, and at r ≤ −1 ... ≤ Γ̄" — my own
    rung fixed points against the package's harmonic Γ̄ at the same charge."""
    g = grammar
    gamma = O.random_charge(g, np.random.default_rng(171), 0.5, 2.0)
    gbar = g.price(charge=gamma).solved_charge.array
    x = my_shape_fixed_point(g, gamma, rung(r))
    assert x is not None
    if r > -1:
        assert np.all(x >= gbar * (1 - 1e-9))
    else:
        assert np.all(x <= gbar * (1 + 1e-9))


@pytest.mark.parametrize("r", [0.0, 0.5, 1.0, 3.0])
def test_a_rung_at_or_above_zero_has_no_fixed_point_on_the_witness(r):
    """I.17(h): "For every r ≥ 0 the rung operator has none on the productive skeleton R -> t | <R><R>: its value is at least the arithmetic mean of the payloads, which exceeds the state" (G4: "a rung at or above zero can have none")."""
    g = scfg.Grammar.from_text('R -> "t" | R R')
    gamma = np.array([1.0, 1.0])
    for x in np.concatenate([[0.0], np.geomspace(1e-6, 1e12, 400)]):
        u = payloads(g, gamma, np.array([x]))
        assert shape_operator(g, gamma, np.array([x]), rung(r))[0] >= u.mean() * (1 - 1e-15) > x
    assert my_shape_fixed_point(g, gamma, rung(r), cap=10_000) is None


@pytest.mark.parametrize("r", RUNGS_MONOTONE + RUNGS_BELOW + (-0.01,))
def test_rung_fixed_points_exist_below_zero(r):
    """I.17(h), I.17(h)″: "fixed points of the rung operator exist on every productive skeleton exactly for r < 0": found by my
    own iteration from zero on the witness R -> t | <R><R> and on a two-rule branching grammar."""
    for text in ('R -> "t" | R R', 'A -> "a" B | "x"\nB -> "b" A | A A | "y"'):
        g = scfg.Grammar.from_text(text)
        gamma = np.linspace(1.0, 2.0, len(g.productions))
        x = my_shape_fixed_point(g, gamma, rung(r), cap=2_000_000)
        assert x is not None and np.all(x > 0)
        assert O.rel(shape_operator(g, gamma, x, rung(r)), x) < 1e-12


@pytest.mark.parametrize("name, phi", SHAPES, ids=[s[0] for s in SHAPES])
def test_every_shape_is_a_charged_operator_at_its_own_shares(grammar, name, phi):
    """I.17(d): "At every state with positive payloads, Φ_φ(x)(R) = Φ_{γ,m^φ(x)}(x)(R) with m^φ_p := n_R·h(u_p) /
    Σ_{q∈R} h(u_q), a share vector; it is 𝟙 exactly when h is constant on the rule's payloads" — my Φ_φ against the
    package's charged operator at those shares."""
    from scfg import solve

    g = grammar
    rng = np.random.default_rng(172)
    gamma = O.random_charge(g, rng, 0.5, 2.0)
    x = rng.uniform(0.0, 5.0, len(g.n))
    u = payloads(g, gamma, x)
    h = u * phi(u)
    m = g.n[g.prod_rule] * h / np.bincount(g.prod_rule, h, minlength=len(g.n))[g.prod_rule]
    system = solve.global_system(g, gamma, m)
    assert np.allclose(solve.operator(system, x), shape_operator(g, gamma, x, phi), rtol=1e-12)
    if name.startswith("rung -1 "):
        assert np.allclose(m, 1.0, rtol=1e-12)
