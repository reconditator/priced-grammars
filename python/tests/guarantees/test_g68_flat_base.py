"""G68 -- the flat base.

Guarantee G68 (quoted):

    "The flat base: the counting series is the least solution of its fixed-point system and is finite below the
    singular point; there the flat law — the rows that make every derivation of a size equally likely — is proper,
    strictly positive and subcritical, hence a share vector at every charge with closed-form shares at the unit
    charge; its derivation law is uniform within every size; its expected size is continuous and, where the start has
    derivations of two different sizes, strictly increasing in the parameter, so the parameter matching the unit
    base's expected size is unique, and the parameter rule below supplies it; where every derivation has one size,
    every parameter gives the same law; it is the exact import of the weighted grammar with one weight on every
    production, admitted below the singular point and refused at it (critical there, or no law at all) — the
    community's Boltzmann law; the parameter rule is total: the unit base's expected size is always reached below the
    singular point."

Chapters 1 and 2: I.D18 (series, singular point, flat law, parameter rule), I.29 (a)-(e), I.30.

Oracles (mine, `l1oracle`): the series as the least solution by Newton from zero (monotone, with a spectral-radius
check that the root found is the least one) and, on `S -> S S | a`, by the closed form (1 - sqrt(1 - 4x^2))/(2x);
the counting sequence by a polynomial recursion on exact integers; the singular point by solving the critical system
C = x Phi(C), det(I - x Phi'(C)) = 0 (closed forms 1/2, 1/3, 1 where they exist); the flat rows ℙ_x(p|R) from my own
series; the expected size l = x C'/C by a central difference of my own series and, at a small parameter, by the
counting sequence sum; the unit base's expected size from my own fixed point; the derivations of a size by explicit
enumeration, their probabilities as products of the library's pricing output.

"The parameter rule is total" (I.30(b): at the unit charge's flat law the expected size tends to infinity at the
singular point, so the cap of I.D18 is never engaged and x_U lies strictly below it): `test_parameter_rule` reaches
the unit base's expected size strictly below my own singular point on every shape of the battery, and
`test_expected_size_unbounded_at_a_finite_singular_point` shows the divergence. (The library's names
`flat.expected_size`, `unit_expected_size` are the flat module's; they read the expected size.)

Not tested: the community reading "weighted grammar with one weight" beyond its formula (probabilities x^|t|/Z by
enumeration); G68 has no clause beyond what is below. The quoted "closed-form shares at the unit charge" is
tested against the formula of I.29(b) with l from the counting sequence.
"""

import math

import l1oracle as L
import numpy as np
import oracle as O
import pytest
import scipy.optimize as so

import scfg
from grammars import BATTERY, acyclic, branching, right_linear, ternary
from scfg import flat
from scfg.bases import FlatBase, UnitBase

NAMES = [f.__name__ for f in BATTERY]
INFINITE = [f for f in BATTERY if not flat.has_finite_derivations(f())]
LINEAR_RHO_ONE = {"right_linear", "left_linear", "middle_linear", "mutual_linear", "unit_chain"}

_RHO = {}


def rho_true(make):
    """My own singular point: 1 for the linear grammars (C = x/(1-x)-type), the critical system elsewhere."""
    name = make.__name__
    if name not in _RHO:
        g = make()
        if flat.has_finite_derivations(g):
            _RHO[name] = math.inf
        elif name in LINEAR_RHO_ONE:
            _RHO[name] = 1.0
        else:
            _RHO[name] = L.critical_point(g, flat.singular_point(g))
    return _RHO[name]


def mid_param(make, frac=0.5):
    r = rho_true(make)
    return frac * r if math.isfinite(r) else 0.35


# ------------------------------------------------------------------------------- the series (I.D18, I.29(a))
@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_series_is_the_least_fixed_point(make):
    """C(x) from the library = my iteration from zero (least solution), and it solves C = x Phi(C)."""
    g = make()
    x = mid_param(make)
    C = np.asarray(flat.counting_series(g, x), dtype=float)
    mine = L.series_by_newton(g, x)
    assert mine is not None
    assert O.rel(C, mine) < 1e-9
    F, J = L._phi_and_jac(g, C, x)
    assert O.rel(F, C) < 1e-9
    assert O.rho(J) < 1.0  # the least solution is the one with spectral radius below one


def test_series_least_root_closed_form():
    """On S -> S S | a, C = x(1 + C^2) has two roots; the series is the smaller (1 - sqrt(1-4x^2))/(2x)."""
    g = branching()
    for x in (0.1, 0.3, 0.45, 0.49):
        C = float(flat.counting_series(g, x)[0])
        assert pytest.approx((1 - math.sqrt(1 - 4 * x * x)) / (2 * x), rel=1e-9) == C
        assert C < 1.0 + 1e-9  # the other root is above one


@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_series_is_the_counting_sequence_generating_function(make):
    """𝒞_s(x) = sum_n d_n x^n at x = half the singular point (counting sequence by exact integer recursion)."""
    g = make()
    x = mid_param(make)
    H = 160
    d, _ = L.counting_sequence_dp(g, H)
    C = float(flat.counting_series(g, x)[g.start_index])
    partial = sum(float(d[n]) * x**n for n in range(H + 1))
    assert partial == pytest.approx(C, rel=1e-8)


def test_series_matches_closed_forms_on_the_acyclic_grammar():
    """acyclic: C_A = 2x, C_B = 3x, C_S = x(C_A C_B + 1) = x(6x^2 + 1), a polynomial: finite at every x."""
    g = acyclic()
    for x in (0.2, 1.0, 5.0):  # no singular point: any positive x
        C = dict(zip(g.rules, np.asarray(flat.counting_series(g, x), dtype=float)))
        assert C["A"] == pytest.approx(2 * x, rel=1e-12)
        assert C["B"] == pytest.approx(3 * x, rel=1e-12)
        assert C["S"] == pytest.approx(x * (6 * x * x + 1), rel=1e-12)


# --------------------------------------------------------------------------------- singular point (I.29(a), I.30)
@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_singular_point(make):
    """x_G from the library = my critical system (or 1 for linear grammars; infinite exactly when Der(s) is finite)."""
    g = make()
    r = flat.singular_point(g)
    t = rho_true(make)
    if not math.isfinite(t):
        assert math.isinf(r)
        assert flat.has_finite_derivations(g)
        return
    assert not flat.has_finite_derivations(g)
    assert r <= t * (1 + 1e-9)  # never beyond the true point
    assert r == pytest.approx(t, rel=1e-4)


def test_singular_point_closed_forms():
    assert flat.singular_point(branching()) == pytest.approx(0.5, rel=1e-6)
    assert flat.singular_point(ternary()) == pytest.approx(1 / 3, rel=1e-4)  # C = x(2 + C^3): critical at C = 1
    assert flat.singular_point(right_linear()) == pytest.approx(1.0, rel=1e-6)  # C = x/(1-x)


@pytest.mark.parametrize("make", INFINITE, ids=[f.__name__ for f in INFINITE])
def test_finite_below_and_refused_at_and_above(make):
    """I.29(a): 𝒞_R(x) < inf for x < rho and C_s = inf above; the library refuses at and above rho (I.30)."""
    g = make()
    rho = rho_true(make)
    C = np.asarray(flat.counting_series(g, rho * 0.999), dtype=float)
    assert np.all(np.isfinite(C)) and np.all(C > 0)
    for x in (rho * (1 + 1e-3), rho * 1.5, 2 * rho):
        assert L.series_by_newton(g, x) is None  # mine finds no least solution either
        with pytest.raises(scfg.Refused):
            flat.counting_series(g, x)
        with pytest.raises(scfg.Refused):
            flat.flat_law(g, x)


@pytest.mark.parametrize("make", [branching, ternary], ids=["branching", "ternary"])
def test_refused_at_the_singular_point_itself(make):
    """At x = x_G exactly (here a dyadic / rational closed form) the series is critical: refused (I.30)."""
    g = make()
    rho = {"branching": 0.5, "ternary": 1 / 3}[make.__name__]
    with pytest.raises(scfg.Refused):
        flat.flat_law(g, rho)


# ------------------------------------------------------------------------ the flat law is chart-defined (I.29(b))
@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_flat_rows_are_the_formula_proper_positive_subcritical(make):
    g = make()
    x = mid_param(make, 0.6)
    rows = np.asarray(flat.flat_rows(g, x), dtype=float)
    assert O.rel(rows, L.flat_rows_own(g, x)) < 1e-9
    per_rule = np.bincount(g.prod_rule, rows, minlength=len(g.n))
    assert np.allclose(per_rule, 1.0, atol=1e-10)  # proper
    assert np.all(rows > 0)  # strictly positive
    assert O.rho(O.mean_matrix(g, rows)) < 1.0  # subcritical


@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
@pytest.mark.parametrize("seed", range(2))
def test_share_vector_at_every_charge(make, seed):
    """The flat law is the pricing of G at exactly one share vector at every charge: at a random positive charge,
    the library's flat_law prices back to the flat rows, and its shares are those the chart reads off (my formula)."""
    g = make()
    x = mid_param(make, 0.6)
    rows = L.flat_rows_own(g, x)
    rng = np.random.default_rng(seed)
    gamma = O.random_charge(g, rng, 1e-2, 1e2)
    p = flat.flat_law(g, x, charge=gamma)
    assert O.rel(L.prob_dict(p), rows) < 1e-7
    m = O.read_off(g, gamma, rows)
    assert O.rel(p.shares.array, m) < 1e-6
    assert np.allclose(np.bincount(g.prod_rule, p.shares.array, minlength=len(g.n)), g.n, rtol=1e-9)
    # and the pricing of those shares through MY fixed point gives the rows back
    gbar = O.solve_fixed_point(g, gamma, m)
    P, _ = O.output(g, gamma, m, gbar)
    assert O.rel(P, rows) < 1e-8


@pytest.mark.parametrize("make", [branching, ternary, right_linear], ids=["branching", "ternary", "right_linear"])
def test_closed_form_shares_at_the_unit_charge(make):
    """I.29(b): m_p = n_R ℙ_x(p|R) (1 + sum_S c_p(S) l_S(x)) / l_R(x), l from the counting sequence sums (independent of the
    library's series)."""
    g = make()
    x = 0.2
    H = 220
    _, T = L.counting_sequence_dp(g, H)
    ell = {}
    for r in g.rules:
        den = sum(float(T[r][n]) * x**n for n in range(1, H + 1))
        num = sum(n * float(T[r][n]) * x**n for n in range(1, H + 1))
        ell[r] = num / den
    rows = L.flat_rows_own(g, x)
    kids = L.child_rules(g)
    m = np.array(
        [g.n[g.prod_rule[i]] * rows[i] * (1 + sum(ell[S] for S in kids[i])) / ell[p.rule] for i, p in enumerate(g.productions)]
    )
    p = flat.flat_law(g, x, charge=np.ones(len(g.productions)))
    assert O.rel(p.shares.array, m) < 1e-8


# ----------------------------------------------------------------------------- uniform within every size (I.29(c))
@pytest.mark.parametrize("make", [acyclic, branching, ternary, right_linear], ids=["acyclic", "branching", "ternary", "right_linear"])
@pytest.mark.parametrize("fracx", [0.3, 0.8])
def test_uniform_within_every_size(make, fracx):
    """ℙ_x(t) = x^|t| / 𝒞_s(x) for every derivation by explicit enumeration up to size 9 (hence the law of a given
    size is uniform, at every parameter), and P(|t| = n) = d_n x^n / 𝒞_s(x)."""
    g = make()
    x = mid_param(make, fracx)
    p = flat.flat_law(g, x)
    rows = L.prob_dict(p)
    Cs = float(L.series_by_newton(g, x)[g.start_index])
    B = L.Brute(g)
    for n in range(1, 10):
        ders = B.at_size(n)
        probs = np.array([L.p_derivation(g, s, rows) for s in ders])
        if len(ders):
            assert np.allclose(probs, x**n / Cs, rtol=1e-8)
            assert probs.sum() == pytest.approx(len(ders) * x**n / Cs, rel=1e-8)


def test_conditional_uniformity_from_every_rule():
    """From every rule R (not only the start) the flat law is uniform within every size (I.29(c)): mutual grammar."""
    from grammars import mutual

    g = mutual()
    x = 0.3
    p = flat.flat_law(g, x)
    rows = L.prob_dict(p)
    B = L.Brute(g)
    C = L.series_by_newton(g, x)
    for R in g.rules:
        i = list(g.rules).index(R)
        for n in range(1, 8):
            ders = B.der(R, n)
            if ders:
                probs = [L.p_derivation(g, s, rows) for s in ders]
                assert np.allclose(probs, x**n / C[i], rtol=1e-8)


# ------------------------------------------------------------------ expected size, the parameter rule (I.29(d))
@pytest.mark.parametrize("make", [acyclic, branching, ternary, right_linear], ids=["acyclic", "branching", "ternary", "right_linear"])
def test_expected_size_matches_derivative_and_counting_sequence(make):
    g = make()
    x = mid_param(make, 0.5)
    lib = np.asarray(flat.expected_size(g, x), dtype=float)
    mine = L.expected_size_from_series(g, x)
    assert O.rel(lib, mine) < 1e-6
    H = 200
    d, _ = L.counting_sequence_dp(g, H)
    Cs = sum(float(d[n]) * x**n for n in range(H + 1))
    ell = sum(n * float(d[n]) * x**n for n in range(H + 1)) / Cs
    assert float(lib[g.start_index]) == pytest.approx(ell, rel=1e-8)


@pytest.mark.parametrize("make", [acyclic, branching, ternary, right_linear], ids=["acyclic", "branching", "ternary", "right_linear"])
def test_expected_size_continuous_increasing_with_limit(make):
    g = make()
    r = rho_true(make)
    top = 0.95 * r if math.isfinite(r) else 3.0
    xs = np.geomspace(1e-4, top, 14)
    ell = np.array([float(flat.expected_size(g, x)[g.start_index]) for x in xs])
    assert np.all(np.diff(ell) > 0)  # strictly increasing (the grammar has several sizes)
    assert ell[0] == pytest.approx(1.0, abs=1e-2)  # -> min L = 1 as x -> 0
    for x in (xs[3], xs[8]):  # continuity: a 1e-6 relative move changes l by little
        a = float(flat.expected_size(g, x)[g.start_index])
        b = float(flat.expected_size(g, x * (1 + 1e-6))[g.start_index])
        assert abs(b - a) < 1e-3 * max(1.0, a)
        assert b > a


def test_expected_size_unbounded_at_a_finite_singular_point():
    """I.30(b): l(x) -> infinity as x -> rho (so the cap of the parameter rule is never engaged)."""
    g = branching()
    ells = [float(flat.expected_size(g, 0.5 * (1 - 10.0**-k))[0]) for k in (2, 4, 6)]
    assert ells[0] < ells[1] < ells[2]
    assert ells[2] > 500


@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_parameter_rule(make):
    """x_U is the unique x with l_s(x) = l_U (the unit base's expected size, my own fixed point), x_U < rho."""
    g = make()
    lU = L.unit_expected_size(g)
    assert flat.unit_expected_size(g) == pytest.approx(lU, rel=1e-9)
    xU = flat.unit_parameter(g)
    def ell(x):
        return float(L.expected_size_from_series(g, x)[g.start_index])
    rho = rho_true(make)
    assert xU < rho
    assert ell(xU) == pytest.approx(lU, rel=1e-5)
    # uniqueness: l is strictly increasing, so it straddles l_U on either side of x_U
    assert ell(xU * 0.97) < lU < ell(min(xU * 1.03, 0.5 * (xU + rho) if math.isfinite(rho) else xU * 1.03))
    # my own root (Brent on my l) agrees
    hi = 0.999 * rho if math.isfinite(rho) else 50.0
    if ell(hi) > lU:
        mine = so.brentq(lambda x: ell(x) - lU, 1e-9, hi, xtol=1e-13, rtol=1e-12)
        assert xU == pytest.approx(mine, rel=1e-5)


def test_parameter_rule_one_size_only():
    """x_U := 1 when every derivation from s has one size; every x then gives the same law."""
    g = scfg.Grammar.from_text('S -> "a" "b"')
    assert flat.unit_parameter(g) == 1.0
    assert flat.has_finite_derivations(g)
    assert np.allclose(flat.flat_rows(g, 0.3), flat.flat_rows(g, 2.0))


def test_parameter_rule_finite_grammar_below_max_size():
    """I.29(d): Der(s) finite -> x_U with l(x_U) = l_U < max L (= 3 on the acyclic grammar)."""
    g = acyclic()
    lU = L.unit_expected_size(g)
    assert 1 < lU < 3
    xU = flat.unit_parameter(g)
    assert float(L.expected_size_from_series(g, xU)[0]) == pytest.approx(lU, rel=1e-6)


# -------------------------------------------------------------------------------------------- the flat base
@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_flat_base_is_the_flat_law_at_xU_and_matches_unit_expected_size(make):
    """FlatBase().build(g) prices at the unit charge to the flat rows at x_U (x_U from MY parameter rule), and its
    expected size (my linear solve) is the unit base's."""
    g = make()
    base = FlatBase().build(g)
    lU = L.unit_expected_size(g)
    def ell(x):
        return float(L.expected_size_from_series(g, x)[g.start_index])
    rho = rho_true(make)
    hi = 0.999 * rho if math.isfinite(rho) else 50.0
    xU = so.brentq(lambda x: ell(x) - lU, 1e-9, hi, xtol=1e-13, rtol=1e-12) if ell(hi) > lU else flat.unit_parameter(g)
    assert O.rel(L.prob_dict(base), L.flat_rows_own(g, xU)) < 1e-4
    gbar_unit = O.expected_charge_of_law(g, np.ones(len(g.productions)), L.prob_dict(base))
    assert gbar_unit is not None
    assert float(gbar_unit[g.start_index]) == pytest.approx(lU, rel=1e-5)


def test_flat_base_charge_shares_and_default_base():
    g = branching()
    base = FlatBase().build(g)
    assert np.allclose(base.charge.array, 1.0)  # priced at the unit charge
    assert O.rel(L.prob_dict(base), L.prob_dict(g.flat_base())) < 1e-12  # the program's default base
    assert O.rel(L.prob_dict(base), L.prob_dict(FlatBase(x=flat.unit_parameter(g)).build(g))) < 1e-9
    low = FlatBase(x=0.3).build(g)
    assert O.rel(L.prob_dict(low), L.flat_rows_own(g, 0.3)) < 1e-8
    unit = UnitBase().build(g)  # available by name: equal shares at the unit charge
    assert np.allclose(unit.shares.array, 1.0) and np.allclose(unit.charge.array, 1.0)
    gbar_unit = O.expected_charge_of_law(g, np.ones(2), L.prob_dict(unit))
    assert float(gbar_unit[0]) == pytest.approx(L.unit_expected_size(g), rel=1e-9)


def test_flat_base_refused_at_or_above_the_singular_point():
    g = branching()
    with pytest.raises(scfg.Refused):
        FlatBase(x=0.5).build(g)
    with pytest.raises(scfg.Refused):
        FlatBase(x=0.7).build(g)


# ---------------------------------------------------------------------------------- exact import (I.29(e), I.30)
@pytest.mark.parametrize("make", [acyclic, branching, ternary], ids=["acyclic", "branching", "ternary"])
def test_exact_import_of_the_weighted_grammar(make):
    """Importing the flat rows reads back the flat share vector: the flat law IS the weighted grammar with weight x
    on every production normalised by 𝒞_s(x) (P(t) = x^|t|/C_s checked above by enumeration)."""
    g = make()
    x = mid_param(make, 0.7)
    rows = L.flat_rows_own(g, x)
    law = {r: [float(rows[i]) for i in np.flatnonzero(g.prod_rule == k)] for k, r in enumerate(g.rules)}
    q = g.import_probabilities(law)
    ref = flat.flat_law(g, x)
    assert O.rel(L.prob_dict(q), rows) < 1e-8
    assert O.rel(q.shares.array, ref.shares.array) < 1e-6


def test_import_at_the_singular_point_is_refused():
    """I.29(e)/I.30: at x = x_G the flat law is critical (rows (1/2,1/2) on S -> S S | a): IMPORT refuses it."""
    g = branching()
    with pytest.raises(scfg.Refused):
        g.import_probabilities({"S": [0.5, 0.5]})
    with pytest.raises(scfg.Refused):
        g.import_probabilities({"S": [0.6, 0.4]})  # supercritical: no law at all


def test_size_tilt_of_a_flat_law_is_the_flat_law_at_the_product():
    """I.29(e): the size tilt of ℙ_x by y is P_{xy}. Z_s(y) = sum_n p_n y^n = 𝒞_s(xy)/𝒞_s(x); ℙ_x(t) y^|t| / Z = P_{xy}(t)
    on every derivation up to size 9; at xy >= rho there is no such law (the radius of convergence is refused)."""
    g = ternary()
    x, y = 0.15, 1.6  # xy = 0.24 < 1/3
    p = flat.flat_law(g, x)
    q = flat.flat_law(g, x * y)
    rp, rq = L.prob_dict(p), L.prob_dict(q)
    Cx = L.series_by_newton(g, x)[0]
    Cxy = L.series_by_newton(g, x * y)[0]
    Z = Cxy / Cx
    B = L.Brute(g)
    for n in range(1, 10):
        for s in B.at_size(n):
            assert L.p_derivation(g, s, rp) * y**n / Z == pytest.approx(L.p_derivation(g, s, rq), rel=1e-8)
    with pytest.raises(scfg.Refused):
        flat.flat_law(g, 1 / 3 * 1.02)


def test_size_tilt_is_chart_defined_below_the_radius_and_refused_at_it():
    """I.37: (a) "the tilt P_x is a proper, strictly positive, subcritical context-free law on G with the rows of I.D18
    — the pricing of G at exactly one share vector at every charge"; (c) "for x > x_P there is no such law … no share
    vector at any charge prices to it"; (d) "the size tilt at x of the flat law at x_U (the flat base) is the flat law
    at x_U x, for x_U x < x_G". `scfg.moves.laws.size_tilt` against MY rows (my least series at the weights x·P(p|R)),
    on S -> S S | a at the unit base, whose radius of convergence is x_P = 1/(2 sqrt(P(SS) P(a))) in closed form."""
    from scfg.moves.laws import size_tilt

    g = branching()
    for charge in (None, scfg.StepCharge()):
        p = g.unit_base() if charge is None else g.import_probabilities(
            {"S": L.prob_dict(g.unit_base()).tolist()}, charge=charge)
        rows = L.prob_dict(p)
        radius = 1 / (2 * math.sqrt(rows[0] * rows[1]))
        for x in (0.3, 1.0, 1.2, 0.99 * radius):
            t = size_tilt(p, x)
            assert np.allclose(L.prob_dict(t), L.size_tilt_rows(g, rows, x), rtol=1e-9, atol=0)
            assert t.spectral_radius() < 1 and np.all(L.prob_dict(t) > 0)
            assert t.charge.array == pytest.approx(p.charge.array)
        for x in (1.01 * radius, 2 * radius):
            with pytest.raises(scfg.Refused, match="radius of convergence"):
                size_tilt(p, x)
    with pytest.raises(scfg.InvalidArgument):
        size_tilt(g.unit_base(), 0.0)
    # (d): the tilt of the flat base by y is the flat law at x_U y
    h = ternary()
    xu = flat.unit_parameter(h)
    for y in (0.5, 0.9, 1.05):
        if xu * y < rho_true(ternary):
            assert np.allclose(L.prob_dict(size_tilt(h.flat_base(), y)), L.flat_rows_own(h, xu * y), rtol=1e-8)


@pytest.mark.parametrize("make", [acyclic, ternary], ids=["acyclic", "ternary"])
def test_is_flat(make):
    """is_flat accepts the flat law at any parameter and rejects a generic subcritical law. (Grammars with one
    derivation per size or whose every law depends on size only, e.g. S -> S S | a, have every law flat.)"""
    g = make()
    for fr in (0.2, 0.7):
        assert flat.is_flat(g, L.flat_rows_own(g, mid_param(make, fr)))
    P = O.random_subcritical_law(g, np.random.default_rng(3))
    assert P is not None
    assert not flat.is_flat(g, P)


def test_every_law_is_flat_when_size_alone_decides_it():
    """S -> S S | a: P(t) = (q(1-q))^k (1-q) depends on |t| alone, so is_flat holds for every row (q, 1-q)."""
    g = branching()
    assert flat.is_flat(g, np.array([0.3, 0.7]))
