"""G15 -- the pressure of a critical law; the size tilt adds a linear term to the pressure; a supercritical law and its
conditioned law share every pressure object.

Guarantee G15 (quoted):

    "The number of distinct derivations among the first `N` draws of a priced grammar grows with the discovery
    exponent (the root of the pressure of the counting sequence),
    with no hypothesis beyond admissibility"

    "The same objects are read at proper laws (II.59): at a strictly positive critical law the pressure vanishes at order
    one, the discovery exponent is one and the pressure is at least a positive multiple of `1 − β` on `[0, 1]`, so the
    left tangent intercept `h_−` is positive; the size tilt of a strictly positive law at `x` below its radius of
    convergence, or at the radius where the size series is finite there, adds `β ln x` to the pressure and keeps `h_−`; a
    safe law with infinitely many derivations whose size series is finite at its radius has `h_−` positive, … where that
    series is infinite at the radius `h_−` can be zero (a stated witness, every component linear); and a law that finishes
    with probability strictly between zero and one has the pressure, discovery exponent and tangent intercepts of its law
    conditioned on finishing."

Chapter 9: II.59 (the objects of II.D8 read at proper laws): (a) a strictly positive critical law has `𝒫_Q(1) = 0`,
`β*_Q = 1`, `𝒫_Q(β) ≥ c(1 − β)` on `[0, 1]` with `c > 0`, so `h_−(Q) > 0`; (b) the size tilt `P^{(x)}` of a law adds
`β ln x`: per size `S^{P^{(x)}}_n(β) = S^P_n(β) x^{βn}/(Z^x_s)^β`, so `𝒫_{P^{(x)}}(β) = 𝒫_P(β) + β ln x` and `h_−` is
unchanged; `𝒫_P(1) = −ln x_P`, and at the radius the tilt's pressure is `𝒫_P(β) − β𝒫_P(1)`; (c)(i) a safe law whose tilt
at the radius has a law (`Z^{x_P}_s < ∞`) has `h_− > 0`; (c)(ii) W-II.20: `Z^{x_P}_s = ∞`, every cyclic component
linear, `h(1) = h_− = 0`; (d) a supercritical law: `S^{Q,s}_n(β) = q_s^β S^{Q_fin,s}_n(β)` at every size and order, so the
same pressure, discovery exponent and non-degeneracy. Lean: `PricedGrammars.Book.ChapterII.pressure_of_realRadius_eq_one`,
`PricedGrammars.Book.ChapterII.pressure_and_leftTangentIntercept_sizeTiltRows`,
`PricedGrammars.Book.ChapterII.realPressure_one_and_pressure_sizeTiltRows_wall`,
`PricedGrammars.Book.ChapterII.leftTangentIntercept_pos_of_sizeTransform_wall_ne_top`,
`PricedGrammars.Book.ChapterII.witness_tiedBranchGrammar_leftTangentIntercept_eq_zero`,
`PricedGrammars.Book.ChapterII.strataSum_and_pressure_extinctionDualRows`. Public entries read: the pressure as the
abscissa of the stratum series at a law's logarithms (`scfg.measure.counting_sequence.abscissa_bracket`, the reading
`pressure` makes at a pricing output, here at any proper law), the strata in logs (`scfg.counting.SizeStrata`), the
size tilt (`scfg.size_tilted.tilted_rows`, `radius_bracket`), the conditioned law (`scfg.finishing.conditioned_law`).

The pressure is a limit: (a) is checked by its certified bracket and, in finite form, by the rate `n^{-1} ln S_n(1)`
(within `3 ln n / n` of zero at `n = 600` at a critical law, against at most `−0.01` at a subcritical one); `h_− > 0` by
convexity from one certified right chord (`𝒫′_−(1) ≤ 𝒫′_+(1) ≤ (𝒫(1 + h) − 𝒫(1))/h < 0`); `h_− = 0` by the two chords of
width `h` agreeing. The per-size identities of (b) and (d) are exact and checked size by size to `n = 40`, against my
own `Z^x_s`, `q_s` and `Q_fin` (fixed-point iterations from zero). Critical and supercritical laws: random strictly
positive rows with the stays of every cyclic component scaled by one factor, bisected to the radius (one exists on
every branching shape of the battery; a linear or acyclic shape has none, its stays summing below one per row); safe
laws: pricing outputs at four charges through `charge.resolve` (unit, step, Diversity, random) and random shares.
NOT CHECKED: II.59(c)(i) on a shape mixing linear and branching cyclic components (no public reader of `Z^{x_P}_s < ∞`; the sufficient case, every cyclic component branching, is run) and its bound `β* ≥ h_−/(h_− + r)` (II.20(b)'s, in `test_g15_components.py`).
"""

import math

import numpy as np
import oracle as O
import pytest
from witnesses import W_II_20

import scfg
from scfg import finishing, size_tilted, systems
from scfg.counting import SizeStrata
from scfg.measure import counting_sequence as cs

N_RATE, N_EXACT = 600, 40
ORDERS = (0.0, 0.5, 1.0, 2.0)
PRESSURE_ORDERS = (0.95, 1.0, 2.0)  # the first two give the chord of width 0.05 at one
CHARGES = ("unit", "step", "diversity", "random")


# my own laws and fixed points (as in test_g61_move_to_target.py; a test module is not imported from another)
def stays(g):
    """Productions referencing a rule of their own cyclic component."""
    comp = np.full(len(g.n), -1)
    for k, (c, kind) in enumerate(O.components(g)):
        if kind != "acyclic":
            comp[c] = k
    out = np.zeros(len(g.productions), dtype=bool)
    for p in range(len(g.productions)):
        R = g.prod_rule[p]
        out[p] = comp[R] >= 0 and bool(np.any(g.C[p][comp == comp[R]] > 0))
    return out


def law_at_radius(g, rng, radius, floor=0.05):
    """A strictly positive proper law with `ρ(M_Q) = radius`: random rows with the stays scaled by one factor,
    bisected (None when no factor reaches it: no branching component)."""
    base = np.maximum(rng.dirichlet(np.ones(len(g.productions))), floor)
    st = stays(g)

    def law(t):
        w = base * np.where(st, t, 1.0)
        return w / np.bincount(g.prod_rule, w)[g.prod_rule]

    lo, hi = 1e-8, 1e8
    if not O.rho(O.mean_matrix(g, law(lo))) < radius < O.rho(O.mean_matrix(g, law(hi))):
        return None
    for _ in range(300):
        mid = math.sqrt(lo * hi)
        lo, hi = (mid, hi) if O.rho(O.mean_matrix(g, law(mid))) < radius else (lo, mid)
    return law(math.sqrt(lo * hi))


def finishing_mine(g, Q):
    """My own `q` (least fixed point of `q_R = Σ_p Q(p|R) Π_S q_S^{c_p(S)}`, iterated from 0) and `Q_fin`."""
    q = np.zeros(len(g.n))
    for _ in range(200000):
        new = np.bincount(g.prod_rule, Q * np.prod(np.where(g.C > 0, q[None, :] ** g.C, 1.0), axis=1),
                          minlength=len(g.n))
        if np.max(np.abs(new - q)) < 1e-16:
            q = new
            break
        q = new
    Qf = Q * np.prod(np.where(g.C > 0, q[None, :] ** g.C, 1.0), axis=1) / q[g.prod_rule]
    return q, Qf


def Z_mine(g, Q, x):
    """My own least solution of `Z_R = Σ_p x Q(p|R) Π_S Z_S^{c_p(S)}` (iteration from 0, then Newton polish)."""
    Z = np.zeros(len(g.n))
    for _ in range(100000):
        new = np.bincount(g.prod_rule, x * Q * np.prod(np.where(g.C > 0, Z[None, :] ** g.C, 1.0), axis=1),
                          minlength=len(g.n))
        if np.max(np.abs(new - Z) / np.maximum(new, 1e-300)) < 1e-15:
            return new
        Z = new
    return Z


def bracket(g, log_rows, beta):
    """The certified bracket of the node-graded pressure `𝒫(β)` of a law (its logarithms) from the start."""
    b = cs.abscissa_bracket(g, beta * log_rows, np.ones(len(g.productions)), g.start_index)
    assert b.lo_certified and b.hi_certified
    return float(b.lo), float(b.hi)


def pressure(g, log_rows, beta):
    lo, hi = bracket(g, log_rows, beta)
    return 0.5 * (lo + hi)


def log_strata(g, log_rows, beta, horizon):
    """`ln S^s_n(β)` for `n = 0, …, horizon` (`-inf` where no derivation has that size)."""
    lc = beta * log_rows
    return SizeStrata(g, np.exp(lc), exact=False, horizon=horizon, log_coefficient=lc).table(g.start)


def cyclic(g):
    return any(kind != "acyclic" for _, kind in O.components(g))


def all_branching(g):
    return all(kind in ("acyclic", "branching") for _, kind in O.components(g)) and cyclic(g)


def safe_law(g, cname, rng):
    spec = {"unit": scfg.UnitCharge(), "step": None, "diversity": scfg.DiversityCharge(),
            "random": O.random_charge(g, rng, 1e-2, 1e2)}[cname]
    return g.price(charge=spec, shares=O.random_shares(g, rng, 0.8)).probabilities.array


def critical_or_skip(g, seed):
    Q = law_at_radius(g, np.random.default_rng(seed), 1.0)
    if Q is None:
        assert not any(kind == "branching" for _, kind in O.components(g))
        pytest.skip("no strictly positive critical law: no branching component (every stay row sums below one)")
    assert O.rho(O.mean_matrix(g, Q)) == pytest.approx(1.0, abs=1e-12)
    return Q


# ------------------------------------------------------------------------------------------------ (a)
def test_a_critical_law_has_pressure_zero_at_one_and_discovery_exponent_one(grammar):
    """II.59(a): `𝒫_Q(1) = 0` (certified bracket, and the rate of `n^{-1} ln S_n(1)`), and `β*_Q = 1`: the powered sum
    `Y_β(s)` is infinite at `β = 0.98` and finite at `β = 1.02`."""
    g = grammar
    Q = critical_or_skip(g, 5900)
    lq = np.log(Q)
    lo, hi = bracket(g, lq, 1.0)
    assert lo <= 0.0 <= hi and hi - lo < 1e-9
    window = log_strata(g, lq, 1.0, N_RATE)[N_RATE - 12:]
    rate = np.max(window[np.isfinite(window)]) / N_RATE                   # lim sup along the last sizes (periods ≤ 12)
    assert -3 * math.log(N_RATE) / N_RATE <= rate <= 1e-12
    s = g.start_index
    assert np.isposinf(systems.log_least_solution(g, 0.98 * lq)[s])
    assert np.isfinite(systems.log_least_solution(g, 1.02 * lq)[s])


def test_a_critical_law_has_pressure_above_a_line_and_a_positive_left_intercept(grammar):
    """II.59(a): `𝒫_Q(β)/(1 − β)` is positive and nonincreasing on `[0, 1)` (convexity with `𝒫(1) = 0`), so the line
    `c(1 − β)` with `c` its value at `β = 0.99` lies below `𝒫` on the grid; `h_− = −𝒫′_−(1) ≥ −(𝒫(1.02) − 𝒫(1))/0.02 > 0`."""
    g = grammar
    Q = critical_or_skip(g, 5910)
    lq = np.log(Q)
    grid = (0.0, 0.25, 0.5, 0.75, 0.9, 0.99)
    ratio = np.array([pressure(g, lq, b) / (1 - b) for b in grid])
    assert np.all(ratio > 0)
    assert np.all(np.diff(ratio) <= 1e-9)
    c = ratio[-1]
    assert all(pressure(g, lq, b) >= c * (1 - b) - 1e-9 for b in grid)
    p1_lo, _ = bracket(g, lq, 1.0)
    _, p_right_hi = bracket(g, lq, 1.02)
    h_minus_lower = -(p_right_hi - p1_lo) / 0.02
    assert h_minus_lower > 1e-3


# ------------------------------------------------------------------------------------------------ (b)
def _tilt_points(support):
    x_P = size_tilted.radius_bracket(support).lo
    up = 3.0 if math.isinf(x_P) else math.sqrt(x_P) if x_P > 1 else None
    return [0.6] + ([up] if up is not None and up < x_P else [])


@pytest.mark.parametrize("cname", CHARGES)
def test_the_size_tilt_multiplies_each_stratum_and_adds_beta_ln_x_to_the_pressure(grammar, cname):
    """II.59(b): per size, `ln S^{P^{(x)}}_n(β) = ln S^P_n(β) + βn ln x − β ln Z^x_s` (my own Z) for `n ≤ 40`; then
    `𝒫_{P^{(x)}}(β) = 𝒫_P(β) + β ln x`, and the left intercept of the chord of width `h`, the finite form of `h_−`,
    is the same for `P` and the tilt; at a safe `P` from four charges, `x` below and above one."""
    g = grammar
    rng = np.random.default_rng([5920, CHARGES.index(cname)])
    P = safe_law(g, cname, rng)
    lp = np.log(P)
    support = size_tilted.live_support(g, P)
    assert len(support.grammar.productions) == len(g.productions)
    s = g.start_index
    base = None
    for x in _tilt_points(support):
        lt = np.log(size_tilted.tilted_rows(support, x))
        lnZ = math.log(Z_mine(g, P, x)[s])
        n = np.arange(N_EXACT + 1)
        for beta in ORDERS:
            a, b = log_strata(g, lt, beta, N_EXACT), log_strata(g, lp, beta, N_EXACT)
            assert np.array_equal(np.isfinite(a), np.isfinite(b))
            f = np.isfinite(a)
            assert np.max(np.abs(a[f] - (b[f] + beta * n[f] * math.log(x) - beta * lnZ)), initial=0) < 1e-9
        if not cyclic(g):
            assert pressure(g, lt, 1.0) == pressure(g, lp, 1.0) == -math.inf
            continue
        if base is None:
            base = {beta: pressure(g, lp, beta) for beta in PRESSURE_ORDERS}
        tilt = {beta: pressure(g, lt, beta) for beta in PRESSURE_ORDERS}
        for beta in PRESSURE_ORDERS:
            assert tilt[beta] == pytest.approx(base[beta] + beta * math.log(x), abs=1e-8)
        h = 1.0 - PRESSURE_ORDERS[0]
        intercept = [v[1.0] - (v[1.0] - v[1.0 - h]) / h for v in (tilt, base)]
        assert intercept[0] == pytest.approx(intercept[1], abs=1e-7)


@pytest.mark.parametrize("cname", CHARGES)
def test_the_pressure_at_one_is_minus_ln_of_the_radius_and_the_tilt_there_is_critical(grammar, cname):
    """II.59(b): `𝒫_P(1) = −ln x_P`; where every cyclic component is branching (`Z^{x_P}_s < ∞`), the tilt at the radius
    has the pressure `𝒫_P(β) − β𝒫_P(1)`: zero at `β = 1` (read at the certified lower end of `x_P`)."""
    g = grammar
    if not cyclic(g):
        pytest.skip("finitely many derivations: x_P = ∞ and 𝒫 = −∞")
    rng = np.random.default_rng([5930, CHARGES.index(cname)])
    P = safe_law(g, cname, rng)
    lp = np.log(P)
    support = size_tilted.live_support(g, P)
    xb = size_tilted.radius_bracket(support)
    # x_P's bracket is certified to a relative 1e-10 at a linear wall (a pole) and a branching one (a square root)
    assert pressure(g, lp, 1.0) == pytest.approx(-math.log(xb.lo), abs=1e-9)
    if all_branching(g):
        lt = np.log(size_tilted.tilted_rows(support, xb.lo))
        for beta in (0.5, 1.0, 2.0):
            assert pressure(g, lt, beta) == pytest.approx(pressure(g, lp, beta) - beta * pressure(g, lp, 1.0), abs=1e-7)


# ------------------------------------------------------------------------------------------------ (c)
@pytest.mark.parametrize("cname", CHARGES)
def test_a_safe_law_with_a_law_at_its_radius_has_a_positive_left_intercept(grammar, cname):
    """II.59(c)(i): on the shapes whose every cyclic component is branching (`Z^{x_P}_s < ∞`), a safe `P` has
    `h_− > 0`: `h_− ≥ ((1 + h)𝒫(1) − 𝒫(1 + h))/h` (convexity), certified positive at `h = 0.02`."""
    g = grammar
    if not all_branching(g):
        pytest.skip("(c)(i) reads Z^{x_P}_s < ∞: every cyclic component branching")
    rng = np.random.default_rng([5940, CHARGES.index(cname)])
    lp = np.log(safe_law(g, cname, rng))
    h = 0.02
    p1_lo, _ = bracket(g, lp, 1.0)
    _, ph_hi = bracket(g, lp, 1.0 + h)
    assert ((1 + h) * p1_lo - ph_hi) / h > 1e-4


def test_witness_W_II_20_no_law_at_the_radius_and_a_zero_left_intercept():
    """II.59(c)(ii), W-II.20: safe, infinitely many derivations, every cyclic component linear, `x_P = 1/θ_A` with
    `Z^x_s → ∞` as `x ↑ x_P`, and `h(1) = h_− = 0` (both chords equal `ln θ_A`, so `𝒫(1) − 𝒫′_−(1) = 0`)."""
    for ta, tb in ((W_II_20.THETA_A, W_II_20.THETA_B), (0.8, 0.3)):
        p = W_II_20.priced(ta, tb)
        g, P = p.grammar, p.probabilities.array
        assert O.rho(O.mean_matrix(g, P)) < 1
        assert all(kind in ("acyclic", "linear") for _, kind in O.components(g)) and cyclic(g)
        support = size_tilted.live_support(g, P)
        assert size_tilted.radius_bracket(support).lo == pytest.approx(1 / ta, rel=1e-9)  # a linear wall: a pole
        lnZ = [math.log(Z_mine(g, P, (1 - eps) / ta)[g.start_index]) for eps in (1e-2, 1e-4)]
        assert lnZ[1] - lnZ[0] == pytest.approx(math.log(100), abs=0.05)               # a pole: Z ~ 1/ε
        lp = np.log(P)
        h = 0.02
        at = {beta: pressure(g, lp, beta) for beta in (1.0 - h, 1.0, 1.0 + h)}
        left, right = (at[1.0] - at[1.0 - h]) / h, (at[1.0 + h] - at[1.0]) / h
        assert left == pytest.approx(math.log(ta), abs=1e-7) and right == pytest.approx(math.log(ta), abs=1e-7)
        assert at[1.0] - left == pytest.approx(0.0, abs=1e-7)                          # h_− = 𝒫(1) − 𝒫′_−(1) = 0
        assert pressure(g, lp, 0.0) == pytest.approx(math.log(2), abs=1e-9)          # b = ln 2 > 0


# ------------------------------------------------------------------------------------------------ (d)
def test_a_supercritical_law_and_its_conditioned_law_share_every_pressure_object(grammar):
    """II.59(d): at `0 < q_s < 1`, `ln S^Q_n(β) = β ln q_s + ln S^{Q_fin}_n(β)` for `n ≤ 40` (my own q and Q_fin, against
    `finishing.conditioned_law`); the pressures agree at every order read, so do the discovery exponents (`Y_β(s)`
    finite at the same orders) and the chord intercepts."""
    g = grammar
    Q = law_at_radius(g, np.random.default_rng(5950), 1.3)
    if Q is None:
        pytest.skip("no strictly positive supercritical law: no branching component")
    q, Qf = finishing_mine(g, Q)
    s = g.start_index
    assert 0 < q[s] < 1
    assert O.rel(finishing.conditioned_law(g, Q, finishing.failure_probabilities(g, Q)), Qf) < 1e-9
    lq, lf = np.log(Q), np.log(Qf)
    for beta in ORDERS:
        a, b = log_strata(g, lq, beta, N_EXACT), log_strata(g, lf, beta, N_EXACT)
        f = np.isfinite(a)
        assert np.array_equal(f, np.isfinite(b))
        assert np.max(np.abs(a[f] - (beta * math.log(q[s]) + b[f]))) < 1e-9
    values = [{beta: pressure(g, l, beta) for beta in (0.0,) + PRESSURE_ORDERS} for l in (lq, lf)]
    for beta in values[0]:
        assert values[0][beta] == pytest.approx(values[1][beta], abs=1e-8)
    for beta in (0.3, 0.6, 0.9, 1.0, 1.1):
        assert np.isfinite(systems.log_least_solution(g, beta * lq)[s]) == \
            np.isfinite(systems.log_least_solution(g, beta * lf)[s])
    h = 1.0 - PRESSURE_ORDERS[0]
    intercept = [v[1.0] - (v[1.0] - v[1.0 - h]) / h for v in values]
    assert intercept[0] == pytest.approx(intercept[1], abs=1e-7)
