"""G15 -- the discovery exponent and the discovery law of one priced grammar.

Guarantee G15 (quoted):

    "The number of distinct derivations among the first `N` draws of a priced grammar grows with the discovery
    exponent (the root of the pressure of the counting sequence), with no hypothesis beyond admissibility: the growth
    law of the counting sequence holds at every priced grammar, and with it the sequence's regularity, in the form
    Part II defines, at every priced grammar whose counting sequence
    grows (`b > 0` with a cyclic component reachable; where none does, the exponent is zero and
    discovery is polylogarithmic) …"

Chapter 4 (II.17 in Appendix B): II.D8 (beta* = inf{beta: Y_beta(s) < inf}), II.15 (pressure; beta* the root of P in (0,1) when b > 0, else 0),
II.16 (b > 0 iff a reachable cyclic component is not rigid), II.17/II.18 (𝔼 U(N) bounds), II.19 (the counting function
nu(x) = #{tau : P(tau) >= 1/x} has ln nu/ln x -> beta*), II.22 (growth law of the counting sequence: n^{-1} ln S_n -> P).

Oracles (independent): (i) closed forms of the pressure for the single-rule tree grammars (`moracle.kary_pressure`), so
beta* is the root of a one-variable equation; the W-II.23 witness value ln 4/ln(1/(p(1-p))) = 0.742 for A -> A A | eps;
(ii) my own decision "does the powered system Y_beta (II.11(a)) converge from zero?" (`moracle.powered_sums_iter`),
which brackets beta* on every battery shape; (iii) the counting function nu(x) by depth-first enumeration of every
derivation of probability >= 1/x; (iv) seeded Monte Carlo of U(N); (v) the counting sequence series (`moracle.size_strata`).

Checked on every battery shape at random positive charges and share vectors (seeded). Almost-sure limits are not
numerically checkable: the ceiling nu(x) <= x^beta Y_beta and the Monte-Carlo bounds on 𝔼 U(N) are checked
at finite horizons, many instances. The limit ln nu(x)/ln x -> beta* itself is NOT checked: nu is a lattice step
function (all derivations of one size on a tree grammar share one probability) with polylogarithmic prefactors, and
at feasible horizons (x <= 1e5) its log-slope is far from the limit (measured: 0.51 against 0.81). The guarantee's last passage, that the
certificate is tight at every priced grammar, is a limit (V.19(b)): not checked and so not quoted; finite-horizon evidence only (`scfg.measure.stage_certificate` rises toward beta* on
three branching shapes; the closed-form instance is in test_g24). SKIPPED: the counting-sequence regularity statement CR as a set of sizes (only its consequence, the growth law, is tested) and (RV) (a hypothesis).
"""

import math

import moracle as X
import numpy as np
import pytest

from scfg import measure

SEEDS = range(3)


rigid = X.rigid


def kary_discovery_exponent(name, P):
    ones = np.ones(len(P))
    from scipy.optimize import brentq
    def f(b):
        return X.kary_pressure_of(name, P, ones, b)
    if f(0.0) <= 0:
        return 0.0
    return brentq(f, 0.0, 1.0, xtol=1e-14)


@pytest.mark.parametrize("name", ["branching", "epsilon", "ternary", "wide"])
@pytest.mark.parametrize("seed", range(5))
def test_discovery_exponent_closed_form_on_tree_grammars(name, seed):
    """beta* is the root of the closed-form pressure of S -> S^a | leaves, at random charges and shares."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, seed, rho_max=0.95)
    gs = measure.discovery_exponent(I.priced())
    assert gs == pytest.approx(kary_discovery_exponent(name, I.P), abs=1e-8)
    assert 0 < gs < 1
    assert I.priced().discovery_exponent() == pytest.approx(gs, abs=1e-14)


def test_W_II23_witness_value_of_the_discovery_exponent():
    """A -> A A | eps at the unit charge, equal shares: Γ̄ = (1+sqrt5)/2, stay output p = (3-sqrt5)/4,
    beta* = ln 4/ln(1/(p(1-p))) ~ 0.742 (Chapter 4 W-II.23)."""
    import grammars as G
    p = G.epsilon().price()
    q = (3 - math.sqrt(5)) / 4
    assert p.solved_charge["S"] == pytest.approx((1 + math.sqrt(5)) / 2, abs=1e-12)
    assert p.probability("S", 0) == pytest.approx(q, abs=1e-12)
    assert measure.discovery_exponent(p) == pytest.approx(math.log(4) / math.log(1 / (q * (1 - q))), abs=1e-9)
    assert measure.discovery_exponent(p) == pytest.approx(0.742, abs=5e-4)


@pytest.mark.parametrize("seed", SEEDS)
def test_zero_exactly_when_every_reachable_cyclic_component_is_rigid(grammar, seed):
    """II.16(a), (b), II.15(d): b = P(0) > 0 iff some reachable cyclic component is not rigid; then beta* in (0,1);
    otherwise beta* = 0 (acyclic reach: finite counting sequence; rigid cycles: polynomial counting sequence)."""
    g = grammar
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    gs = measure.discovery_exponent(p)
    b = measure.pressure(p, 0.0)
    if not X.cyclic_components(g):
        assert gs == 0.0 and b == -math.inf
    elif rigid(g):
        assert gs == 0.0 and b == pytest.approx(0.0, abs=1e-9)
    else:
        assert b > 1e-6
        assert 0 < gs < 1
        assert measure.pressure(p, gs) == pytest.approx(0.0, abs=1e-7)
        assert measure.pressure(p, min(1.0, gs + 0.05)) < 0 < measure.pressure(p, max(0.0, gs - 0.05))


@pytest.mark.parametrize("seed", SEEDS)
def test_the_exponent_separates_finite_from_infinite_powered_sums(grammar, seed):
    """II.D8: Y_beta(s) < inf for beta > beta*, = inf for beta < beta*. Decided by my own iteration from zero
    at beta = beta* +- 0.03 (a margin keeps the decision away from the critical slowing-down)."""
    g = grammar
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    s = g.start_index
    gs = measure.discovery_exponent(p)
    hi = min(1.0, gs + 0.03)
    Y, status = X.powered_sums_iter(g, I.P, hi, maxit=400000, cap=1e9)
    assert status == "finite" or (hi >= 1.0), (gs, status)
    if gs > 0.04:
        _, status = X.powered_sums_iter(g, I.P, gs - 0.03, maxit=400000, cap=1e9)
        assert status == "diverges", (gs, status)
    # monotone in the start: reading from a rule reachable from s can only lower it
    for r, name in enumerate(g.rules):
        gr = measure.discovery_exponent(p, start=name)
        assert gr >= 0.0
        if r == s:
            assert gr == pytest.approx(gs, abs=1e-12)
        _, st = X.powered_sums_iter(g, I.P, min(1.0, gr + 0.03), maxit=400000, cap=1e9, start=r)
        assert st == "finite" or gr + 0.03 >= 1.0
        if gr > 0.04:
            _, st = X.powered_sums_iter(g, I.P, gr - 0.03, maxit=400000, cap=1e9, start=r)
            assert st == "diverges", (name, gr, st)


def test_exponent_read_from_a_lower_start_is_at_most_the_one_from_above():
    """II.11(d): k_c is read from the start; a start lower in the condensation reaches fewer components."""
    import grammars as G
    g = G.chain()
    I = X.make(g, 0, rho_max=0.9)
    p = I.priced()
    gS, gT, gD = (measure.discovery_exponent(p, start=r) for r in ("S", "T", "D"))
    assert gD == 0.0 and 0 < gT < 1
    assert gS == pytest.approx(max(gT, 0.0), abs=1e-9)        # S is a rigid-looking component over T: the exponent is T's
    assert gS >= gT - 1e-12


# ------------------------------------------------------------------------------------------ the discovery law
LAW = ["branching", "ternary", "epsilon", "mutual", "tangled", "chain", "costs"]


@pytest.mark.parametrize("name", LAW)
def test_counting_function_ceiling_nu_le_x_beta_Y_beta(name):
    """II.18(a): for beta in (beta*, 1) and every x: nu(x) <= x^beta Y_beta(s), nu(x) = #{tau : P(tau) >= 1/x}
    (my depth-first enumeration of every derivation above the threshold)."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 2, rho_max=0.7)
    gs = measure.discovery_exponent(I.priced())
    s = g.start_index
    for frac in (0.25, 0.7, 1.0):
        beta = gs + frac * (1 - gs)
        Yb = measure.powered_sums(I.priced(), beta)[g.rules[s]]
        for x in (3, 30, 300, 3000):
            nu = X.count_above(g, I.P, s, 1.0 / x)
            assert nu <= x**beta * Yb * (1 + 1e-9)


def _U_samples(p, N, B, seed):
    rng = np.random.default_rng(seed)
    return np.array([len(set(p.sample(N, seed=rng))) for _ in range(B)], dtype=float)


@pytest.mark.parametrize("name", ["branching", "epsilon", "ternary", "mutual", "chain"])
def test_expected_distinct_among_N_draws_is_within_the_II18_bounds(name):
    """II.17(b), II.18(a): (1 - e^-1) nu(N) <= 𝔼 U(N) <= N^beta Y_beta(s) for beta in (beta*, 1); 𝔼 U(N) by
    seeded Monte Carlo (400 batches of N = 300 draws), within 5 standard errors of the bounds."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 4, rho_max=0.9)
    p = I.priced()
    gs = measure.discovery_exponent(p)
    N, B = 300, 400
    U = _U_samples(p, N, B, 11)
    se = U.std(ddof=1) / math.sqrt(B)
    nu = X.count_above(g, I.P, g.start_index, 1.0 / N)
    assert U.mean() + 5 * se >= (1 - math.exp(-1)) * nu
    for frac in (0.3, 0.8, 1.0):
        beta = gs + frac * (1 - gs)
        Yb = measure.powered_sums(p, beta)[g.rules[g.start_index]]
        assert U.mean() - 5 * se <= N**beta * Yb
    assert np.all(U <= N) and np.all(U >= 1)


def test_discovery_is_logarithmic_when_the_counting_sequence_is_finite():
    """G15's degenerate arm on the acyclic reach: Der has 7 elements, the exponent is 0 and 𝔼 U(N) -> 7 exactly as
    sum_tau (1 - (1 - P)^N) (II.17(a)), matched by Monte Carlo."""
    import grammars as G
    g = G.acyclic()
    I = X.make(g, 0)
    p = I.priced()
    counts, _ = X.all_derivations(g, 0, 8)
    probs = np.exp(counts @ np.log(I.P))
    assert measure.discovery_exponent(p) == 0.0
    for N in (5, 50, 500):
        exact = float(np.sum(1 - (1 - probs) ** N))
        U = _U_samples(p, N, 300, N)
        assert abs(U.mean() - exact) <= 5 * U.std(ddof=1) / math.sqrt(300) + 1e-9
    assert float(np.sum(1 - (1 - probs) ** 100000)) == pytest.approx(7.0, abs=1e-3)


@pytest.mark.parametrize("name", ["right_linear", "mutual_linear", "unit_chain"])
def test_discovery_is_logarithmic_on_rigid_cycles(name):
    """II.16(b): when every reachable cyclic component is rigid, beta* = 0 and 𝔼 U(N) = O((ln N)^{K}): the expected
    number of distinct derivations among N draws grows far slower than any power: 𝔼 U(N)/N^0.25 decreases between
    N = 100 and N = 6400 (exact sum over the explicit list of derivations of probability >= 1e-9 of the occupancy)."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 0, rho_max=0.6)
    assert measure.discovery_exponent(I.priced()) == 0.0
    counts, _ = X.all_derivations(g, g.start_index, 60 if len(g.n) == 1 else 40, limit=3_000_000)
    probs = np.exp(counts @ np.log(I.P))
    assert 1 - probs.sum() < 1e-6
    def EU(N):
        return float(np.sum(1 - (1 - probs) ** N))
    assert EU(6400) / 6400**0.25 < EU(100) / 100**0.25
    assert EU(6400) < 60 * math.log(6400) ** 2


@pytest.mark.parametrize("seed", range(2))
def test_counting_sequence_growth_law_at_finite_size(grammar, seed):
    """II.22(b) (counting-sequence regularity's consequence): n^{-1} ln S_n(beta) tracks P(beta) for beta in (beta* - rho, beta*)
    -- here beta = 0.6 beta* (when beta* > 0) and beta = 1 -- checked as a log-ratio along an occupied residue
    class from my power-series counting sequence at size 240 (tolerance 0.02: the polynomial prefactor leaves O(1/n))."""
    g = grammar
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    gs = measure.discovery_exponent(p)
    if gs == 0:
        pytest.skip("counting-sequence regularity is the statement for b > 0 (the exponent is zero here)")
    for beta in (0.6 * gs, 1.0):
        N = 240
        F = X.size_strata(g, I.P, beta, N)[g.start_index]
        idx = [n for n in range(N // 2, N + 1) if F[n] > 0 and np.isfinite(F[n])]
        n1 = idx[-1]
        n0 = next(n for n in reversed(idx[:-1]) if n1 - n >= 50)
        est = (math.log(F[n1]) - math.log(F[n0])) / (n1 - n0)
        assert measure.pressure(p, beta) == pytest.approx(est, abs=0.02)


@pytest.mark.parametrize("name", ["branching", "mutual", "chain"])
def test_certificate_rises_toward_the_exponent_finite_horizon_evidence(name):
    """"The certificate of Part II is tight" (V.19(b): liminf_x cert(x) >= beta*) is a limit and is NOT checked; the
    certificate is `scfg.measure.stage_certificate` (docs/GUIDE.md, "The stage certificate"). Finite-horizon evidence on a
    thin instance of three branching shapes: 0 <= cert <= 1 at every horizon, it rises strictly along x = 1e6, 1e20,
    1e40, and at 1e40 it is already more than half of beta* (measured: 0.61-0.66 of beta*). The closed-form instance
    (beta* = 1/2, cert below ln nu(x)/ln x) is in test_g24_stage_certificate.py."""
    import grammars as G
    from scfg.measure import stage_certificate

    g = getattr(G, name)()
    I = X.make(g, 2, rho_max=0.7)
    p = I.priced()
    gs = measure.discovery_exponent(p)
    vals = [stage_certificate(p, x).value for x in (1e6, 1e20, 1e40)]
    assert all(0.0 <= v <= 1.0 for v in vals)
    assert vals[0] < vals[1] < vals[2], vals
    assert vals[2] > 0.5 * gs, (vals, gs)
