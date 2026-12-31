"""G63 -- on one skeleton the size-invariant family is geometric along every cycle.

Guarantee G63 (quoted):

    "The size-invariant family — the base's derivation law within every size, one factor per size — has, on the bare
    skeleton, only members whose factor is geometric in size along every cycle (one rate per cyclic component, shared
    along reachability); the size tilt is its one-parameter member there, and the ramp before truncation, whose factor
    tends to one along the sizes without reaching it, is at no positive strength a member once a cyclic component is
    reachable; a truncated ramp can be one at a small frontier (a stated witness) and in general is not, so the stage
    law lives on the counter skeleton."

Chapters 2 and 12: V.D12 (the family F(P) = laws with Q(t) = P(t) f_|t| / Z), V.25 (a)-(e), I.37 (the size tilt is chart-defined).

Oracles (mine): explicit enumeration of derivations by size (`l1oracle.Brute`); the probability of a derivation as the
product of the library's pricing rows; my own size-tilt rows (Z_R(y) = y sum_p P(p|R) prod_S Z_S, Newton from zero).
Membership of a context-free law Q in F(P) is read directly from V.D12: Q(t)/P(t) takes one value on all the derivations
of one size (checked from every reachable rule R, V.25(a)).

Clauses: (a),(b) the size tilt of a flat base AND of a non-flat base is a pricing in the family with f_{n+m} = y^m f_n;
(d) on a chain of two linear cycles, a context-free law (random rows) is in F(P) exactly when the two rates agree;
(e) the two witnesses of V.25(e) (a two-parameter family strictly larger than the tilts; two independent rates when the
sizes through the cyclic components differ in parity); (c) the ramp is not geometric along a return -- the library's own
stage law at lambda > 0 on a cyclic grammar, read from its factor (`@slow`, one cached stage).
Not tested: V.25(c)'s last sentence (a small frontier can make the truncated ramp a pricing) -- a possibility, not a claim.
"""

import math

import l1oracle as L
import numpy as np
import oracle as O
import pytest
from conftest_l1 import slow, stage

import scfg
from grammars import branching, chain, mutual, ternary

# --------------------------------------------------------------------------------------------- tools


def spread_by_size(g, Q_rows, P_rows, rule, nmax, B=None, cap=1500):
    """For each size n of `rule` with at most `cap` derivations: (min, max) of Q(t)/P(t) over the derivations."""
    B = B or L.Brute(g)
    out = {}
    for n in range(1, nmax + 1):
        ders = B.der(rule, n)
        if not ders or len(ders) > cap:
            continue
        r = [L.p_derivation(g, s, Q_rows) / L.p_derivation(g, s, P_rows) for s in ders]
        out[n] = (min(r), max(r))
    return out


def factors(g, Q_rows, P_rows, rule, nmax, B=None):
    """f_n = Q_R(t)/P_R(t) per size (asserting it is one value per size)."""
    sp = spread_by_size(g, Q_rows, P_rows, rule, nmax, B)
    for n, (lo, hi) in sp.items():
        assert hi / lo == pytest.approx(1.0, abs=1e-8), (rule, n, lo, hi)
    return {n: lo for n, (lo, hi) in sp.items()}


# ---------------------------------------------------------------------------- (a), (b): the size tilt
CASES = [(branching, 7), (ternary, 8), (mutual, 7), (chain, 7)]


@pytest.mark.parametrize("flat_base", [True, False], ids=["flat_base", "step_base"])
@pytest.mark.parametrize("make,nmax", CASES, ids=[c[0].__name__ for c in CASES])
def test_size_tilt_is_a_member_with_geometric_factor(make, nmax, flat_base):
    """The tilt at y is chart-defined (a pricing at a share vector and a charge), lies in F(P) from EVERY rule (a), and
    its factor satisfies f_{n+m} = y^m f_n (b): the rate y is the same on every rule of the chain."""
    g = make()
    base = g.flat_base() if flat_base else g.price()
    P = L.prob_dict(base)
    y = 1.35
    Qrows = L.size_tilt_rows(g, P, y)
    if Qrows is None:
        y = 0.8
        Qrows = L.size_tilt_rows(g, P, y)
    assert Qrows is not None
    # the tilt is the pricing of G at one share vector (at the unit charge and at a random charge)
    rng = np.random.default_rng(0)
    for gamma in (np.ones(len(g.productions)), O.random_charge(g, rng, 1e-1, 1e1)):
        m = O.read_off(g, gamma, Qrows)
        assert m is not None
        priced = g.price(charge=gamma, shares=m)
        assert O.rel(L.prob_dict(priced), Qrows) < 1e-7
    B = L.Brute(g)
    tested = 0
    for R in g.rules:
        f = factors(g, Qrows, P, R, nmax, B)  # (a) Q_R/P_R depends on |t| alone
        ns = sorted(f)
        if len(ns) < 2:
            continue  # a rule with one attainable size (the leaf D of the chain) has nothing to compare
        tested += 1
        for n in ns:
            for m_ in ns:
                if n + m_ in f and m_ >= 1:
                    # (b) f_{n+m} / f_n = y^m for every attainable n and every m (here: any attainable gap)
                    assert f[n + m_] / f[n] == pytest.approx(y ** m_, rel=1e-8)
    assert tested >= 1


def test_size_tilt_of_the_flat_law_is_the_flat_law_at_the_product_parameter():
    """V.D12/I.37(d): the flat base's tilt at y is the flat law at x_U y."""
    g = branching()
    xU = scfg.flat.unit_parameter(g)
    P = L.prob_dict(g.flat_base())
    for y in (0.7, 1.1, 1.25):
        Q = L.size_tilt_rows(g, P, y)
        assert Q is not None
        assert O.rel(Q, L.flat_rows_own(g, xU * y)) < 1e-6


def test_tilt_refused_at_the_radius():
    """Beyond the radius of convergence x_P the tilt does not exist (I.37(c)): my Newton finds no least solution at
    y > x_P/x."""
    g = branching()
    P = L.prob_dict(g.flat_base())
    xU = scfg.flat.unit_parameter(g)
    radius = 0.5 / xU
    assert L.size_tilt_rows(g, P, radius * 1.2) is None
    assert L.size_tilt_rows(g, P, radius * 0.9) is not None


# ----------------------------------------------------------------- (d): one rate per chain of components
CHAIN = scfg.Grammar.from_text(
    """
    S -> "a" S | T
    T -> "b" T | "c"
    """
)


def chain_member_spread(qS, qT, pS=0.3, pT=0.4, nmax=9):
    """Max over sizes of (max/min of Q/P within a size) for the law with stay rows (qS, qT) against (pS, pT)."""
    g = CHAIN
    P = np.array([pS, 1 - pS, pT, 1 - pT])
    Q = np.array([qS, 1 - qS, qT, 1 - qT])
    B = L.Brute(g)
    worst = 1.0
    for n in range(3, nmax + 1):
        ders = B.at_size(n)
        r = [L.p_derivation(g, s, Q, ) / L.p_derivation(g, s, P) for s in ders]
        worst = max(worst, max(r) / min(r))
    return worst


@pytest.mark.parametrize("seed", range(6))
def test_two_linear_cycles_in_a_chain_share_one_rate(seed):
    """S -> a S | T, T -> b T | c: a CONTEXT-FREE law (rows) is in F(P) iff the stay rates q_S/p_S and q_T/p_T agree,
    the one rate of V.25(d) (T is reachable from S)."""
    rng = np.random.default_rng(seed)
    pS, pT = rng.uniform(0.15, 0.4), rng.uniform(0.15, 0.4)
    rate = rng.uniform(0.6, 1.8)
    qS, qT = pS * rate, pT * rate  # equal rates
    assert chain_member_spread(qS, qT, pS, pT) == pytest.approx(1.0, abs=1e-9)
    tilted = scfg.size_tilt(CHAIN.import_probabilities(np.array([pS, 1 - pS, pT, 1 - pT])), rate)  # the package's member there
    assert tilted.probabilities.array == pytest.approx([qS, 1 - qS, qT, 1 - qT], rel=1e-9)
    # a different rate on the second cycle: not size-invariant
    qT2 = min(0.9, pT * rate * rng.uniform(1.25, 1.6))
    assert chain_member_spread(qS, qT2, pS, pT) > 1.0 + 1e-3


def test_equal_rate_member_has_geometric_factor_on_the_chain():
    P = np.array([0.3, 0.7, 0.4, 0.6])
    rate = 1.7
    Q = np.array([0.3 * rate, 1 - 0.3 * rate, 0.4 * rate, 1 - 0.4 * rate])
    assert scfg.size_tilt(CHAIN.import_probabilities(P), rate).probabilities.array == pytest.approx(Q, rel=1e-9)
    f = factors(CHAIN, Q, P, "S", 10)
    ns = sorted(f)
    for n in ns[:-1]:
        assert f[n + 1] / f[n] == pytest.approx(rate, rel=1e-9)


# ---------------------------------------------------------------------------------------- (e): the witnesses
def test_witness_two_parameters_against_the_tilts_one():
    """s -> a | <A>, A -> <A> | b: one derivation per size, so EVERY pricing is a member; rows (q,1-q) at s and
    (t,1-t) at A against (p,1-p), (r,1-r) give factor q/p at size 1 and a geometric factor of rate t/r from size 2:
    two parameters; the tilt (f_n = y^n) ties the size-1 factor to the rate."""
    g = scfg.Grammar.from_text(
        """
        S -> "a" | A
        A -> A | "b"
        """
    )
    p, r = 0.4, 0.3
    P = np.array([p, 1 - p, r, 1 - r])
    q, t = 0.7, 0.5
    Q = np.array([q, 1 - q, t, 1 - t])
    f = factors(g, Q, P, "S", 9)
    assert f[1] == pytest.approx(q / p)
    for n in range(2, 8):
        assert f[n + 1] / f[n] == pytest.approx(t / r, rel=1e-9)
    # not a size tilt: a tilt would have f_2/f_1 = f_3/f_2 (= y)
    assert f[2] / f[1] != pytest.approx(f[3] / f[2], rel=1e-3)
    # and the family is two-dimensional here: the pair (f_2/f_1, f_3/f_2) takes independent values
    Q2 = np.array([0.55, 0.45, 0.6, 0.4])
    f2 = factors(g, Q2, P, "S", 9)
    assert (f2[2] / f2[1], f2[3] / f2[2]) != pytest.approx((f[2] / f[1], f[3] / f[2]), rel=1e-3)


def test_witness_independent_rates_when_component_sizes_differ_in_parity():
    """s -> <A> | <B>, A -> <A'> | a, A' -> <A>, B -> <B'> | <D>, B' -> <B>, D -> d: sizes through A are even, through
    B odd, and the two cyclic components carry independent rates (every such law is in F(P))."""
    g = scfg.Grammar.from_text(
        """
        S -> A | B
        A -> A2 | "a"
        A2 -> A
        B -> B2 | D
        B2 -> B
        D -> "d"
        """
    )
    P = np.array([0.5, 0.5, 0.3, 0.7, 1.0, 0.35, 0.65, 1.0, 1.0])
    assert len(g.productions) == 9
    for rA, rB in ((1.7, 0.6), (0.5, 1.9)):
        Q = P.copy()
        Q[2], Q[3] = 0.3 * rA, 1 - 0.3 * rA
        Q[5], Q[6] = 0.35 * rB, 1 - 0.35 * rB
        spread = spread_by_size(g, Q, P, "S", 14)
        assert len(spread) >= 8
        for n, (lo, hi) in spread.items():
            assert hi / lo == pytest.approx(1.0, abs=1e-9), n
        f = factors(g, Q, P, "S", 14)
        ns = sorted(f)
        even = [n for n in ns if n % 2 == 0]
        odd = [n for n in ns if n % 2 == 1]
        # the two parity classes grow at different per-size rates: sqrt(rA) vs sqrt(rB) per node
        ra = (f[even[2]] / f[even[1]]) ** (1 / 2)
        rb = (f[odd[2]] / f[odd[1]]) ** (1 / 2)
        assert ra == pytest.approx(math.sqrt(rA), rel=1e-6)
        assert rb == pytest.approx(math.sqrt(rB), rel=1e-6)


# ------------------------------------------------------------------------------------- (c): the ramp is no member
@pytest.fixture(scope="module")
def lin_stage():
    return stage("lin2", 9)


@slow
def test_ramp_factor_is_not_geometric_along_a_return(lin_stage):
    """V.25(c): on S -> a S | b S | c the two stays add one node each, so a pricing of G in F(P) has f_{n+1} = x f_n for
    ALL n (one rate: log f is linear in n). The library's stage law at lambda > 0 has a factor exp(-lambda staleness) that
    fades and then levels off: log f is far from linear over the classes below the frontier."""
    st = lin_stage
    assert st.strength > 1.0  # a real ramp
    cl = st.member
    frontier = st.frontier
    n = np.arange(1, frontier)
    logr = np.asarray(cl.log_ratio(n), dtype=float)  # ln(q_n/p_n) = ln f_n - ln Z
    ok = np.isfinite(logr)
    n, logr = n[ok], logr[ok]
    assert len(n) >= 10
    slope, icpt = np.polyfit(n, logr, 1)
    resid = np.max(np.abs(logr - (slope * n + icpt)))
    assert resid > 0.25  # a geometric factor would leave ~0
    # the penalty fades (ln(q_n/p_n) nondecreasing in n, rising by more than one unit) then levels off: the last steps
    # are small against the first, and the plateau beyond the frontier is the last class's value
    steps = np.diff(logr)
    assert np.all(steps >= -1e-9)
    assert logr[-1] - logr[0] > 1.0
    assert abs(steps[-1]) < 1e-2 * abs(steps[0])
    assert float(np.asarray(cl.log_ratio_beyond)) == pytest.approx(logr[-1], abs=1e-2)
    # staleness is positive on every class and decreases toward the tail (tends to 0), as V.25(c) says
    ss = np.asarray(st.staleness, dtype=float)
    assert np.all(ss > 0)
    assert np.all(np.diff(ss) <= 0)
    assert ss[-1] < 1e-3 * ss[0]


@slow
def test_stage_law_lives_on_the_counter_skeleton(lin_stage):
    """The stage law is priced on the counter skeleton G^𝒥 (one fresh start rule over classes), not on the bare grammar."""
    st = lin_stage
    gj = st.priced.grammar
    assert gj.start != "S"
    assert len(gj.rules) > 10
    assert any("#" in r for r in gj.rules)
