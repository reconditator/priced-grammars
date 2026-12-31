"""G25 -- discovery along the sweep.

Guarantee G25 (quoted):

    "Along the sweep the expected number of distinct derivations at every checkpoint is at least `1 − δ` of the
    count, `δ` the budget, and, with `U(N)` the number of distinct derivations among the first `N` draws,
    `liminf U(N)/N ≥ (1 − δ)/e` and `ln U(N)/ln N → 1` almost surely, whenever a cyclic component is reachable
    from the start; every stage law keeps the base's discovery exponent; every stage adds at least `1 − δe/(e − 1)` of
    its own draws in new derivations in expectation; a stage's own finite-horizon exponent is bounded above through the
    stage law's largest density ratio against the base, and tends to one only if its logarithm grows at least
    logarithmically in the count (under the exact measure, the ramp's strength must). At Laps: the floor at every met
    checkpoint and the per-stage gain at every stage that meets its budget; when every stage meets its budget, the
    almost-sure law and the liminf (V.43); of the two exponent clauses the first has its own form: the forced law's
    discovery exponent is at most the decorated grammar's, and it is the base's where the entries are bounded and no
    fresh reference lies on a pass loop."

Tested here: the ramp's sweep under the exact measure, where the density-ratio form (`PricedGrammars.Book.ChapterV.lawStageExponent_stageLaws_le_maxDensityRatio`, stated through
`maxDensityRatio`) is read through the ramp's strength (`PricedGrammars.Book.ChapterV.exactMeasure_lawStageExponent_le_strength`). The Laps arm is tested in
tests/test_laps_exponent.py.

Chapter 12: V.17 (a)-(d), V.D9 (the clock), V.D13 (𝔼 U(N)).

Oracles (mine): at the flat base every derivation of size n has stage probability q_n/d_n, so 𝔼 U(N) = sum_n d_n [1 -
prod_i (1 - q^i_n/d_n)^{n_i}] exactly (`l1oracle.Run`, counting sequence of exact integers), evaluated for the library's stage laws at
every N (mid-stage counts included: only the first N - N_j draws of the current stage count); the counting function
nu_mu(x) = #{t : mu(t) >= 1/x} from the same closed form; the base's exponent beta* = ln 2 / ln (1/x_U) on lin2 (the
counting sequence 2^{n-1} against P(t) = x^n/C: sum 2^{n-1} P^beta converges iff beta > beta*); seeded Monte Carlo through
`Sweep.draw` for U(N).

ASYMPTOTIC clauses are checked as numerical evidence on the counts 3, 9, 25, 68, 185, 503, 1368 (lin2 = S -> a S | b S | c,
delta = 0.05): the finite-N consequence 𝔼 U(N) >= (1 - delta)(N - sigma)/e with sigma = 1 (the geometric clock) at every N,
the minimum of 𝔼 U(N)/N over N, and ln 𝔼 U(N)/ln N rising to 1 along the checkpoints against the analytic floor
1 - ln(e/(1 - delta))/ln N. The limits themselves, and the strength-versus-exponent statement (needs the unbounded
horizon), are not checkable; the finite inequality of V.17(c') is checked on the base's counting ceiling nu_P(x) <= x^beta Y_beta.
"""

import math

import l1oracle as L
import l1ramp as R
import pytest
from conftest_l1 import slow, stage, sweep

from scfg import flat

E = math.e
LIN2_COUNTS = [3, 9, 25, 68, 185, 503, 1368]
_RUNS = {}


def run_of(name, count):
    if (name, count) not in _RUNS:
        g, sw = sweep(name)
        x = flat.unit_parameter(g)
        _RUNS[(name, count)] = (R.RunOfChain(g, x, R.chain_of(name, count)), R.chain_of(name, count))
    return _RUNS[(name, count)]


CASES = [("lin2", 1368, 0.05), ("cat", 25, 0.1)]


# ----------------------------------------------------------------- (b) the rate at every checkpoint and N
@slow
@pytest.mark.parametrize("name,top,delta", CASES)
def test_rate_at_every_checkpoint(name, top, delta):
    """𝔼 U(N_{j+1}) >= (1 - delta) N_{j+1} at every checkpoint (the budget), by my 𝔼 U."""
    rc, chain = run_of(name, top)
    for s in chain:
        N = s.last
        assert rc.eu(N) >= (1 - delta) * N * (1 - 1e-6), (name, s.index, rc.eu(N) / N)


@slow
@pytest.mark.parametrize("name,top,delta", CASES)
def test_rate_at_every_count(name, top, delta):
    """𝔼 U(N) >= (1 - delta)(N - sigma)/e for every N >= N_1 (sigma = 1: N_{j+1} = ceil(e N_j)); the minimum of
    𝔼 U(N)/N over a grid of N is above (1 - delta)/e (numerical evidence for liminf U(N)/N >= (1 - delta)/e)."""
    rc, chain = run_of(name, top)
    N1 = chain[0].last
    grid = sorted(set(list(range(N1, min(top, 60) + 1)) + [int(N1 * 1.37 ** k) for k in range(40) if N1 * 1.37 ** k <= top] + [top]))
    ratios = []
    for N in grid:
        eu = rc.eu(N)
        assert eu >= (1 - delta) * (N - 1) / E - 1e-9, (N, eu)
        ratios.append(eu / N)
    assert min(ratios) >= (1 - delta) / E
    # 𝔼 U is nondecreasing in N (U is)
    eus = [rc.eu(N) for N in grid]
    assert all(eus[i] <= eus[i + 1] + 1e-9 for i in range(len(eus) - 1))


@slow
def test_logarithmic_exponent_rises_to_one():
    """ln 𝔼 U(N)/ln N at the checkpoints of lin2 rises toward 1 and stays above 1 - ln(e/(1-delta))/ln N, the analytic
    floor from 𝔼 U(N_{j+1}) >= (1-delta)/e * (N_{j+1} - 1)."""
    rc, chain = run_of("lin2", 1368)
    delta = 0.05
    vals = []
    for s in chain[1:]:
        N = s.last
        v = math.log(rc.eu(N)) / math.log(N)
        vals.append(v)
        assert v >= 1 - math.log(E / (1 - delta)) / math.log(N) - 1e-9
        assert v <= 1.0
    assert all(vals[i] < vals[i + 1] for i in range(len(vals) - 1))
    assert vals[-1] > 0.98


@slow
def test_monte_carlo_distinct_count_along_the_sweep():
    """Seeded Monte Carlo: U(N) of the library's own draws, N up to 185 (stages 0-5), three seeds: U(N)/N >=
    (1 - delta)/e at every N >= 3 and the run's U(N_{j+1}) is within sampling noise of 𝔼 U (<= 5 sd)."""
    g, sw = sweep("lin2")
    rc, chain = run_of("lin2", 185)
    delta = 0.05
    for seed in range(3):
        seen = set()
        for count, d in sw.draws(seed=seed):
            seen.add(L.sig(d))
            if count >= 3:
                assert len(seen) / count >= (1 - delta) / E, (seed, count, len(seen))
            if count in (3, 9, 25, 68, 185):
                eu = rc.eu(count)
                assert abs(len(seen) - eu) <= 5 * math.sqrt(count * 0.05 + 1) + 2, (seed, count, len(seen), eu)
            if count >= 185:
                break


# ---------------------------------------------------------------------------------------- (c) every stage adds
@slow
@pytest.mark.parametrize("name,top,delta", CASES)
def test_every_stage_adds_new_derivations(name, top, delta):
    """𝔼[U(N_{j+1}) - U(N_j)] >= (1 - delta e/(e-1)) n_j at every stage j >= 1 (the budget holds stage by stage)."""
    rc, chain = run_of(name, top)
    coef = 1 - delta * E / (E - 1)
    assert coef > 0.5
    for s in chain[1:]:
        added = rc.eu(s.last) - rc.eu(s.first - 1)
        assert added >= coef * s.draws * (1 - 1e-9), (name, s.index, added, coef * s.draws)
        assert added >= s.draws - delta * s.last - 1e-9  # the sharper form n_j - delta N_{j+1}


# --------------------------------------------------------------------------- (a) every stage keeps the exponent
def test_clock_is_the_geometric_checkpoints_with_slack_one():
    from scfg.sweep import Clock

    c = Clock()
    seq = [c.checkpoint(j) for j in range(12)]
    assert seq[:8] == [1, 3, 9, 25, 68, 185, 503, 1368]
    for j in range(11):
        assert E * seq[j] <= seq[j + 1] <= E * seq[j] + 1  # V.D9(a), sigma = 1


@slow
def test_every_stage_keeps_the_bases_discovery_exponent():
    """beta*(mu_j) = beta*(P) at every stage (V.17(a)): the exponent of the stage's pricing on the counter skeleton
    (the library's measure, G15-tested) equals the base's, which is ln 2/ln(1/x_U) on lin2 (my closed form)."""
    g, sw = sweep("lin2")
    x = flat.unit_parameter(g)
    gstar = math.log(2) / math.log(1 / x)
    base = g.flat_base()
    assert base.discovery_exponent() == pytest.approx(gstar, abs=2e-3)
    for count in (3, 9, 25):
        st = stage("lin2", count)
        assert st.priced.discovery_exponent() == pytest.approx(gstar, abs=2e-3), (count, st.priced.discovery_exponent(), gstar)


@slow
def test_counting_ceiling_and_finite_horizon_exponent_bound():
    """V.17(c') on the base's side: nu_P(x) <= x^beta Y_beta for beta in (beta*, 1] (II.18(a)), Y_beta = sum_n d_n
    (p_n/d_n)^beta (flat), and zeta_j = ln nu_{mu_j}(M_j)/ln M_j <= beta(1 + lambda_j/ln M_j) + ln Y_beta/ln M_j for the
    library's stage laws, with 0 <= zeta_j <= 1 (V.18(a))."""
    g, sw = sweep("lin2")
    rc, chain = run_of("lin2", 185)
    x = flat.unit_parameter(g)
    gstar = math.log(2) / math.log(1 / x)
    H = rc.H
    for beta in (0.6, 0.8, 1.0):
        assert beta > gstar
        logY = math.log(sum(rc.dd[n] ** (1 - beta) * rc.p[n] ** beta for n in range(1, H + 1) if rc.dd[n] > 0 and rc.p[n] > 0))
        for X in (10.0, 100.0, 1e4, 1e6):
            nu = sum(rc.dd[n] for n in range(1, H + 1) if rc.dd[n] > 0 and rc.dd[n] <= X * rc.p[n])  # P(t) = p_n/d_n >= 1/X
            assert nu <= X ** beta * math.exp(logY) * (1 + 1e-9)
        for k, s in enumerate(chain):
            Nj = 1 if k == 0 else chain[k - 1].last
            Mj = math.ceil(E * Nj) - Nj
            nu = rc.nu(k, Mj)
            zeta = math.log(nu) / math.log(Mj) if nu > 1 else 0.0
            assert 0.0 <= zeta <= 1.0
            assert nu <= Mj + 1e-9  # a law has at most M atoms of probability >= 1/M
            assert zeta <= beta * (1 + s.strength / math.log(Mj)) + logY / math.log(Mj)


# --------------------------------------------------------------------------------- (d) the rigid witness
@slow
def test_rigid_reach_frontier_grows_linearly():
    """V.17(d): on S -> a S | b one derivation per size, so U(N) <= the largest size drawn and the frontier satisfies
    𝒥_j >= (1 - delta - 1/e) N_{j+1} - O(ln N): linear in the count (delta = 0.1: slope >= 0.53). Evidence at the
    stage ends 3, 9, 25: 𝒥_j >= 0.4 N_{j+1} and 𝒥_j grows at least proportionally (𝒥_25/𝒥_9 >= 2)."""
    delta = 0.1
    stages = [stage("rigid", c) for c in (3, 9, 25)]
    for s in stages:
        assert s.frontier >= (1 - delta - 1 / E) * s.last * 0.75, (s.last, s.frontier)
    assert stages[2].frontier / stages[1].frontier >= 2.0
    # the run still discovers at rate 1 - delta: U(N) <= largest size, so the budget forces long sizes
    g, sw = sweep("rigid")
    rc, chain = run_of("rigid", 25)
    for s in chain:
        assert rc.eu(s.last) >= (1 - delta) * s.last * (1 - 1e-6)
        # per stage law the discovery exponent is logarithmic: nu_mu(M) <= number of sizes with q_n >= 1/M
        k = chain.index(s)
        Nj = 1 if k == 0 else chain[k - 1].last
        Mj = math.ceil(E * Nj) - Nj
        nu = rc.nu(k, Mj)
        zeta = math.log(nu) / math.log(Mj) if nu > 1 else 0.0
        assert zeta < 1.0
