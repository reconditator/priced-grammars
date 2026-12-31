"""G24 -- the stage certificate and the deterministic schedule.

Guarantee G24 (quoted):

    "At every horizon `x` above one, each stage law gives at least `x^c` derivations a probability of at least `1/x`,
    with `c` a certificate, a finite computation on the stage law (zero, claiming nothing, wherever no qualifying
    reading is positive; …), valid under
    inexact arithmetic in interval form from any certified bracket of the pricing equation (the rows enter only
    through the bracket's bounds) and under rounding to the safe side; the bound transfers to the sweep without
    comparing stages; the stage schedule is deterministic, a function of the count alone, and every stage law is a
    priced grammar the certificate applies to; along the sweep the budget only gets harder, on every grammar —
    what meets the next stage's budget met this one's and every earlier one's wherever this stage's strength is positive,
    so the least departure from the base the budget demands never shrinks at a fixed frontier; and as long as the next
    stage meets its budget at a finite strength, which it always does where a cyclic component is reachable, the
    departure falls from one stage law to the next by at most the truncation tolerance (V.20(c)); the strength itself is not monotone
    (a stated witness), and whether it eventually is, is open (V.20)."

V.20(c)′ bounds the fall across a rising frontier: "KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + … ≤ KL(μ_{j+1} ‖ P) + ε_tr".

Chapter 12: V.18 (the run transfer), V.19 (the stage certificate: (a) the counting bound nu_Q(x) >= x^cert, 0 <= cert <= 1;
(a') the finite computation from the rows or their certified bounds, safe under rounding; (b) liminf cert >= beta*),
V.20 (the deterministic schedule), V.D9, V.D15.

Tested: the certificate `scfg.measure.stage_certificate` (docs/GUIDE.md, "The stage certificate"): 0 <= cert <= 1; on
S -> a S | b S | c at (1/4, 1/4, 1/2), whose size strata and counting function have closed forms, the counting bound
x^cert <= nu(x) exactly, the size strata arrays below / above the closed form (V.19(a')(ii)), the attaining tuple a grid
tuple whose closed-form value is at least the certified one (V.19(a')(iii)); the rounded evaluation at most the plain
float one and within 1e-9 of it, the bracket rows and the stored rows agreeing as closely; a finer grid containing a
coarser one never certifies less; zero (no tuple) at a short horizon; the grid and size strata counts of V.19(a')(i), V.19(a′)′;
the certificate applied to a stage law of the sweep (V.20(b)). The clock (V.D9(a),(f)), determinism and statelessness
of the schedule, every stage law a proper, strictly positive, subcritical priced grammar, and the
budget-only-gets-harder clause (V.20(c)).
NOT TESTED, with reasons:
 * V.19(b), liminf_x cert(x) >= beta*, the passage the quote leaves out: a limit. Evidence only: on the closed-form grammar (beta* = 1/2) the
   certificate rises along 1e6, 1e12, 1e20 and stays below ln nu(x)/ln x;
 * the limit statements of V.18(b),(c) (asymptotic; evidence for the run's exponent is in test_g25).
"""

import itertools
import math
import pathlib

import l1oracle as L
import l1ramp as R
import numpy as np
import oracle as O
import pytest
from conftest_l1 import slow, stage, sweep

import scfg
from grammars import expression, ternary
from scfg import flat
from scfg.sweep import Clock, Sweep

E = math.e


# ---------------------------------------------------------------------------------------------- the clock
def test_clock_checkpoints_and_stages():
    """V.D9(a),(f): N_0 = n0, N_{j+1} = ceil(e N_j); stage j = draws N_j < i <= N_{j+1} (stage 0 = 1..N_1);
    certified size n̲_j = ceil(e N_j) - N_j; n_0 = N_1, n_j = N_{j+1} - N_j."""
    c = Clock()
    N = [1]
    for _ in range(14):
        N.append(math.ceil(E * N[-1]))
    for j in range(15):
        assert c.checkpoint(j) == N[j]
    for j in range(14):
        assert c.certified_size(j) == math.ceil(E * N[j]) - N[j]
        assert c.end(j) == N[j + 1]
        assert E * N[j] <= N[j + 1] <= E * N[j] + 1
        if j == 0:
            assert c.draws(0) == N[1] and c.first(0) == 1
        else:
            assert c.draws(j) == N[j + 1] - N[j] and c.first(j) == N[j] + 1
    for count in list(range(1, 200)) + [N[9], N[9] + 1, N[10]]:
        j = c.stage_of(count)
        lo = 1 if j == 0 else N[j] + 1
        assert lo <= count <= N[j + 1]


def test_clock_with_a_different_start():
    c = Clock(n0=5)
    seq = [c.checkpoint(j) for j in range(6)]
    ref = [5]
    for _ in range(5):
        ref.append(math.ceil(E * ref[-1]))  # 5, 14, 39, 107, 291, 792
    assert seq == ref == [5, 14, 39, 107, 291, 792]
    assert c.stage_of(5) == 0 and c.stage_of(14) == 0 and c.stage_of(15) == 1


# ------------------------------------------------------------------------ deterministic schedule, statelessness
@slow
def test_schedule_is_a_function_of_the_count_alone():
    """Two fresh sweeps (any order of queries) give identical stage laws; every count of one stage reads the same stage
    law; draws are a function of (seed, count): any order, any fresh sweep, and the endless iterator agree."""
    g, sw = sweep("lin2")
    a = Sweep(g, budget=0.05, eta=0.05)
    b = Sweep(g, budget=0.05, eta=0.05)
    sa9 = a.stage(9)  # out of order: stage 1 first
    sb3, sb9 = b.stage(3), b.stage(7)
    assert sb9.index == 1 and sa9.index == 1
    assert np.array_equal(np.asarray(sa9.member.class_law), np.asarray(sb9.member.class_law))
    assert sa9.frontier == sb9.frontier and sa9.strength == sb9.strength
    assert sa9.first == 4 and sa9.last == 9 and sb3.last == 3
    for c in (4, 5, 9):
        assert a.stage(c).index == 1 and a.stage(c).strength == sa9.strength
    # the library's cached sweep agrees with a fresh one
    ref = stage("lin2", 9)
    assert np.array_equal(np.asarray(ref.member.class_law), np.asarray(sa9.member.class_law))
    # draws: stateless
    d1 = L.sig(a.draw(7, seed=11))
    d2 = L.sig(b.draw(7, seed=11))
    assert d1 == d2
    a.draw(3, seed=11)
    assert L.sig(a.draw(7, seed=11)) == d1  # not affected by what was drawn before
    it = []
    for c, d in b.draws(seed=11):
        it.append(L.sig(d))
        if c == 8:
            break
    assert it[6] == d1  # the iterator's count 7 is draw(7)
    pause = []
    for c, d in b.draws(seed=11, start=5):
        pause.append((c, L.sig(d)))
        if c == 8:
            break
    assert [c for c, _ in pause] == [5, 6, 7, 8]
    assert [s for _, s in pause] == it[4:8]  # a pause and a resume are the same sweep


@slow
@pytest.mark.parametrize("name,count", [("lin2", 25), ("cat", 9)])
def test_every_stage_law_is_a_priced_grammar(name, count):
    """Each stage's priced skeleton is a proper, strictly positive, subcritical pricing with finite solved charge, a
    PricedGrammar the library's measures apply to."""
    for s in R.chain_of(name, count):
        pr = s.priced
        assert isinstance(pr, scfg.PricedGrammar)
        gj = pr.grammar
        P = np.asarray(pr.probabilities.array, dtype=float)
        assert np.all(P > 0)
        assert np.allclose(np.bincount(gj.prod_rule, P, minlength=len(gj.n)), 1.0, atol=1e-9)
        assert O.rho(O.mean_matrix(gj, P)) < 1.0
        assert np.all(np.isfinite(pr.solved_charge.array))
        assert pr.entropy() > 0  # a measure applies (G13-tested elsewhere)


# --------------------------------------------------------------------------- what the certificate bounds
@slow
def test_exponent_quantity_zeta_is_between_zero_and_one():
    """zeta_j = ln nu_{mu_j}(n̲_j)/ln n̲_j (V.18) at every stage of lin2, by my closed form nu(x) = sum_{n: d_n <= x q_n} d_n
    (every derivation of size n has probability q_n/d_n): 0 <= zeta_j <= 1 (V.18(a)); the certificate cannot exceed it."""
    g, _ = sweep("lin2")
    x = flat.unit_parameter(g)
    chain = R.chain_of("lin2", 503)
    rc = R.RunOfChain(g, x, chain)
    for k, s in enumerate(chain):
        Nj = 1 if k == 0 else chain[k - 1].last
        Mj = math.ceil(E * Nj) - Nj
        nu = rc.nu(k, Mj)
        zeta = math.log(nu) / math.log(Mj) if nu > 1 else 0.0
        assert nu <= Mj + 1e-9 and 0.0 <= zeta <= 1.0


# --------------------------------------------------------- the budget only gets harder (V.20(c))
@slow
@pytest.mark.parametrize("name,count,delta", [("lin2", 68, 0.05), ("cat", 25, 0.1)])
def test_members_meeting_a_later_budget_meet_the_earlier_one(name, count, delta):
    """At a common frontier 𝒥_c (random members of F_{𝒥_c}(P)): rep(N_{j+2}; Q against stage j+1's history) <= delta
    implies rep(N_{j+1}; Q against stage j's history) <= delta, at the library's own histories. And the least KL at
    which the budget is met in F_{𝒥_c}(P) (my ramp at the least strength) is nondecreasing in j."""
    g, _ = sweep(name)
    x = flat.unit_parameter(g)
    chain = R.chain_of(name, count)
    H = max(max(s.frontier for s in chain) + 80, 220)
    p, _ = L.flat_size_law(g, x, H)
    logd, _ = L.log_counting_sequence(g, H)
    Jc = 30
    insts = []
    hist = []
    for s in chain:
        inst = R.Instance(p, logd, Jc, s.last, s.draws, hist)
        insts.append(inst)
        i_s = R.Instance(p, logd, s.frontier, s.last, s.draws, hist)
        hist = hist + [(i_s.law_from_class(np.asarray(s.member.class_law, dtype=float)), s.draws)]
    rng = np.random.default_rng(4)
    checked = 0
    for j in range(1, len(chain) - 1):
        a, b = insts[j], insts[j + 1]  # stage j and stage j+1 at common frontier
        # members near the ramp path (random members rarely meet a small budget): ramps at many strengths, with noise
        for lam in np.linspace(2, 45, 22):
            q0 = b.ramp(float(lam))
            u0 = np.log(q0 / b.pc)
            for t in range(12):
                qc = b.class_from_u(u0 + rng.normal(0, [0.0, 0.05, 0.3][t % 3], b.nc))
                if b.rep(qc) <= delta:
                    checked += 1
                    assert a.rep(qc) <= delta + 1e-9, (j, a.rep(qc), b.rep(qc))
        # least KL meeting the budget at the common frontier
    kls = []
    for inst in insts:
        if inst.rep(inst.pc) <= delta:
            kls.append(0.0)
            continue
        lo, hi = 0.0, 400.0
        if inst.rep(inst.ramp(hi)) > delta:
            kls.append(math.inf)
            continue
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if inst.rep(inst.ramp(mid)) > delta:
                lo = mid
            else:
                hi = mid
        kls.append(inst.kl(inst.ramp(hi)))
    assert checked > 0
    assert all(kls[i] <= kls[i + 1] + 1e-7 for i in range(len(kls) - 1)), kls


@slow
def test_library_divergence_falls_by_at_most_the_truncation_tolerance():
    """V.20(c)′: across a rising frontier at a positive strength the fall is bounded: "KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) +
    [ℒ_j(μ_j) − ℒ_j(Q_{λ_j})] ≤ KL(μ_{j+1} ‖ P) + gap_{𝒥_j}(λ_j, ς^c_{𝒥_j}) ≤ KL(μ_{j+1} ‖ P) + ε_tr" (Lean
    `PricedGrammars.Book.ChapterV.isBudgetedSweep_discreteRelEntropy_le_add_excess`, `PricedGrammars.Book.ChapterV.ratioCap_stageLaws_excess_le_stageGap`,
    `PricedGrammars.Book.ChapterV.ratioCap_stageLaws_discreteRelEntropy_le_succ_add`). The library installs `λ_hi` of a certified strength bracket and
    solves the law to a residual, so its reading of the chain carries the certified KL excess `λ_hi (N/n_j)(δ − ρ̲)`
    (V.27(e)) and the law-error bound `2ε` beside the gap; the frontier may fall as well as rise (V.30(d))."""
    chain = R.chain_of("lin2", 503)
    eta = 0.05  # lin2's ε_tr (conftest_l1)
    assert len(chain) >= 5
    for a, b in itertools.pairwise(chain):
        slack = a.kl_excess_bound + a.law_error_bound + b.law_error_bound + 1e-9
        assert a.truncation.within and a.truncation.gap <= eta
        assert a.relative_entropy <= b.relative_entropy + a.truncation.gap + slack
        assert a.relative_entropy <= b.relative_entropy + eta + slack


@pytest.mark.parametrize("make, budget, zeros, flat_frontiers", [(ternary, 0.05, 0, 1), (expression, 0.3, 2, 1)],
                         ids=["a frontier that stays", "a base that meets the budget"])
def test_library_divergence_nondecreasing_where_the_statement_applies(make, budget, zeros, flat_frontiers):
    """V.20(c): "KL(μ_{j+1} ‖ P) ≥ KL(μ_j ‖ P) whenever λ_j = 0 or 𝒥_{j+1} ≤ 𝒥_j" (with the same slack as above: the
    certified KL excess (V.27(e)) and the law-error bounds); no monotone KL is asserted otherwise. The two sweeps have a
    frontier that does not rise at a positive strength, and two stages at strength zero: the counts below are those of
    each kind, so that a premise which stops holding fails the test."""
    sw = Sweep(make(), budget=budget)
    sw.stage(100)
    pairs = list(itertools.pairwise(sw._stages))
    assert sum(a.strength == 0 for a, _ in pairs) >= zeros
    assert sum(b.frontier <= a.frontier for a, b in pairs) >= flat_frontiers
    for a, b in pairs:
        slack = a.kl_excess_bound + a.law_error_bound + b.law_error_bound + 1e-9
        assert slack < 1e-3
        if a.strength == 0 or b.frontier <= a.frontier:
            assert b.relative_entropy >= a.relative_entropy - slack


# ------------------------------------------------------------------------- the stage certificate (V.19)
from fractions import Fraction  # noqa: E402

from scfg.measure import WideningGrid, stage_certificate  # noqa: E402
from scfg.measure.stage_certificate import size_strata_array  # noqa: E402


@pytest.fixture(scope="module")
def lin():
    """S -> a S | b S | c at (1/4, 1/4, 1/2): every derivation of size n has probability 4^{-(n-1)}/2 and there
    are 2^{n-1} of them, so S_n(beta) = 2^{n-1} (4^{-(n-1)}/2)^beta and beta* = ln 2 / ln 4 = 1/2."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')
    return g.import_probabilities({"S": [0.25, 0.25, 0.5]})


def _log_size_strata(n, beta):
    return (n - 1) * math.log(2) - beta * ((n - 1) * math.log(4) + math.log(2))


def _log_nu(x):
    """ln nu(x), nu(x) = #{tau : P(tau) >= 1/x} = sum over n with 2 * 4^{n-1} <= x of 2^{n-1}."""
    count, n = 0, 1
    while 2 * 4 ** (n - 1) <= x:
        count += 2 ** (n - 1)
        n += 1
    return math.log(count) if count else -math.inf


@pytest.mark.parametrize("x", [2.0, 1e3, 1e6, 1e9, 1e12, 1e20])
@pytest.mark.parametrize("source", ["bracket", "stored"])
def test_certificate_is_a_counting_bound(lin, x, source):
    """V.19(a): 0 <= cert <= 1 and nu(x) >= x^cert, nu exact from the closed form."""
    c = stage_certificate(lin, x, source=source)
    assert 0.0 <= c.value <= 1.0
    assert c.value * math.log(x) <= _log_nu(x) or c.value == 0.0
    assert (c.tuple is None) == (c.value == 0.0)


def test_no_qualifying_tuple_claims_nothing(lin):
    """At a short horizon no tuple qualifies (or none is positive): the certificate is 0 and names no tuple."""
    for x in (2.0, 10.0, 100.0):
        c = stage_certificate(lin, x)
        assert c.value == 0.0 and c.tuple is None


@pytest.mark.parametrize("x", [1e6, 1e12])
def test_attaining_tuple_is_a_grid_tuple_and_its_exact_value_is_larger(lin, x):
    """V.19(a')(i), (iii): the reported tuple lies on the grid at x, passes the window, and its value computed from
    the closed-form size strata (plain floats) is at least the certified value."""
    c = stage_certificate(lin, x)
    t = c.tuple
    K, lnx = c.K, math.log(x)
    assert t is not None and c.value > 0
    assert 1 <= t.n <= c.N and t.n <= lnx / float(c.a_min)
    assert 0 < t.u < t.beta <= 1 and 0 < t.u_prime <= K and 0 < t.delta <= K
    assert c.a_min <= t.a <= c.a_max
    assert all((q * K).denominator == 1 for q in (t.beta, t.u, t.u_prime, t.a, t.delta))
    assert float((t.a + t.delta) * t.n) <= lnx
    b, u, up_, a, d, n = (float(v) for v in (t.beta, t.u, t.u_prime, t.a, t.delta, t.n))
    ls = _log_size_strata(n, b)
    ep = math.exp(-u * (a + d) * n + _log_size_strata(n, b - u) - ls)
    em = math.exp(up_ * (a - d) * n + _log_size_strata(n, b + up_) - ls)
    assert ep <= c.eps_plus * (1 + 1e-12) and em <= c.eps_minus * (1 + 1e-12)
    exact = (math.log(1 - ep - em) + ls + b * (a - d) * n) / lnx
    assert c.value <= exact + 1e-14
    assert exact - c.value < 1e-9


def test_size_strata_arrays_bracket_the_closed_form(lin):
    """V.19(a')(ii): the array from the lower rows rounded down lies below the size strata, the one from the upper rows
    rounded up above, at every size up to N and at orders j/K; and they are close (the rows are exact here)."""
    from scfg.bracket import row_bounds

    g = lin.grammar
    rb = row_bounds(lin)
    s = g.rule_positions[g.start]
    N, K = 60, 4
    from scfg.measure.stage_certificate import _Arith

    for j in range(1, K * (K + 1) + 1):
        beta = j / K
        lo = size_strata_array(g, _Arith(-1, True).power(rb.log_lo, j, K), N, s, -1)
        hi = size_strata_array(g, _Arith(+1, True).power(rb.log_hi, j, K), N, s, +1)
        assert lo[0] == -math.inf and hi[0] == -math.inf
        for n in range(1, N + 1):
            exact = _log_size_strata(n, beta)
            tol = 1e-13 * max(1.0, abs(exact))  # the closed form's own float error
            assert lo[n] <= exact + tol and exact - tol <= hi[n], (j, n, lo[n], exact, hi[n])
            assert hi[n] - lo[n] < 1e-9


@pytest.mark.parametrize("x", [1e6, 1e12])
def test_rounded_agrees_with_plain_floats(lin, x):
    """The safe-side evaluation is at most the plain float one (each step is the same float operation moved
    outward) and within rounding of it; the bracket rows and the stored rows agree as closely."""
    g = scfg.Grammar.load(str(pathlib.Path(__file__).resolve().parents[2] / "grammars" / "expr.json"))
    for p in (lin, g.price()):
        plain = stage_certificate(p, x, source="stored", rounded=False)
        law = stage_certificate(p, x, source="stored")
        brk = stage_certificate(p, x, source="bracket")
        assert law.value <= plain.value
        assert plain.value - law.value < 1e-9 and abs(brk.value - law.value) < 1e-9
        assert plain.value > 0


def test_a_finer_grid_never_certifies_less(lin):
    """The certificate is a maximum over the grid's qualifying tuples: a grid whose tuples contain another's (K = 2
    inside K = 4, one growth-rate interval) certifies at least as much, the shared tuples evaluated identically."""
    x = 1e12
    coarse = stage_certificate(lin, x, WideningGrid.fixed(2, 0.5, 4.0))
    fine = stage_certificate(lin, x, WideningGrid.fixed(4, 0.5, 4.0))
    assert coarse.value > 0 and fine.value >= coarse.value
    assert fine.qualifying >= coarse.qualifying


def test_the_counts_of_the_grid_and_the_size_strata(lin):
    """V.19(a')(i): at most N K^6 (floor(K(a_max - a_min)) + 1) tuples; V.19(a′)′: 2 N^2 ||G|| per order, K + K(K+1)
    orders (||G|| = 3 productions + 2 references here)."""
    x = 1e9
    c = stage_certificate(lin, x)
    K, N = c.K, c.N
    assert math.floor(math.log(x) / float(c.a_min)) == N
    assert c.grid_bound == N * K**6 * (math.floor((c.a_max - c.a_min) * K) + 1)
    assert c.qualifying <= c.evaluated <= c.grid_bound
    assert c.orders == K + K * (K + 1) and c.size_strata_ops == c.orders * 2 * N * N * 5
    assert WideningGrid().at(x)[:3] == (K, Fraction(1.0 / K), Fraction(float(K)))


def test_certificate_rises_toward_the_discovery_exponent_and_stays_below_the_count(lin):
    """V.19(b) is a limit (not tested); evidence: beta* = 1/2 here, and along the horizons the certificate rises,
    stays below ln nu(x)/ln x, and is a sizeable part of beta*."""
    gs = lin.discovery_exponent()
    assert abs(gs - 0.5) < 1e-9
    vals = []
    for x in (1e6, 1e12, 1e20):
        c = stage_certificate(lin, x)
        assert c.value <= _log_nu(x) / math.log(x)
        vals.append(c.value)
    assert vals[0] < vals[1] < vals[2] <= 0.5 and vals[2] > 0.3


@slow
def test_certificate_applies_to_a_stage_law():
    """V.20(b): a stage law of the sweep is a priced grammar the certificate applies to, from its bracket."""
    s = stage("lin2", 25)
    c = stage_certificate(s.priced, 1e9)
    plain = stage_certificate(s.priced, 1e9, source="stored", rounded=False)
    assert 0.0 <= c.value <= plain.value + 1e-9 and c.value <= 1.0
