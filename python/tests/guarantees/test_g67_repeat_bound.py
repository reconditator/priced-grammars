"""G67 -- the run-level repeat bound.

Guarantee G67 (quoted):

    "The expected number of repeats of a whole run is at most the sum of the stages' collision counts plus the
    cross-stage collision terms; for laws of the family each term is a sum over sizes of the base's order-two strata
    weighted by the stage factors, a finite computation; the collision bound is itself a repeat measure the sweep
    may run on, and a stage law meeting it meets the budget; the exact run-level repeat fraction is bracketed by it
    and by the occupancy bound."

Chapter 12: V.31 (a)-(c) ("the exact rep(N) lies between 𝔼[coll_N]/N from above and 1 − N^{-1} Σ_τ min(1, Σ_j n_j μ_j(τ))
from below"); V.D13(d) ("a pair ℛ̲ ≤ ℛ(N; Q) ≤ ℛ̄ computed under outward rounding"); the order-two size strata
S_n(2) = sum_{|t|=n} P(t)^2 (V.D13, II.D8, II.24).

Oracles (mine): (1) a NON-flat base, S -> a S | b S | c with rows (0.5, 0.2, 0.3): a derivation of size n is a word of
n-1 letters then c, P = 0.5^i 0.2^(n-1-i) 0.3, so the size law is p_n = 0.3 * 0.7^(n-1) and the order-two size stratum is
S_n(2) = 0.09 * 0.29^(n-1) in closed form, and the exact 𝔼 U(N) is a sum over (n, i) groups of C(n-1,i) equal terms; (2) the
flat base (uniform within size) via `l1oracle.Run`; (3) explicit enumeration of derivations for the cross collision
mass <mu, mu'> = sum_t mu(t) mu'(t) on laws of finite support.
Checks: the size strata of the library's tables against (1); the formula <Q,Q'> = sum_n q_n q'_n S_n(2)/p_n^2 against
enumeration; 𝔼[N - U(N)] <= 𝔼[coll_N] and the occupancy lower bound on the exact repeat fraction for random multi-stage
runs at both bases; the library's collision route and uniform route report exactly my bound (`RepeatReport.collision_bound`,
`value`); a strength found by the collision route meets the budget (my exact rep is below delta); the stages of the
library's sweep (`@slow`) satisfy the bracket.
"""

import math

import l1oracle as L
import l1ramp as R
import numpy as np
import pytest
from conftest_l1 import slow

import scfg
from scfg import flat
from scfg.counting import SizeTables
from scfg.sweep import ramp as RP

ROWS = np.array([0.5, 0.2, 0.3])
HN = 80  # horizon of the non-flat base; p_n = 0.3 * 0.7^(n-1) is below 1e-12 beyond


def nf_grammar():
    return scfg.Grammar.from_text('S -> "a" S | "b" S | "c"')


class NonFlat:
    """The non-flat base S -> a S | b S | c with rows (a, b, c); groups (n, i): i letters 'a'."""

    def __init__(self, a=0.5, b=0.2, c=0.3, H=HN):
        self.a, self.b, self.c, self.H = a, b, c, H
        self.p = np.zeros(H + 1)
        self.S2 = np.zeros(H + 1)
        for n in range(1, H + 1):
            self.p[n] = c * (a + b) ** (n - 1)
            self.S2[n] = c * c * (a * a + b * b) ** (n - 1)
        # groups
        ns, ps, cs = [], [], []
        for n in range(1, H + 1):
            for i in range(n):
                ns.append(n)
                ps.append(a**i * b ** (n - 1 - i) * c)
                cs.append(math.comb(n - 1, i))
        self.gn = np.array(ns)
        self.gP = np.array(ps)
        self.gC = np.array(cs, dtype=float)

    def mu(self, q):
        """per-group stage probability of a family member with size law q (array over 0..H)."""
        return q[self.gn] * self.gP / np.maximum(self.p[self.gn], 1e-300)

    def eu(self, laws, counts):
        s = np.zeros(len(self.gn))
        for q, k in zip(laws, counts):
            s += k * np.log1p(-np.minimum(self.mu(q), 1 - 1e-15))
        return float(np.sum(self.gC * (-np.expm1(s)))) + sum(k * (1 - q[: self.H + 1].sum()) for q, k in zip(laws, counts))

    def cross(self, q, q2):
        m = self.p > 0
        return float(np.sum(q[m] * q2[m] * self.S2[m] / self.p[m] ** 2))

    def coll(self, laws, counts):
        tot = 0.0
        for a, (qa, ka) in enumerate(zip(laws, counts)):
            tot += ka * (ka - 1) / 2 * self.cross(qa, qa)
            for b in range(a + 1, len(laws)):
                tot += ka * counts[b] * self.cross(qa, laws[b])
        return tot

    def occ(self, laws, counts):
        s = np.zeros(len(self.gn))
        for q, k in zip(laws, counts):
            s += k * self.mu(q)
        return float(np.sum(self.gC * np.minimum(1.0, s)))

    def rep(self, laws, counts):
        return 1 - self.eu(laws, counts) / sum(counts)


def random_member_law(inst, rng, spread=1.5):
    qc = inst.class_from_u(rng.normal(0, spread, inst.nc))
    return inst.law_from_class(qc), qc


# --------------------------------------------------------------------------------------------- the size strata
def test_library_size_strata_are_the_base_order_two_size_strata():
    """S_n(2), p_n and d_n of the library's tables on the non-flat base against my closed forms and enumeration."""
    g = nf_grammar()
    base = g.import_probabilities({"S": ROWS.tolist()})
    T = SizeTables.of(base, 30)
    nf = NonFlat(H=30)
    assert np.allclose(T.mass("S")[1:31], nf.p[1:31], rtol=1e-10)
    assert np.allclose(T.mass2("S")[1:31], nf.S2[1:31], rtol=1e-10)
    assert [int(v) for v in T.count("S")[1:10]] == [2 ** (n - 1) for n in range(1, 10)]
    # and by explicit enumeration of derivations (sizes <= 8)
    B = L.Brute(g)
    rows = L.prob_dict(base)
    for n in range(1, 9):
        ders = B.at_size(n)
        ps = np.array([L.p_derivation(g, s, rows) for s in ders])
        assert ps.sum() == pytest.approx(nf.p[n], rel=1e-10)
        assert (ps**2).sum() == pytest.approx(nf.S2[n], rel=1e-10)


def test_cross_collision_mass_formula_against_enumeration():
    """<Q,Q'> = sum_n q_n q'_n S_n(2)/p_n^2 for family members, by explicit enumeration (sizes <= 8, laws of finite
    support), at the non-flat and at the flat base."""
    g = nf_grammar()
    rng = np.random.default_rng(1)
    for base, rows, S2fun, pfun in (
        (g.import_probabilities({"S": ROWS.tolist()}), ROWS, None, None),
        (g.flat_base(), L.prob_dict(g.flat_base()), None, None),
    ):
        B = L.Brute(g)
        P = L.prob_dict(base)
        by_len = {n: np.array([L.p_derivation(g, s, P) for s in B.at_size(n)]) for n in range(1, 9)}
        q = np.zeros(9)
        q2 = np.zeros(9)
        q[1:] = rng.dirichlet(np.ones(8))
        q2[1:] = rng.dirichlet(np.ones(8))
        direct = sum(float(np.sum((q[n] * by_len[n] / by_len[n].sum()) * (q2[n] * by_len[n] / by_len[n].sum()))) for n in range(1, 9))
        formula = sum(q[n] * q2[n] * float(np.sum(by_len[n] ** 2)) / float(by_len[n].sum()) ** 2 for n in range(1, 9))
        assert direct == pytest.approx(formula, rel=1e-12)


# ------------------------------------------------------------------- (a), (c): 𝔼[N-U] <= 𝔼[coll], occupancy below
@pytest.mark.parametrize("seed", range(6))
def test_nonflat_base_collision_bound_and_occupancy_bracket(seed):
    """V.31(a),(c) at a non-flat base, random 3-stage runs with a saturated class: occ <= exact rep <= coll/N (a check
    of the statement on my own sums: no code of the package runs)."""
    nf = NonFlat()
    rng = np.random.default_rng(seed)
    laws, counts = [], []
    for j in range(3):
        frontier = int(rng.integers(6, 14))
        inst = R.Instance(nf.p, np.zeros(nf.H + 1), frontier, 1, 1)
        q, _ = random_member_law(inst, rng)
        laws.append(q)
        counts.append(int(rng.integers(3, 40)))
    N = sum(counts)
    eu = nf.eu(laws, counts)
    exact_repeats = N - eu
    coll = nf.coll(laws, counts)
    occ = nf.occ(laws, counts)
    assert exact_repeats <= coll + 1e-9
    assert exact_repeats >= N - occ - 1e-9
    assert coll < N * N  # nonvacuous: a real number
    # coll is the Sum_j C(n_j,2) <mu_j,mu_j> + Sum_{i<j} n_i n_j <mu_i,mu_j> by my formula, equal to the groups sum
    direct = 0.0
    mus = [nf.mu(q) for q in laws]
    for a in range(3):
        direct += counts[a] * (counts[a] - 1) / 2 * float(np.sum(nf.gC * mus[a] ** 2))
        for b in range(a + 1, 3):
            direct += counts[a] * counts[b] * float(np.sum(nf.gC * mus[a] * mus[b]))
    assert direct == pytest.approx(coll, rel=1e-9, abs=1e-12)


@pytest.mark.parametrize("seed", range(6))
def test_flat_base_collision_bound_and_occupancy_bracket(seed):
    """The same at the flat base (uniform within size): <Q,Q'> = sum_n q_n q'_n / d_n."""
    g = nf_grammar()
    x = flat.unit_parameter(g)
    H = 120
    p, _ = L.flat_size_law(g, x, H)
    logd, d = L.log_counting_sequence(g, H)
    run = L.Run(logd, H)
    rng = np.random.default_rng(seed)
    laws, counts = [], []
    for j in range(3):
        inst = R.Instance(p, logd, int(rng.integers(6, 16)), 1, 1)
        q, _ = random_member_law(inst, rng)
        laws.append(q)
        counts.append(int(rng.integers(3, 40)))
    N = sum(counts)
    rep = run.rep(laws, counts)
    S2_over_p2 = np.array([1.0 / d[n] if d[n] else 0.0 for n in range(H + 1)])  # S_n(2)/p_n^2 = 1/d_n at a uniform base
    def cross(a, b):
        return float(np.sum(a * b * S2_over_p2))
    coll = sum(counts[a] * (counts[a] - 1) / 2 * cross(laws[a], laws[a]) for a in range(3)) + sum(
        counts[a] * counts[b] * cross(laws[a], laws[b]) for a in range(3) for b in range(a + 1, 3)
    )
    occ = sum(float(d[n]) * min(1.0, sum(k * q[n] / float(d[n]) for q, k in zip(laws, counts))) for n in range(1, H + 1) if d[n])
    occ += sum(k * (1 - q.sum()) for q, k in zip(laws, counts))  # mass beyond the horizon, one draw per atom
    assert N * rep <= coll + 1e-9
    assert 1 - occ / N <= rep + 1e-9
    assert rep >= 0 and coll / N >= rep


# -------------------------------------------- the library's reports: collision route and uniform route (my bound)
def instance_nonflat(frontier=12, N=60, draws=60):
    g = nf_grammar()
    base = g.import_probabilities({"S": ROWS.tolist()})
    nf = NonFlat()
    inst = R.Instance(nf.p, np.zeros(nf.H + 1), frontier, N, draws)
    return g, base, nf, inst


def test_collision_route_reports_my_bound_and_it_bounds_the_exact_fraction():
    g, base, nf, inst = instance_nonflat()
    stal, cl = R.lib_context(base, inst, route="collision")
    for lam in (0.0, 1.0, 5.0):
        r = RP.solve_ramp(stal, lam)
        q = np.asarray(r.member.class_law, dtype=float)
        law = inst.law_from_class(q)
        coll = nf.coll([law], [inst.draws])
        rep_exact = nf.rep([law], [inst.draws])
        assert r.repeat.exact is False  # the collision route holds the bound against the budget
        assert r.repeat.collision_bound == pytest.approx(coll / inst.N, rel=1e-6)
        assert r.repeat.value == pytest.approx(coll / inst.N, rel=1e-6)
        assert rep_exact <= r.repeat.value + 1e-12  # the bound is an upper bound on the exact fraction
        assert rep_exact >= 1 - nf.occ([law], [inst.draws]) / inst.N - 1e-12
        # the library's occupancy bound at this non-uniform base: MY counting sequence form 1 − N^{-1}[Σ_n min(d_n, n_j q_n) +
        # beyond], below V.31(c)'s own expression and so below the exact fraction
        d = np.array([2.0 ** (n - 1) if n else 0.0 for n in range(nf.H + 1)])
        mine = 1 - (sum(min(d[n], inst.draws * law[n]) for n in range(1, nf.H + 1))
                    + inst.draws * (1 - law[1:].sum())) / inst.N
        assert r.repeat.occupancy_lower == pytest.approx(mine, rel=1e-6, abs=1e-12)
        assert r.repeat.occupancy_lower <= 1 - nf.occ([law], [inst.draws]) / inst.N + 1e-12
        assert r.repeat.occupancy_lower <= rep_exact


def test_a_strength_meeting_the_collision_bound_meets_the_budget():
    """V.31(c): the least strength at which 𝔼[coll]/N <= delta also has exact rep <= delta (my exact fraction)."""
    g, base, nf, inst = instance_nonflat()
    stal, cl = R.lib_context(base, inst, route="collision")
    delta = 0.3
    r = RP.strength(stal, delta)
    assert r is not None and r.strength > 0
    q = np.asarray(r.member.class_law, dtype=float)
    law = inst.law_from_class(q)
    assert nf.coll([law], [inst.draws]) / inst.N <= delta * (1 + 1e-6)
    assert nf.rep([law], [inst.draws]) <= delta
    # and it is the least strength meeting the BOUND: a smaller strength's bound exceeds delta
    r2 = RP.solve_ramp(stal, 0.9 * r.strength)
    q2 = inst.law_from_class(np.asarray(r2.member.class_law, dtype=float))
    assert nf.coll([q2], [inst.draws]) / inst.N > delta


def test_uniform_route_reports_the_collision_bound_and_the_exact_value_between_the_brackets():
    g = nf_grammar()
    base = g.flat_base()
    x = flat.unit_parameter(g)
    H = 160
    p, _ = L.flat_size_law(g, x, H)
    logd, d = L.log_counting_sequence(g, H)
    inst = R.Instance(p, logd, 14, 60, 60)
    stal, cl = R.lib_context(base, inst)
    run = L.Run(logd, H)
    for lam in (0.0, 2.0, 10.0):
        r = RP.solve_ramp(stal, lam)
        q = np.asarray(r.member.class_law, dtype=float)
        law = inst.law_from_class(q)
        rep = run.rep([law], [inst.draws])
        coll = sum(0.0 for _ in ()) + inst.draws * (inst.draws - 1) / 2 * float(np.sum(law * law * np.array([1.0 / d[n] if d[n] else 0.0 for n in range(H + 1)])))
        assert r.repeat.exact is True
        assert r.repeat.value == pytest.approx(rep, rel=1e-7)
        # V.D13(d): the bracket is rounded outward — strictly ordered, and MY exact value inside it
        assert r.repeat.lower < r.repeat.value and r.repeat.lower <= rep <= r.repeat.value
        assert r.repeat.occupancy_lower == r.repeat.lower
        assert r.repeat.collision_bound == pytest.approx(coll / inst.N, rel=1e-6)
        assert rep <= coll / inst.N + 1e-12


# ------------------------------------------------------------------- the stages of the library's sweep (slow)
@slow
@pytest.mark.parametrize("name,count", [("lin2", 25), ("cat", 9)])
def test_sweep_stages_satisfy_the_run_level_bracket(name, count):
    """Over the whole run through the stage's end (history included): my occupancy bound <= exact rep <= the library's
    reported collision bound = my 𝔼[coll_N]/N, at every stage of the chain."""
    g, _ = __import__("conftest_l1").sweep(name)
    x = flat.unit_parameter(g)
    chain = R.chain_of(name, count)
    for k in range(len(chain)):
        inst, ql = R.instance_of_stage(g, x, chain[: k + 1])
        st = chain[k]
        laws = [h for h, _ in inst.history] + [inst.law_from_class(ql)]
        counts = [c for _, c in inst.history] + [inst.draws]
        logd = inst.logd
        d = np.where(np.isfinite(logd), np.exp(np.minimum(logd, 700)), 0.0)
        inv = np.array([1.0 / d[n] if d[n] > 0 else 0.0 for n in range(inst.H + 1)])
        def cross(a, b):
            return float(np.sum(a * b * inv))
        coll = sum(counts[a] * (counts[a] - 1) / 2 * cross(laws[a], laws[a]) for a in range(len(laws))) + sum(
            counts[a] * counts[b] * cross(laws[a], laws[b]) for a in range(len(laws)) for b in range(a + 1, len(laws))
        )
        N = sum(counts)
        rep = inst.rep(ql)
        occ = sum(
            d[n] * min(1.0, sum(c * lw[n] / d[n] for lw, c in zip(laws, counts))) for n in range(1, inst.H + 1) if d[n] > 0
        )
        assert st.repeat.collision_bound == pytest.approx(coll / N, rel=1e-5)
        assert rep <= coll / N + 1e-12
        assert 1 - occ / N <= rep + 1e-12
        assert st.repeat.value == pytest.approx(rep, abs=1e-6)
