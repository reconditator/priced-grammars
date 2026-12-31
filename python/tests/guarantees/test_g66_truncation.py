"""G66 -- truncating the ramp at the frontier.

Guarantee G66 (quoted):

    "Truncating the ramp at the frontier costs at most an explicit gap in the objective, and hence in relative
    entropy and total variation, bounded by a certificate computed from the base's order-two strata at or beyond
    the frontier and a bound on the run's density ratio there — the ramp's read from the sizes below the frontier; the
    certificate tends to zero as the frontier grows, so the frontier exists along the sweep."

Chapter 12: V.D16 (the tail-staleness certificate ς^c_𝒥(λ) = (N−1) κ^run (Σ_{n≥𝒥} S_n(2))^{1/2}, the truncation gap
gap_𝒥(λ, t) = 2λt + λ·min(2Λ_ℛ(e^{2λt} − 1), curv_𝒥(λ)(e^{2λt} − 1)²) with curv_𝒥(λ) = ((n_j − 1)/2) κ^cap_𝒥(λ)² Y_2(s),
the frontier), V.29 (a)-(c), V.28(d). The flat bases here are read at the exact measure: Λ_ℛ = 1.

Oracles (mine, `l1ramp`): the base's size law and its tail from my counting sequence and the flat parameter; the density ratio K
from the stage laws' class laws; the untruncated ramp Q_lambda (the family over every size below my horizon -- '𝒥 = H') by
my own solver of the stationarity identity; the tail staleness ς_{≥𝒥} = sup_{n>=𝒥} staleness_n(Q_lambda) from my staleness
(V.D14); the frozen ramp Q^{->𝒥} (factor frozen from 𝒥 on); the objective L_lambda and total variation of size laws (the
family agrees with P within every size, so TV of the laws = TV of the size laws).

Clauses: (1) the certificate and gap the library reports are the formulas of V.D16 (K from the history, tail from my
counting sequence); (2) gap <= eta at the frontier and the budget attainable there; the frontier is least among the two smaller
values I test; (3) V.29(a): the frozen ramp's density ratio against the untruncated ramp lies in [e^{-2 lambda ς_{≥𝒥}},
e^{2 lambda ς_{≥𝒥}}] and L(Q^{->𝒥}) - L(Q_lambda) <= g(lambda, ς_{≥𝒥}); (b) KL(Q_{lambda,𝒥} || Q_lambda) <= L(Q_{lambda,𝒥}) -
L(Q_lambda) <= g and TV <= sqrt(g/2); (c) ς_{≥𝒥} <= ς^c_𝒥; (4) the certificate and gap tend to zero as 𝒥 grows (the formulas
on my tail); the frontier may fall as well as rise along the sweep (V.30(d)), so only its existence is tested.
The 'untruncated' ramp is the ramp over sizes below 160 (flat size laws at x_U have a tail below 1e-14 beyond).
"""

import math

import l1oracle as L
import l1ramp as R
import numpy as np
import pytest
import scipy.optimize as so
from conftest_l1 import slow, sweep

from scfg import flat

CASES = [("lin2", 9, 0.05), ("lin2", 25, 0.05), ("cat", 9, 0.1)]
HBIG = {"lin2": 190, "cat": 190}


def gap(lam, s, curv=math.inf):
    """V.D16 at Lambda_R = 1: 2 lam s + lam min(2 (e^{2 lam s} - 1), curv (e^{2 lam s} - 1)^2); curv = inf is the first
    arm alone (an upper bound of the gap)."""
    if 2 * lam * s > 700:
        return math.inf
    e = math.expm1(2 * lam * s)
    return 2 * lam * s + lam * min(2 * e, curv * e * e)


class Ctx:
    """Everything about one stage of the library's sweep that my oracles need."""

    def __init__(self, name, count, delta):
        self.g, self.sw = sweep(name)
        self.delta = delta
        self.x = flat.unit_parameter(self.g)
        self.chain = R.chain_of(name, count)
        self.st = self.chain[-1]
        self.inst, self.ql = R.instance_of_stage(self.g, self.x, self.chain)
        self.lam = self.st.strength
        self.eta = self.sw_eta(name)

    @staticmethod
    def sw_eta(name):
        from conftest_l1 import INSTANCES

        return INSTANCES[name][2]

    def tail(self, frontier):
        i = self.inst
        return float(i.p[frontier : i.H + 1].sum())

    def K_hist(self):
        """max over the earlier stages of their largest density ratio q/p (my class laws)."""
        K = 0.0
        for k in range(len(self.chain) - 1):
            inst_i, ql_i = R.instance_of_stage(self.g, self.x, self.chain[: k + 1])
            K = max(K, float(np.max(ql_i / inst_i.pc)))
        return K

    def K(self):
        return max(math.exp(self.lam), self.K_hist())


_CTX = {}


def ctx(name, count, delta):
    if (name, count) not in _CTX:
        _CTX[(name, count)] = Ctx(name, count, delta)
    return _CTX[(name, count)]


# -------------------------------------------------------------------- (1)-(2): the certificate the library reports
@pytest.mark.parametrize("name,count,delta", CASES)
@slow
def test_certificate_is_the_formula_on_my_oracle(name, count, delta):
    """V.29's truncation certificate with the per-size bound of V.D16: K = max(min(e^lam, kappa_𝒥(lam), kappa°_𝒥(lam)), max_{i<j} max_{n>=𝒥} f_n/Z) with kappa_𝒥 the root
    of ln x = Psi_𝒥(lam, x) and kappa°_𝒥 the size bound min_{n<𝒥} e^{lam(h_n + (n_j-1)/d_n)}/p_n
    (MY Lambert W, MY root finding, q' = the stage's size law below 𝒥, h_n = history staleness, pi_n = S_n(2)/p_n)
    and sigma-hat' = (N-1) K sqrt(sum_{n>=𝒥} S_n(2)) with S_n(2) = p_n^2/d_n from my counting sequence. The library may use upper
    brackets (valid, larger): it must not fall below mine and must stay within 0.1 nats."""
    c = ctx(name, count, delta)
    st = c.st
    tr = st.truncation
    lK, lsig = R.truncation_certificate(c.inst, c.ql, c.lam)
    assert tr.log_density_ratio >= lK - 1e-9
    assert tr.log_density_ratio <= lK + 0.1
    assert tr.log_tail_staleness_bound >= lsig - 1e-9
    assert tr.log_tail_staleness_bound <= lsig + 0.1
    curv = R.curvature(c.inst, c.ql, c.lam)
    g_mine = gap(c.lam, math.exp(lsig), curv)
    assert tr.gap >= g_mine * (1 - 1e-9)
    assert tr.gap <= gap(c.lam, math.exp(lsig + 0.1), curv * math.exp(0.2)) * (1 + 1e-6)
    assert tr.tolerance == pytest.approx(c.eta)
    assert tr.gap <= tr.tolerance and tr.within
    assert g_mine <= c.eta  # and by MY certificate too


@pytest.mark.parametrize(
    "name,count,delta",
    [
        pytest.param("lin2", 9, 0.05),
        pytest.param("lin2", 25, 0.05),
        pytest.param("cat", 9, 0.1),
    ],
)
@slow
def test_certificate_tail_is_not_below_the_true_tail(name, count, delta):
    c = ctx(name, count, delta)
    lK, lsig = R.truncation_certificate(c.inst, c.ql, c.lam)
    assert c.st.truncation.log_tail_staleness_bound >= lsig - 1e-9


@pytest.mark.parametrize("name,count,delta", CASES)
@slow
def test_frontier_is_least_among_those_below_it(name, count, delta):
    """At 𝒥 - 1 and 𝒥 - 2, by MY ramp, MY strength search and MY certificate: the budget is unattainable or the
    gap exceeds eta."""
    c = ctx(name, count, delta)
    frontier = c.st.frontier
    for frontier_lower in (frontier - 1, frontier - 2):
        inst = R.Instance(c.inst.p, c.inst.logd, frontier_lower, c.inst.N, c.inst.draws, c.inst.history)
        def rep_at(lam):
            return inst.rep(inst.ramp(lam))
        if rep_at(400.0) > delta:
            continue  # budget not attainable in F_{𝒥'}: the frontier cannot be 𝒥'
        lam_p = so.brentq(lambda lam: rep_at(lam) - delta, 0.0, 400.0, xtol=1e-9) if rep_at(0.0) > delta else 0.0
        ql = inst.ramp(lam_p)
        lK, lsig = R.truncation_certificate(inst, ql, lam_p)
        assert gap(lam_p, math.exp(lsig), R.curvature(inst, ql, lam_p)) > c.eta, (frontier_lower, lam_p, lsig)


# ----------------------------------------------------------------------------- (3): the truncation bound itself
@pytest.mark.parametrize("name,count,delta", CASES)
@slow
def test_truncation_costs_at_most_the_gap(name, count, delta):
    """V.29(a)-(c) at the stage's own strength: untruncated ramp Q_lambda over every size below the horizon, the frozen
    ramp and the truncated ramp Q_{lambda,𝒥}."""
    c = ctx(name, count, delta)
    lam, frontier = c.lam, c.st.frontier
    H = max(HBIG[name], max(s.frontier for s in c.chain) + 80)
    p, _ = L.flat_size_law(c.g, c.x, H)
    logd, _ = L.log_counting_sequence(c.g, H)
    # the history on the long horizon (laws are the stages' own, converted with their own frontiers)
    hist = []
    for k in range(len(c.chain) - 1):
        s = c.chain[k]
        i_k = R.Instance(p, logd, s.frontier, s.last, s.draws, hist)
        hist = hist + [(i_k.law_from_class(np.asarray(s.member.class_law, dtype=float)), s.draws)]
    frontier_big = min(H - 5, max(3 * frontier, 150))
    big = R.Instance(p, logd, frontier_big, c.st.last, c.st.draws, hist)
    trunc = R.Instance(p, logd, frontier, c.st.last, c.st.draws, hist)
    q_un = big.ramp(lam)
    q_tr = np.asarray(c.st.member.class_law, dtype=float)
    law_un = big.law_from_class(q_un)
    law_tr = trunc.law_from_class(q_tr)
    L_un = big.lagrangian(q_un, lam)
    # objective of the truncated ramp, evaluated on the common (long) family: its size law as a member of F_big
    qtr_on_big = np.array([law_tr[n] for n in big.sizes[:-1]] + [law_tr[big.frontier : big.H + 1].sum()])
    qtr_on_big = qtr_on_big / qtr_on_big.sum()
    L_tr = big.lagrangian(qtr_on_big, lam)
    assert L_tr >= L_un - 1e-9  # the untruncated ramp minimises
    # the sigma-hat certificate from MY tail, and the gap
    sigma = math.exp(R.truncation_certificate(c.inst, c.ql, lam)[1])
    curv = R.curvature(c.inst, c.ql, lam)
    g_bound = gap(lam, sigma, curv)
    assert L_tr - L_un <= g_bound + 1e-12
    assert g_bound <= c.eta  # the truth test: true objective gap <= g(lam, sigma') <= eta
    # relative entropy and total variation (the laws agree within every size: TV of the size laws)
    kl = float(np.sum(law_tr[1:] * np.log(np.maximum(law_tr[1:], 1e-300) / np.maximum(law_un[1:], 1e-300))[:] * (law_tr[1:] > 0)))
    assert kl <= (L_tr - L_un) + 1e-9
    tv = 0.5 * float(np.sum(np.abs(law_tr - law_un)))
    assert tv <= math.sqrt(g_bound / 2) + 1e-12
    # (c): the tail staleness of the untruncated ramp is below the certificate
    stal = big.staleness_by_size(q_un)
    tail_staleness = float(np.max(stal[frontier:H]))
    assert tail_staleness <= sigma + 1e-12
    # (a): the frozen ramp's ratio to the untruncated ramp, and its objective
    f_un = np.exp(-lam * big.staleness_by_class(q_un))
    f_fz = f_un.copy()
    cut = int(np.searchsorted(big.sizes, frontier))
    f_fz[cut:] = f_un[cut]  # freeze the factor from 𝒥 on, at the first attainable size >= 𝒥
    q_fz = big.pc * f_fz
    q_fz /= q_fz.sum()
    dens = q_fz / q_un
    assert np.all(dens <= math.exp(2 * lam * tail_staleness) * (1 + 1e-9)) and np.all(dens >= math.exp(-2 * lam * tail_staleness) * (1 - 1e-9))
    assert big.lagrangian(q_fz, lam) - L_un <= gap(lam, tail_staleness, curv) + 1e-12


# -------------------------------------------------------------------- (4): the certificate vanishes, the frontier exists
@pytest.mark.parametrize("name,count,delta", CASES)
@slow
def test_certificate_and_gap_tend_to_zero_with_the_frontier(name, count, delta):
    c = ctx(name, count, delta)
    lam, N = c.lam, c.st.last
    K = math.exp(R.truncation_certificate(c.inst, c.ql, c.lam)[0])  # the stage's K, held fixed as 𝒥 grows
    i = c.inst
    def S2(frontier):
        return float(sum(i.p[n] ** 2 / math.exp(i.logd[n]) for n in range(frontier, i.H + 1) if i.p[n] > 0 and np.isfinite(i.logd[n])))
    frontiers = [5, 10, 20, 40, 80, 150]
    sig = [(N - 1) * K * math.sqrt(S2(frontier)) for frontier in frontiers]
    gaps = [gap(lam, s) for s in sig]  # the first arm alone: an upper bound of the gap, decreasing in 𝒥
    assert all(sig[i] >= sig[i + 1] for i in range(len(frontiers) - 1))
    assert all(gaps[i] >= gaps[i + 1] for i in range(len(frontiers) - 1))
    assert sig[-1] < 1e-6 and gaps[-1] < c.eta
    # the frontier exists along the sweep: every stage of the chain has a qualifying frontier (within eta)
    for s in c.chain:
        assert s.truncation.gap <= s.truncation.tolerance
        assert s.frontier >= 1


@slow
def test_frontier_qualifies_at_every_count_and_tolerance():
    """V.D16, V.30(d): every stage carries a qualifying frontier (gap within its tolerance), at a tight and a loose
    tolerance alike; "the frontier may fall as well as rise", so no monotonicity in the count or in eta is asserted."""
    from scfg.sweep import Sweep

    g, _ = sweep("lin2")
    for eta in (0.005, 0.5):
        sw = Sweep(g, budget=0.05, eta=eta)
        for count in (3, 9, 25):
            st = sw.stage(count)
            assert st.frontier >= 1 and st.truncation.within and st.truncation.gap <= eta
