"""My own ramp / repeat-fraction oracle for the sweep guarantees (V.D13, V.D14, V.27, V.31), at a base uniform within
every size (the flat law), written from the definitions and independent of `scfg.sweep`.

An instance: the base's size law `p_n` and counting sequence logarithms `ln d_n` for n = 0..H, a frontier 𝒥, the saturated flag
(a class 𝒥 carrying all sizes >= 𝒥 when 𝒥 is finite and the grammar has larger derivations), the run's draw count N,
the current stage's draw count `n_j` and a history (laws as full arrays over n = 0..H, with draw counts).
"""

from __future__ import annotations

import l1oracle as L
import numpy as np
import scipy.optimize as so


class Instance:
    def __init__(self, p, logd, frontier, N, draws, history=(), saturated=True):
        self.p = np.asarray(p, dtype=float)
        self.logd = np.asarray(logd, dtype=float)
        self.H = len(p) - 1
        self.frontier = frontier
        self.N = N
        self.draws = draws
        self.history = list(history)  # [(law array over 0..H, draw count)]
        self.run = L.Run(self.logd, self.H)
        att = [n for n in range(1, frontier) if np.isfinite(self.logd[n]) and self.p[n] > 0]
        self.sizes = np.array(att + ([frontier] if saturated else []))
        self.saturated = saturated
        self.nc = len(self.sizes)
        self.tail = float(self.p[frontier : self.H + 1].sum()) if saturated else 0.0
        self.pc = np.array([self.p[n] for n in att] + ([self.tail] if saturated else []))
        self.w = (self.p[frontier : self.H + 1] / self.tail) if saturated else None

    # --- laws
    def law_from_class(self, qc):
        q = np.zeros(self.H + 1)
        nsat = self.nc - 1 if self.saturated else self.nc
        for c in range(nsat):
            q[self.sizes[c]] = qc[c]
        if self.saturated:
            q[self.frontier : self.H + 1] = qc[-1] * self.w
        return q

    def class_from_u(self, u):
        z = np.log(self.pc) + u
        z = z - z.max()
        q = np.exp(z)
        return q / q.sum()

    # --- staleness (V.D14) and the objective
    def staleness_by_size(self, qc):
        q = self.law_from_class(qc)
        laws = [h for h, _ in self.history] + [q]
        counts = [k for _, k in self.history] + [self.draws]
        return self.run.staleness(laws, counts, len(laws) - 1)

    def staleness_by_class(self, qc):
        s = self.staleness_by_size(qc)
        nsat = self.nc - 1 if self.saturated else self.nc
        out = np.array([s[self.sizes[c]] for c in range(nsat)])
        if self.saturated:
            out = np.append(out, float(np.sum(self.w * s[self.frontier : self.H + 1])))
        return out

    def rep(self, qc):
        laws = [h for h, _ in self.history] + [self.law_from_class(qc)]
        counts = [k for _, k in self.history] + [self.draws]
        return self.run.rep(laws, counts)

    def kl(self, qc):
        qc = np.asarray(qc)
        m = qc > 0
        return float(np.sum(qc[m] * np.log(qc[m] / self.pc[m])))

    def lagrangian(self, qc, lam):
        return self.kl(qc) + lam * self.N * self.rep(qc) / self.draws

    # --- the ramp
    def ramp(self, lam, u0=None):
        """The class law of Q_{lam,𝒥} by solving the stationarity identity u = -lam * staleness(q(u))."""
        if lam == 0:
            return self.pc.copy()
        if u0 is None:
            u0 = -lam * self.staleness_by_class(self.pc)

        def F(u):
            return u + lam * self.staleness_by_class(self.class_from_u(u))

        sol = so.root(F, u0, method="hybr", tol=1e-13)
        u = sol.x
        # polish by damped iteration if hybr stalls
        if not sol.success or np.max(np.abs(F(u))) > 1e-9:
            for _ in range(4000):
                u = 0.5 * u + 0.5 * (-lam * self.staleness_by_class(self.class_from_u(u)))
        assert np.max(np.abs(F(u))) < 1e-8, "my ramp did not converge"
        return self.class_from_u(u)


def chain_of(name, count):
    """The stages 0..j of instance `name` through the stage containing `count`, oldest first (cached sweep)."""
    from conftest_l1 import stage

    out = [stage(name, count)]
    while out[0].first > 1:
        out.insert(0, stage(name, out[0].first - 1))
    return out


def instance_of_stage(g, x, stages, H=None):
    """My Instance for the LAST stage of `stages` (history = the earlier ones, from their library class laws), and
    the library's class law of the last stage in my class order."""
    H = H or max(max(s.frontier for s in stages) + 80, 220)
    p, _ = L.flat_size_law(g, x, H)
    logd, _ = L.log_counting_sequence(g, H)
    hist = []
    for s in stages[:-1]:
        inst = Instance(p, logd, s.frontier, s.last, s.draws, hist)
        hist = hist + [(inst.law_from_class(np.asarray(s.member.class_law, dtype=float)), s.draws)]
    last = stages[-1]
    inst = Instance(p, logd, last.frontier, last.last, last.draws, hist)
    return inst, np.asarray(last.member.class_law, dtype=float)


def make_classes(Classes, inst):
    """`Classes` with MY class masses."""
    return Classes(frontier=inst.frontier, sizes=inst.sizes.copy(), saturated=inst.saturated, log_mass=np.log(inst.pc))


def lib_context(base, inst, history_members=(), route="uniform"):
    """The library's staleness object for my Instance: classes and masses are MINE; the tables are the library's.
    `history_members` = [(Member, draws)] built by the caller (library Member type). route: 'uniform' | 'collision'."""
    from scfg.counting import SizeTables
    from scfg.sweep.family import Classes
    from scfg.sweep.staleness import CollisionStaleness, Context, UniformStaleness

    T = SizeTables.of(base, inst.H)
    classes = make_classes(Classes, inst)
    ctx = Context(tables=T, classes=classes, N=inst.N, draws=inst.draws, history=tuple(history_members), horizon=inst.H)
    return (UniformStaleness(ctx) if route == "uniform" else CollisionStaleness(ctx)), classes


def history_member(inst_i, classes_i, f):
    """A library Member of F_𝒥(P) with class factors f (my choice) and its full law array for my history."""
    from scfg.sweep.family import Member

    pc = inst_i.pc
    Z = float(np.sum(pc * f))
    mem = Member(classes_i, np.log(f), np.log(Z))
    qc = pc * f / Z
    return mem, inst_i.law_from_class(qc)


class RunOfChain:
    """𝔼 U(N) of the library's run at the flat base, for any N up to the chain's last count, from my oracles."""

    def __init__(self, g, x, chain, H=None):
        self.chain = chain
        H = H or max(max(s.frontier for s in chain) + 80, 220)
        self.p, self.d = L.flat_size_law(g, x, H)
        self.logd, _ = L.log_counting_sequence(g, H)
        self.H = H
        self.run = L.Run(self.logd, H)
        self.laws = []
        hist = []
        for s in chain:
            inst = Instance(self.p, self.logd, s.frontier, s.last, s.draws, hist)
            law = inst.law_from_class(np.asarray(s.member.class_law, dtype=float))
            self.laws.append(law)
            hist = hist + [(law, s.draws)]
        self.dd = np.where(np.isfinite(self.logd), np.exp(np.minimum(self.logd, 700)), 0.0)

    def counts_at(self, N):
        out = []
        for s in self.chain:
            out.append(max(0, min(N, s.last) - (s.first - 1)))
        return out

    def eu(self, N):
        cs = self.counts_at(N)
        laws = [l for l, c in zip(self.laws, cs) if c > 0]
        cs = [c for c in cs if c > 0]
        return self.run.eu(laws, cs)

    def nu(self, k, x):
        """nu_{mu_k}(x) = #{t : mu_k(t) >= 1/x}: every derivation of size n has probability q_n/d_n."""
        q = self.laws[k]
        return float(sum(self.dd[n] for n in range(1, self.H + 1) if self.dd[n] > 0 and self.dd[n] <= x * q[n]))


# ------------------------------------------------------------- the truncation certificate (V.29), my own oracle
def lambert_w(z):
    """Principal Lambert W for z >= 0 (my own Halley iteration)."""
    import math

    if z == 0:
        return 0.0
    w = math.log1p(z) if z < 3 else math.log(z) - math.log(math.log(z))
    for _ in range(100):
        ew = math.exp(w)
        f = w * ew - z
        step = f / (ew * (w + 1) - (w + 2) * f / (2 * w + 2))
        w -= step
        if abs(step) < 1e-14 * max(1.0, abs(w)):
            break
    return w


def kappa(inst, ql, lam, hist_only_stal=None):
    """kappa_𝒥(lambda): the root x >= 1 of ln x = Psi_𝒥(lambda, x), from the stage's size law below 𝒥 (q'),
    the history staleness h_n, pi_n = S_n(2)/p_n = p_n/d_n (uniform base) and n_j."""
    import math

    frontier = inst.frontier
    ns = [int(n) for n in inst.sizes if n < frontier]
    if not ns:
        return math.exp(lam)
    qc = np.asarray(ql, dtype=float)[: len(ns)]
    qp = qc / qc.sum()
    pn = np.array([inst.p[n] for n in ns])
    dn = np.array([np.exp(inst.logd[n]) for n in ns])
    pi = pn / dn
    laws = [h for h, _ in inst.history]
    counts = [c for _, c in inst.history]
    if laws:
        hs = inst.run.staleness(laws, counts, len(laws))  # no current-stage term
        h = np.array([hs[n] for n in ns])
    else:
        h = np.zeros(len(ns))
    kl = float(np.sum(qp * np.log(qp / pn)))
    nj = inst.draws

    def psi(lx):
        x = math.exp(lx)
        s = 0.0
        for q, hh, pp in zip(qp, h, pi):
            arg = lam * (nj - 1) * pp * x * math.exp(-lam * hh)
            s += q * (lam * hh + lambert_w(arg))
        return kl + s

    lo, hi = 0.0, 1.0
    def f(lx):
        return lx - psi(lx)
    while f(hi) < 0:
        hi *= 2
        if hi > 1e6:
            return math.inf
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return math.exp(0.5 * (lo + hi))


def log_size_bound(inst, lam):
    """ln kappa°_𝒥(lambda) (V.D16, the per-size bound): min over the attainable n < 𝒥 of -ln p_n + lambda (h_n + (n_j - 1) pi_n/p_n),
    pi_n/p_n = S_n(2)/p_n^2 = 1/d_n at a uniform base, h_n the history staleness; inf when no such n."""
    import math

    ns = [int(n) for n in inst.sizes if n < inst.frontier]
    if not ns:
        return math.inf
    laws = [h for h, _ in inst.history]
    counts = [c for _, c in inst.history]
    hs = inst.run.staleness(laws, counts, len(laws)) if laws else None
    best = math.inf
    for n in ns:
        h = float(hs[n]) if hs is not None else 0.0
        best = min(best, -math.log(inst.p[n]) + lam * (h + (inst.draws - 1) * math.exp(-inst.logd[n])))
    return best


def log_kappa_cap(inst, ql, lam):
    """ln kappa^cap_𝒥(lambda) = ln min(e^{lambda Lambda}, kappa_𝒥, kappa°_𝒥) at the exact measure (Lambda = 1), V.D16."""
    import math

    return min(lam, math.log(kappa(inst, ql, lam)), log_size_bound(inst, lam))


def curvature(inst, ql, lam):
    """curv_𝒥(lambda) = ((n_j - 1)/2) kappa^cap_𝒥(lambda)^2 Y_2(s) (V.D16), Y_2(s) = sum_n S_n(2) = sum_n p_n^2/d_n at a
    uniform base, from MY tables to the instance's horizon (the tail beyond it below the float range here)."""
    import math

    ok = np.isfinite(inst.logd) & (inst.p > 0)
    Y2 = float(np.sum(inst.p[ok] ** 2 * np.exp(-inst.logd[ok])))
    return (inst.draws - 1) / 2 * math.exp(2 * log_kappa_cap(inst, ql, lam)) * Y2


def truncation_certificate(inst, ql, lam, chain_laws_hist=None):
    """(ln K, ln sigma-hat') of the truncation certificate (V.29) with the per-size bound (V.D16) for my Instance of a stage with library class law ql: the ramp's arm
    is min(e^lam, kappa_𝒥, kappa°_𝒥)."""
    import math

    frontier, N = inst.frontier, inst.N
    K = min(math.exp(lam), kappa(inst, ql, lam), math.exp(min(log_size_bound(inst, lam), 700.0)))
    for h, _ in inst.history:  # max_{n >= 𝒥} f_n/Z = q_n/p_n of the history laws
        sl = slice(frontier, inst.H + 1)
        m = inst.p[sl] > 0
        if m.any():
            K = max(K, float(np.max(h[sl][m] / inst.p[sl][m])))
    pp = inst.p[frontier : inst.H + 1]
    dd = np.exp(np.minimum(inst.logd[frontier : inst.H + 1], 700))
    ok = np.isfinite(dd) & (dd > 0) & (pp > 0)
    S2tail = float(np.sum(pp[ok] ** 2 / dd[ok]))  # sum_{n>=𝒥} S_n(2), S_n(2) = p_n^2/d_n
    lsig = math.log(N - 1) + math.log(K) + 0.5 * math.log(S2tail)
    return math.log(K), lsig


def my_expected_size(base, st, H=None):
    """𝔼|t| of a stage law from MY reading of V.D17: sum over the classes below 𝒥 of n q_n, plus the saturated class's
    mass times the base's conditional mean size beyond 𝒥 (the library's size tables supply p_n)."""
    from scfg.counting import SizeTables

    frontier = st.frontier
    H = H or max(frontier + 300, 500)
    T = SizeTables.of(base, H)
    s = base.grammar.rules[base.grammar.start_index]
    p = np.asarray(T.mass(s), dtype=float)
    cl = np.asarray(st.member.class_law, dtype=float)
    sizes = np.asarray(st.member.classes.sizes)
    sat = bool(st.member.classes.saturated)
    nsat = len(sizes) - 1 if sat else len(sizes)
    e = float(sum(int(sizes[c]) * cl[c] for c in range(nsat)))
    if sat:
        n = np.arange(frontier, H + 1)
        e += float(cl[-1] * np.sum(n * p[frontier : H + 1]) / np.sum(p[frontier : H + 1]))
    return e
