"""An independent oracle for the L3 (safe moves, estimation, targets) guarantee tests.

Written from the statements of Chapters 1, 2, 10 and 11 and II.38-II.39 (Chapter 9) only; it builds on `oracle.py` and
`moracle.py` and never calls a routine of `scfg.moves`, `scfg.estimation` or `scfg.target`. Contents:

* a seeded SAMPLER of derivations from the rows of a law (my own, so a corpus does not depend on the library's);
  per-derivation sums `cnt_tau` (production counts) and `T_tau` (subtree charge pooled per rule);
* the share map at counts (VI.D4), the count system (VI.1), the plug-in and pooled estimators (VI.D5), the pseudo-count
  prior (VI.D16) written out in plain linear algebra;
* gauge-fixed logit coordinates for shares, the expected log-likelihood and its Hessian (the Fisher information, by
  finite differences), and the delta-method covariances of the plug-in estimator (VI.6, VI.7);
* expected uses, the count function `D(N)` (VI.D17), reduced costs of refusal certificates, a convex solver for the
  closest law (SLSQP) and a feasibility LP for count conditions;
* finishing selections and the witness share `theta_m` (III.D11), the structural bound `B` (I.D9).

Conventions as in `oracle.py`: rules and productions in the grammar's order, arrays over productions.
"""

from __future__ import annotations

import bisect
import itertools
import random

import moracle as MO
import numpy as np
import oracle as O

from scfg import Derivation


# ------------------------------------------------------------------------------------------ instances
def pindex(g):
    return {(pr.rule, pr.index): i for i, pr in enumerate(g.productions)}


def rows_of(g):
    return [np.flatnonzero(g.prod_rule == r) for r in range(len(g.n))]


def pricing(g, seed, spread=1.0, lo=0.2, hi=5.0, equal=False):
    """(priced, gamma, m): a random positive charge and random shares (seeded), library-priced."""
    rng = np.random.default_rng([seed, 77, len(g.productions)])
    gamma = O.random_charge(g, rng, lo, hi)
    m = np.ones(len(gamma)) if equal else O.random_shares(g, rng, spread)
    return g.price(charge=gamma, shares=m), gamma, m


def own(g, gamma, m):
    """(Γ̄, P, Γ̄(·), M, rho) by my own solve."""
    gbar = O.solve_fixed_point(g, gamma, m)
    P, gbar_prod = O.output(g, gamma, m, gbar)
    M = O.mean_matrix(g, P)
    return gbar, P, gbar_prod, M, O.rho(M)


def start(g):
    return g.start_index


def visits(g, P):
    return MO.visits_oracle(g, O.mean_matrix(g, P), g.start_index)


def uses(g, P):
    """Expected uses per derivation from the start: U(p) = v_s(R) P(p|R)."""
    return visits(g, P)[g.prod_rule] * P


def kl(g, P, Q):
    """KL_s(P || Q) = sum_R v_s(R) sum_p P(p|R) ln(P/Q) (II.28), rows of two laws."""
    v = visits(g, P)
    t = np.where(P > 0, P * np.log(np.where(P > 0, P, 1.0) / Q), 0.0)
    return float(np.sum(v[g.prod_rule] * t))


# ----------------------------------------------------------------------------------------------- sampler
def draw_corpus(g, P, n, seed, gamma=None, start_rule=None):
    """n independent derivations from the start under rows P (my own sampler).
    Returns (trees, cnt (n,nprod), T (n,nR)): the per-tree production counts and the per-tree subtree charge pooled
    per rule (T[i,S] = sum over S-nodes of the accumulated charge of the subtree there)."""
    rnd = random.Random(seed)
    nR, nP = len(g.n), len(g.productions)
    idx = rows_of(g)
    cum = [list(np.cumsum(P[ix])) for ix in idx]
    tot = [c[-1] for c in cum]
    prods = g.productions
    ch = [[g.rule_index(x) for x in pr.refs] for pr in prods]
    gam = np.zeros(nP) if gamma is None else np.asarray(gamma, dtype=float)
    cnt = np.zeros((n, nP))
    T = np.zeros((n, nR))
    s = g.start_index if start_rule is None else start_rule

    def build(R, row):
        k = bisect.bisect_right(cum[R], rnd.random() * tot[R])
        k = min(k, len(idx[R]) - 1)
        p = int(idx[R][k])
        cnt[row, p] += 1
        kids = []
        ch_charge = 0.0
        for S in ch[p]:
            d, c = build(S, row)
            kids.append(d)
            ch_charge += c
        acc = gam[p] + ch_charge
        T[row, R] += acc
        return Derivation(prods[p], tuple(kids)), acc

    trees = [build(s, i)[0] for i in range(n)]
    return trees, cnt, T


def counts_of(g, trees, omega=None):
    """cnt(p) = sum_i omega_i #nodes of tau_i applying p."""
    pi = pindex(g)
    out = np.zeros(len(g.productions))
    for i, t in enumerate(trees):
        w = 1.0 if omega is None else omega[i]
        for nd in t.nodes():
            out[pi[(nd.production.rule, nd.production.index)]] += w
    return out


# --------------------------------------------------------------------------------- the share map at counts
def count_system(g, gamma, N):
    """VI.D3: Γ̄_N on the visited rules solves N(R) x(R) = sum_{p in R} N(p) γ_x(p). Returns Γ̄_N (zero off the visited
    rules) and the visited mask."""
    nR = len(g.n)
    NR = np.bincount(g.prod_rule, N, minlength=nR)
    vis = NR > 0
    MN = np.zeros((nR, nR))
    np.add.at(MN, g.prod_rule, N[:, None] * g.C)
    MN = MN / np.where(vis, NR, 1.0)[:, None]
    dN = np.bincount(g.prod_rule, N * gamma, minlength=nR) / np.where(vis, NR, 1.0)
    gbar_N = np.zeros(nR)
    ix = np.flatnonzero(vis)
    gbar_N[ix] = np.linalg.solve(np.eye(len(ix)) - MN[np.ix_(ix, ix)], dN[ix])
    return gbar_N, vis


def share_map(g, gamma, N, x, m0):
    """VI.D4: m_p = n_R N(p) γ_x(p) / sum_q N(q) γ_x(q) at the rules with N(R) > 0, m0 elsewhere."""
    gamma_x = gamma + g.C @ x
    num = N * gamma_x
    den = np.bincount(g.prod_rule, num, minlength=len(g.n))
    m = np.where(den[g.prod_rule] > 0, g.n[g.prod_rule] * num / np.where(den > 0, den, 1.0)[g.prod_rule], m0)
    return m


def plugin_shares(g, gamma, N, m0):
    gbar_N, _ = count_system(g, gamma, N)
    return share_map(g, gamma, N, gbar_N, m0)


def pooled_shares(g, gamma, cnt, T, m0):
    """VI.D5: the pooled estimator from pooled counts cnt (nprod) and pooled subtree charge T (nR)."""
    cR = np.bincount(g.prod_rule, cnt, minlength=len(g.n))
    Wh = np.where(cR > 0, T / np.where(cR > 0, cR, 1.0), 0.0)
    return share_map(g, gamma, cnt, Wh, m0)


def zero_safe_pricing(g, gamma, m):
    """(Γ̄, P) for a closed share vector (zeros allowed) whose support is productive: the same fixed point."""
    gbar = O.solve_fixed_point(g, gamma, np.maximum(m, 0.0)) if np.all(m > 0) else _solve_closed(g, gamma, m)
    P, _ = O.output(g, gamma, m, gbar)
    return gbar, P


def _solve_closed(g, gamma, m):
    nR = len(g.n)
    x = np.full(nR, 1.0)
    for _ in range(100000):
        gamma_x = O.through_of(g, gamma, x)
        s = np.bincount(g.prod_rule, m / gamma_x, minlength=nR)
        new = g.n / s
        if np.max(np.abs(new - x) / new) < 1e-15:
            x = new
            break
        x = new
    return x


def finite_loglik(P, cnt):
    """sum_p cnt(p) ln P(p) with 0 ln 0 = 0 (a zero row entry with positive count gives -inf)."""
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(cnt > 0, cnt * np.log(P), 0.0)
    return float(t.sum())


# ------------------------------------------------------------------------------------------ share vectors
def is_share_vector(g, m, tol=1e-9):
    if np.any(m < -tol):
        return False
    s = np.bincount(g.prod_rule, m, minlength=len(g.n))
    return bool(np.max(np.abs(s - g.n)) < tol * max(1.0, g.n.max()))


# --------------------------------------------------------------------------- gauge-fixed logit coordinates
def free_productions(g):
    """Production indices that carry a free logit: every production but the last of each rule with n_R > 1."""
    out = []
    for ix in rows_of(g):
        if len(ix) > 1:
            out += list(ix[:-1])
    return np.array(out, dtype=int)


def u_of_m(g, m):
    """u_p = ln(m_p / m_last(R)) at the free productions."""
    last = {}
    for ix in rows_of(g):
        for p in ix:
            last[p] = ix[-1]
    fs = free_productions(g)
    return np.array([np.log(m[p] / m[last[p]]) for p in fs])


def m_of_u(g, u):
    fs = free_productions(g)
    e = np.zeros(len(g.productions))
    pos = {p: i for i, p in enumerate(fs)}
    for ix in rows_of(g):
        for p in ix:
            e[p] = np.exp(u[pos[p]]) if p in pos else 1.0
    return O.normalise_shares(g, e)


def theta_of_P(g, P):
    """Free coordinates of a law: every production but the last of each multi-production rule."""
    return P[free_productions(g)]


def P_of_theta(g, th, template):
    P = template.copy()
    fs = free_productions(g)
    P[fs] = th
    for ix in rows_of(g):
        if len(ix) > 1:
            P[ix[-1]] = 1.0 - P[ix[:-1]].sum()
    return P


def jac(f, x, h=1e-6):
    """Central-difference Jacobian of a vector function."""
    x = np.asarray(x, dtype=float)
    cols = []
    for i in range(len(x)):
        e = np.zeros(len(x))
        e[i] = h * max(1.0, abs(x[i]))
        cols.append((f(x + e) - f(x - e)) / (2 * e[i]))
    return np.array(cols).T


def sigma_theta(g, P):
    """Asymptotic covariance of the count-ratio estimate of the free coordinates theta (block diagonal):
    per rule (Diag(q) - q q^T)[:k-1,:k-1] / v_s(R)."""
    v = visits(g, P)
    fs = free_productions(g)
    S = np.zeros((len(fs), len(fs)))
    pos = {p: i for i, p in enumerate(fs)}
    for R, ix in enumerate(rows_of(g)):
        if len(ix) < 2:
            continue
        q = P[ix]
        B = (np.diag(q) - np.outer(q, q))[:-1, :-1] / v[R]
        ii = [pos[p] for p in ix[:-1]]
        S[np.ix_(ii, ii)] = B
    return S


def sigma_plugin_u(g, gamma, m):
    """Delta-method limit covariance of sqrt(n)(u_hat - u*) for the plug-in estimator, in gauge-fixed logits."""
    gbar, P, gbar_prod, M, r = own(g, gamma, m)
    th0 = theta_of_P(g, P)

    def u_of_theta(th):
        Q = P_of_theta(g, th, P)
        return u_of_m(g, O.read_off(g, gamma, Q))

    J = jac(u_of_theta, th0, 1e-6)
    return J @ sigma_theta(g, P) @ J.T, J


def fisher_u(g, gamma, m, h=1e-3):
    """The Fisher information in gauge-fixed logits: minus the Hessian of f(u') = sum_p U(p) ln P_{u'}(p|R) at the
    truth (U the expected uses at the truth fixed), by central second differences."""
    gbar, P, gbar_prod, M, r = own(g, gamma, m)
    U = uses(g, P)
    u0 = u_of_m(g, m)

    def f(u):
        mm = m_of_u(g, u)
        Wm = O.solve_fixed_point(g, gamma, mm)
        Pm, _ = O.output(g, gamma, mm, Wm)
        return float(U @ np.log(Pm))

    d = len(u0)
    H = np.zeros((d, d))
    f0 = f(u0)
    for i in range(d):
        ei = np.zeros(d)
        ei[i] = h
        H[i, i] = (f(u0 + ei) - 2 * f0 + f(u0 - ei)) / h**2
        for j in range(i + 1, d):
            ej = np.zeros(d)
            ej[j] = h
            H[i, j] = H[j, i] = (f(u0 + ei + ej) - f(u0 + ei - ej) - f(u0 - ei + ej) + f(u0 - ei - ej)) / (4 * h * h)
    return -H


# ------------------------------------------------------------------------------- finishing selections, B
def finishing_selections(g):
    """Every selection (one production per rule) whose chosen productions terminate from every rule
    (the rule graph of the chosen productions is acyclic). Yields arrays of production indices per rule."""
    rows = rows_of(g)
    nR = len(g.n)
    for choice in itertools.product(*[list(ix) for ix in rows]):
        # acyclic?
        edges = [set(np.flatnonzero(g.C[p] > 0)) for p in choice]
        state = [0] * nR
        ok = True

        def dfs(r):
            nonlocal ok
            state[r] = 1
            for s in edges[r]:
                if state[s] == 1:
                    ok = False
                    return
                if state[s] == 0:
                    dfs(s)
                    if not ok:
                        return
            state[r] = 2

        for r in range(nR):
            if state[r] == 0:
                dfs(r)
            if not ok:
                break
        if ok:
            yield np.array(choice)


def productive_depth(g):
    """I.D1's productive depth by stages: depth 1 = a rule with a production referencing nothing; depth k + 1 = a rule
    not yet staged with a production all of whose references have depth <= k. Unproductive rules get no depth (inf)."""
    nR = len(g.n)
    depth = np.full(nR, np.inf)
    k = 0
    while True:
        k += 1
        new = [r for r in range(nR) if not np.isfinite(depth[r]) and any(
            all(depth[s] < k for s in np.flatnonzero(g.C[p] > 0)) for p in np.flatnonzero(g.prod_rule == r))]
        if not new:
            return depth
        depth[new] = k


def depth_lowering_productions(g):
    """Per rule, its depth-lowering productions (III.D11, the Lean's `IsWitnessProduction`): every rule the production
    references is productive and of strictly smaller productive depth than the rule."""
    d = productive_depth(g)
    return [[p for p in np.flatnonzero(g.prod_rule == r) if all(d[s] < d[r] for s in np.flatnonzero(g.C[p] > 0))]
            for r in range(len(g.n))]


def depth_lowering_selections(g):
    """Every depth-lowering choice (the Lean's `IsWitnessChoice`): one depth-lowering production per rule. Each is a
    finishing selection (depth falls along it)."""
    for choice in itertools.product(*depth_lowering_productions(g)):
        yield np.array(choice)


def witness_share(g, m):
    """theta_m = m^wit_m of III.D11 (the Lean's `Skeleton.witnessShare`): the max over DEPTH-LOWERING choices of
    min_R m_{c(R)}/n_R, which is min_R max_{p depth-lowering at R} m_p/n_R (the choice is free rule by rule)."""
    rows = depth_lowering_productions(g)
    assert all(rows), "a productive skeleton has a depth-lowering production at every rule"
    return float(min(max(m[p] for p in rows[r]) / g.n[r] for r in range(len(g.n))))


def finishing_witness_share(g, m):
    """The max over every FINISHING selection of min_R m_{p_R}/n_R: at least `witness_share`, and NOT the quantity
    VI.26(b) is proved for; kept only to show the two differ."""
    best = 0.0
    for sel in finishing_selections(g):
        best = max(best, float(np.min(m[sel] / g.n)))
    return best


def structural_bound(g, gamma, m, sel):
    """bnd_{γ,m}(R) of I.D9 along the selection `sel` (rules solved by iteration along the acyclic selection)."""
    nR = len(g.n)
    B = np.zeros(nR)
    for _ in range(nR + 2):
        for r in range(nR):
            p = sel[r]
            B[r] = g.n[r] / m[p] * (gamma[p] + g.C[p] @ B)
    return B


def delta_ret(t, nV):
    """The retirement margin of VI.D7: 1 - (1 - t^|V|)^(1/|V|)."""
    return 1.0 - (1.0 - t**nV) ** (1.0 / nV)


# ----------------------------------------------------------------- count function and certificates (VI.D17)
def count_function(g, N, Pb):
    """D(N) = sum_p N(p) ln(N(p) / (N(R) P_b(p|R)))."""
    NR = np.bincount(g.prod_rule, N, minlength=len(g.n))[g.prod_rule]
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(N > 0, N * np.log(N / (NR * Pb)), 0.0)
    return float(t.sum())


def flow_residual(g, N):
    """N(R) - [𝟙_s(R) + sum_q N(q) c_q(R)] per rule (zero for a flow-conserving N with root mass 𝟙_s)."""
    NR = np.bincount(g.prod_rule, N, minlength=len(g.n))
    inflow = g.C.T @ N
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    return NR - e - inflow


def reduced_costs(g, A, zeta, pi):
    """r(p) = sum_i zeta_i a_i(p) + pi(R) - sum_S c_p(S) pi(S); A is (k, nprod)."""
    return A.T @ np.asarray(zeta) + pi[g.prod_rule] - g.C @ pi


# ------------------------------------------------------------------------------------------- test helpers
def thin(g, seed=5, spread=0.6, rho_max=0.8, lo=0.2, hi=5.0, equal_shares=False):
    """A random pricing with a thin tail (spectral radius <= rho_max, charge ratio hi/lo, default 25): `moracle.Inst`
    (skips when none is found). Tests built on it are NARROWER than a Lean statement over every law: thin tails only."""
    return MO.make(g, seed, spread=spread, rho_max=rho_max, lo=lo, hi=hi, equal_shares=equal_shares)


def robust_solve(g, gamma, m, tol=1e-13):
    """The fixed point of the charged operator: `oracle.solve_fixed_point`, and when its Picard-Newton budget
    is too small (spectral radius within ~1e-8 of one), Newton started ABOVE the root from the structural bound
    of I.D9 (the componentwise least bound over finishing selections): Phi is concave and increasing, so Newton from
    the right descends monotonically to the root."""
    try:
        return O.solve_fixed_point(g, gamma, m)
    except AssertionError:
        pass
    nR = len(g.n)
    x = None
    for sel in finishing_selections(g):
        B = structural_bound(g, gamma, m, sel)
        x = B if x is None else np.minimum(x, B)
    for _ in range(2000):
        gamma_x = O.through_of(g, gamma, x)
        s = np.bincount(g.prod_rule, m / gamma_x, minlength=nR)
        F = g.n / s - x
        if np.max(np.abs(F) / x) < tol:
            break
        coef = (m / gamma_x**2)[:, None] * g.C
        D = np.zeros((nR, nR))
        np.add.at(D, g.prod_rule, coef)
        D *= (g.n / s**2)[:, None]
        x = x + np.linalg.solve(np.eye(nR) - D, F)
    return x


def own_rho_of_priced(priced):
    """My own spectral radius and propriety check for a library pricing, from its skeleton, charge and shares only."""
    gr = priced.grammar
    gamma, m = priced.charge.array, priced.shares.array
    gbar = robust_solve(gr, gamma, m)
    P, _ = O.output(gr, gamma, m, gbar)
    rows = np.bincount(gr.prod_rule, P, minlength=len(gr.n))
    assert np.max(np.abs(rows - 1)) < 1e-9, "rows are not proper"
    return O.rho(O.mean_matrix(gr, P)), P


def own_certificate(priced):
    """Independent safety certificate for a library pricing that may sit extremely close to a face (where my own
    Picard-Newton solve has no budget): take the library's vector Γ̄ as a CANDIDATE fixed point and verify,
    with my own formulas, that (i) the relative residual of the charged operator, max |n_R/sum_p m_p/γ_x(p) - x|/x, is
    tiny, (ii) the rows of my own pricing output are proper, and return the Collatz-Wielandt margin
    min_R d(R) / max_R Γ̄(R) > 0 of I.13(c): rho <= 1 - margin. Returns (margin, residual)."""
    gr = priced.grammar
    gamma, m, gbar = priced.charge.array, priced.shares.array, priced.solved_charge.array
    gbar_prod = O.through_of(gr, gamma, gbar)
    s = np.bincount(gr.prod_rule, m / gbar_prod, minlength=len(gr.n))
    resid = float(np.max(np.abs(gr.n / s - gbar) / gbar))
    P = m * gbar[gr.prod_rule] / (gr.n[gr.prod_rule] * gbar_prod)
    assert np.max(np.abs(np.bincount(gr.prod_rule, P, minlength=len(gr.n)) - 1)) < 1e-9
    d = np.bincount(gr.prod_rule, P * gamma, minlength=len(gr.n))
    return float(d.min() / gbar.max()), resid


def solver_jacobian(g, gamma, m, gbar):
    """J(R,S) = d Phi_R / d x_S at x = Γ̄ (the solver Jacobian of I.D7), by the closed form."""
    nR = len(g.n)
    gbar_prod = O.through_of(g, gamma, gbar)
    s = np.bincount(g.prod_rule, m / gbar_prod, minlength=nR)
    coef = (m / gbar_prod**2)[:, None] * g.C
    D = np.zeros((nR, nR))
    np.add.at(D, g.prod_rule, coef)
    return D * (g.n / s**2)[:, None]


# ------------------------------------------------------------------------------------- EM: observations, E-step, fit
class Obs:
    """Observation data (VI.D11): a list of (alpha_i, C_i) with C_i an array (num, nprod) of the production-count vectors
    of the complete derivations that make up observation i, on the ORIGINAL skeleton `g`."""

    def __init__(self, g, items):
        self.g = g
        self.items = [(float(a), np.atleast_2d(np.asarray(C, dtype=float))) for a, C in items]
        self.keys = [(pr.rule, pr.body, pr.cost) for pr in g.productions]

    def kept(self, gr):
        """Original indices of the productions of the (restricted) skeleton `gr`, in its order."""
        if len(gr.productions) == len(self.g.productions):
            return np.arange(len(gr.productions))
        out = []
        for pr in gr.productions:
            hits = [i for i, k in enumerate(self.keys) if k == (pr.rule, pr.body, pr.cost)]
            assert len(hits) == 1, "parallel identical productions: restricted skeleton cannot be matched"
            out.append(hits[0])
        return np.array(out)

    def law(self, priced):
        """Rows of the current pricing on its own skeleton (mine, from its charge and shares)."""
        gr = priced.grammar
        m, gam = priced.shares.array, priced.charge.array
        gbar = robust_solve(gr, gam, m)
        P, _ = O.output(gr, gam, m, gbar)
        return P

    def estep(self, priced):
        """Expected counts under the pricing given the observations, as an array over priced.grammar's productions."""
        gr = priced.grammar
        idx = self.kept(gr)
        P = self.law(priced)
        out_mask = np.ones(len(self.g.productions), dtype=bool)
        out_mask[idx] = False
        N = np.zeros(len(idx))
        for a, C in self.items:
            ok = C[:, out_mask].sum(axis=1) == 0
            if not ok.any():
                raise AssertionError("an observation has no derivation in the support")
            lw = C[ok][:, idx] @ np.log(P)
            q = np.exp(lw - lw.max())
            q /= q.sum()
            N += a * (q @ C[ok][:, idx])
        return N

    def log_fit(self, priced):
        """ln prod_i P_m(O_i)^alpha_i of the pricing (restricted skeleton allowed)."""
        gr = priced.grammar
        idx = self.kept(gr)
        P = self.law(priced)
        out_mask = np.ones(len(self.g.productions), dtype=bool)
        out_mask[idx] = False
        tot = 0.0
        for a, C in self.items:
            ok = C[:, out_mask].sum(axis=1) == 0
            lw = C[ok][:, idx] @ np.log(P) if ok.any() else np.array([-np.inf])
            mx = lw.max()
            tot += a * (mx + np.log(np.exp(lw - mx).sum()))
        return float(tot)


def log_fit_shares(g, gamma, m, items):
    """ln fit of a (strictly positive or closed productive) share vector on the full skeleton, by my own solve."""
    gbar = _solve_closed(g, gamma, m) if np.any(m == 0) else robust_solve(g, gamma, m)
    P, _ = O.output(g, gamma, m, gbar)
    tot = 0.0
    for a, C in items:
        with np.errstate(divide="ignore", invalid="ignore"):
            lw = np.where(C > 0, C * np.log(np.where(P > 0, P, 1.0)), 0.0).sum(axis=1)
        lw = np.where(((C > 0) & (P <= 0)).any(axis=1), -np.inf, lw)
        mx = lw.max()
        tot += a * (mx + np.log(np.exp(lw - mx).sum())) if np.isfinite(mx) else -np.inf
    return float(tot)
