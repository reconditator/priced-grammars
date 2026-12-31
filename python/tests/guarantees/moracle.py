"""An independent oracle for the MEASURE (layer L2) guarantee tests.

Written from the definitions of Chapters 4 and 9 only. It builds on `oracle.py` (own fixed point,
own pricing output, own mean matrix) and never calls a `scfg.measure` routine. Four kinds of oracle live here:

* `depth_moments`: the law's moments of an additive statistic by brute force over derivations, grouped by
  depth (the sub-probability measure on derivations of depth <= d, iterated to a vanishing tail);
* `size_strata`: the size-graded counting sequence `S_n(beta) = sum over derivations of size n of P(tau)^beta`, as truncated
  power series (with the derivative in beta);
* `enumerate_counts`: the explicit list of every derivation up to a size cap, as production-count vectors;
* closed forms: the pressure of a single-rule k-ary tree grammar graded by any charge, the maximal-probability
  derivation, the cheapest derivation, selection matrices.

Conventions as in `oracle.py`: rules and productions in the grammar's order, arrays over productions.
"""

from __future__ import annotations

import itertools
import math
import zlib
from dataclasses import dataclass

import numpy as np
import oracle as O
import pytest
from scipy.optimize import brentq
from scipy.special import logsumexp


# ------------------------------------------------------------------------------------------- instances
@dataclass
class Inst:
    g: object
    gamma: np.ndarray
    m: np.ndarray
    solved_charge: np.ndarray
    prod_solved_charge: np.ndarray
    P: np.ndarray
    M: np.ndarray
    rho: float

    def priced(self):
        return self.g.price(charge=self.gamma, shares=self.m)


def make(g, seed, spread=1.0, rho_max=0.8, lo=0.2, hi=5.0, tries=400, equal_shares=False):
    """A random positive charge (ratio hi/lo, default 25) and random share vector (seeded), whose oracle pricing
    has spectral radius <= rho_max (so the law's tail is thin enough to enumerate). A test built on it is checked at
    THIN-TAILED instances only (NARROWER than a Lean statement quantified over every priced law), and SKIPS a shape on
    which no such instance is found in `tries` draws; its docstring should say so."""
    rng = np.random.default_rng([seed, zlib.crc32(g.to_text().encode())])
    for _ in range(tries):
        gamma = O.random_charge(g, rng, lo, hi)
        m = np.ones(len(gamma)) if equal_shares else O.random_shares(g, rng, spread)
        gbar = O.solve_fixed_point(g, gamma, m)
        P, gbar_prod = O.output(g, gamma, m, gbar)
        M = O.mean_matrix(g, P)
        r = O.rho(M)
        if r <= rho_max:
            return Inst(g, gamma, m, gbar, gbar_prod, P, M, r)
    pytest.skip("no instance with a thin enough tail found for this grammar")


def n_children(g):
    """children[p] = list of rule indices referenced by production p (with multiplicity)."""
    out = []
    for p in range(len(g.productions)):
        ch = []
        for S in range(len(g.n)):
            ch += [S] * int(g.C[p, S])
        out.append(ch)
    return out


def visits_oracle(g, M, s):
    """v = 𝟙_s + M^T v by plain iteration (my own), to machine precision."""
    e = np.zeros(len(g.n))
    e[s] = 1.0
    v = e.copy()
    for _ in range(100000):
        nv = e + M.T @ v
        if np.max(np.abs(nv - v)) < 1e-15 * max(1.0, np.max(np.abs(nv))):
            return nv
        v = nv
    return v


# ------------------------------------------------------------------------------------- depth-iterated moments
_BIN = [[math.comb(k, j) for j in range(5)] for k in range(5)]


def _bconv(a, b, K):
    """Moments of a sum of independent sub-measures: (a*b)_k = sum_j C(k,j) a_j b_{k-j}."""
    out = np.zeros(K + 1)
    for k in range(K + 1):
        s = 0.0
        for j in range(k + 1):
            s += _BIN[k][j] * a[j] * b[k - j]
        out[k] = s
    return out


def depth_moments(g, P, f, K=2, maxit=20000, tol=1e-15):
    """Raw moments 0..K of X^f_R = sum over nodes of f_p, for every rule, by iterating the
    sub-probability measure on derivations of depth <= d (children of a node are independent):
    mom_d[k][R] = sum_p P_p sum_j C(k,j) f_p^{k-j} (prod of children's moments)_j. Returns (K+1, nR)."""
    f = np.asarray(f, dtype=float)
    ch = n_children(g)
    nR = len(g.n)
    mom = np.zeros((K + 1, nR))
    for _ in range(maxit):
        new = np.zeros((K + 1, nR))
        for p in range(len(g.productions)):
            q = np.zeros(K + 1)
            q[0] = 1.0
            for s in ch[p]:
                q = _bconv(q, mom[:, s], K)
            sh = np.zeros(K + 1)
            for k in range(K + 1):
                sh[k] = sum(_BIN[k][j] * f[p] ** (k - j) * q[j] for j in range(k + 1))
            new[:, g.prod_rule[p]] += P[p] * sh
        done = (np.max(np.abs(new - mom) / np.maximum(1.0, np.abs(new))) < tol) and (1 - new[0].min() < 1e-12)
        mom = new
        if done:
            break
    assert 1 - mom[0].min() < 1e-9, "depth iteration did not exhaust the law's mass"
    return mom


def cumulants_from_moments(mom):
    """Cumulants 1..K from raw moments 0..K (rows), per rule."""
    K = mom.shape[0] - 1
    kap = np.zeros_like(mom)
    for n in range(1, K + 1):
        kap[n] = mom[n] - sum(_BIN[n - 1][k - 1] * kap[k] * mom[n - k] for k in range(1, n))
    return kap


# ------------------------------------------------------------------------------- the powered system (iteration)
def reach_from(g, s):
    """Indices of the rules reachable from rule s (including s)."""
    Rch = O.reach_closure(O.rule_graph(g))
    return np.flatnonzero(Rch[s])


def powered_sums_iter(g, P, k, maxit=200000, cap=1e12, tol=1e-15, start=None):
    """Least solution of Y_k(R) = sum_p P_p^k prod_S Y_k(S)^c, by iteration from zero (restricted to the rules
    reachable from `start`, default all). Returns (Y, status) with status 'finite' (converged), 'diverges'
    (exceeded cap) or 'slow'."""
    ch = n_children(g)
    keep = np.arange(len(g.n)) if start is None else reach_from(g, start)
    Y = np.zeros(len(g.n))
    Pk = P**k
    for _ in range(maxit):
        new = np.zeros(len(g.n))
        for p in range(len(g.productions)):
            if g.prod_rule[p] not in keep:
                continue
            t = Pk[p]
            for s in ch[p]:
                t *= Y[s]
            new[g.prod_rule[p]] += t
        if np.max(new) > cap:
            return new, "diverges"
        if np.max(np.abs(new - Y)[keep] / np.maximum(new[keep], 1e-300)) < tol:
            return new, "finite"
        Y = new
    return Y, "slow"


def two_law_sums_iter(g, P, Q, alpha, maxit=200000, cap=1e12, tol=1e-15):
    """Least solution of Z_a(R) = sum_p P_p^a Q_p^(1-a) prod_S Z_a(S)^c by iteration from zero."""
    ch = n_children(g)
    Z = np.zeros(len(g.n))
    wgt = np.where(P > 0, P**alpha, 0.0) * Q ** (1 - alpha)
    for _ in range(maxit):
        new = np.zeros(len(g.n))
        for p in range(len(g.productions)):
            t = wgt[p]
            for s in ch[p]:
                t *= Z[s]
            new[g.prod_rule[p]] += t
        if np.max(new) > cap:
            return new, "diverges"
        if np.max(np.abs(new - Z) / np.maximum(new, 1e-300)) < tol:
            return new, "finite"
        Z = new
    return Z, "slow"


# ------------------------------------------------------------------------------------- the size-graded counting sequence
def _conv(a, b, n):
    return np.convolve(a, b)[: n + 1]


def size_strata(g, P, beta, N, deriv=False):
    """Power series F_R(z) = sum_n S^R_n(beta) z^n up to z^N (coefficient arrays, shape (nR, N+1)); with
    deriv=True also dF/dbeta (so the sum over n of its start coefficients is sum_tau P^beta ln P)."""
    ch = n_children(g)
    nR = len(g.n)
    Pb = P**beta
    lnP = np.log(P)
    F = np.zeros((nR, N + 1))
    G = np.zeros((nR, N + 1))
    for n in range(1, N + 1):  # coefficients up to z^n are exact after n rounds
        nF = np.zeros((nR, N + 1))
        nG = np.zeros((nR, N + 1))
        for p in range(len(g.productions)):
            a = np.zeros(n)
            a[0] = 1.0
            da = np.zeros(n)
            for s in ch[p]:
                fs, gs = F[s, :n], G[s, :n]
                if deriv:
                    da = _conv(da, fs, n - 1) + _conv(a, gs, n - 1)
                a = _conv(a, fs, n - 1)
            R = g.prod_rule[p]
            nF[R, 1 : n + 1] += Pb[p] * a
            if deriv:
                nG[R, 1 : n + 1] += Pb[p] * (lnP[p] * a + da)
        F, G = nF, nG
    return (F, G) if deriv else F


# ------------------------------------------------------------------------------- explicit derivation lists
def enumerate_counts(g, max_size, limit=400_000):
    """For every rule R and size n <= max_size, the array (num, nprod) of production-count vectors of
    every derivation of R with n production applications (one row per derivation)."""
    nprod = len(g.productions)
    ch = n_children(g)
    D = [[None] * (max_size + 1) for _ in range(len(g.n))]
    for R in range(len(g.n)):
        D[R][0] = np.zeros((0, nprod), dtype=np.int32)
    for n in range(1, max_size + 1):
        for R in range(len(g.n)):
            rows = []
            for p in np.flatnonzero(g.prod_rule == R):
                partial = {0: np.zeros((1, nprod), dtype=np.int32)}
                for s in ch[p]:
                    new = {}
                    for a, A in partial.items():
                        for b in range(1, n - a):
                            B = D[s][b]
                            if len(B) == 0:
                                continue
                            comb = (A[:, None, :] + B[None, :, :]).reshape(-1, nprod)
                            new.setdefault(a + b, []).append(comb)
                    partial = {k: np.concatenate(v) for k, v in new.items()}
                    if sum(len(v) for v in partial.values()) > limit:
                        pytest.skip("too many derivations to enumerate")
                if not ch[p]:
                    block = partial.get(0) if n == 1 else None
                else:
                    block = partial.get(n - 1)
                if block is not None and len(block):
                    block = block.copy()
                    block[:, p] += 1
                    rows.append(block)
            D[R][n] = np.concatenate(rows) if rows else np.zeros((0, nprod), dtype=np.int32)
            if len(D[R][n]) > limit:
                pytest.skip("too many derivations to enumerate")
    return D


def all_derivations(g, s, max_size, limit=400_000):
    """(counts, sizes) of every derivation from rule s with at most max_size nodes."""
    D = enumerate_counts(g, max_size, limit)
    cs = [D[s][n] for n in range(1, max_size + 1) if len(D[s][n])]
    counts = np.concatenate(cs).astype(float)
    return counts, counts.sum(axis=1)


def count_above(g, P, s, threshold, limit=3_000_000):
    """nu = #{derivations from s with P(tau) >= threshold}, by depth-first expansion of the leftmost open
    node (the probability of a partial derivation only decreases as it is expanded)."""
    ch = n_children(g)
    rules_prods = [list(np.flatnonzero(g.prod_rule == R)) for R in range(len(g.n))]
    count = 0
    steps = 0
    stack = [(1.0, (s,))]
    while stack:
        pr, pending = stack.pop()
        steps += 1
        if steps > limit:
            pytest.skip("count_above exceeded its step budget")
        if not pending:
            count += 1
            continue
        R, rest = pending[0], pending[1:]
        for p in rules_prods[R]:
            q = pr * P[p]
            if q >= threshold:
                stack.append((q, tuple(ch[p]) + rest))
    return count


# ----------------------------------------------------------------------------------------- misc oracles
def max_prob(g, P):
    """max over derivations of P(tau), per rule: least fixed point of x(R) = max_p P_p prod x(S)^c."""
    ch = n_children(g)
    x = np.zeros(len(g.n))
    for _ in range(100000):
        new = np.zeros(len(g.n))
        for p in range(len(g.productions)):
            t = P[p]
            for s in ch[p]:
                t *= x[s]
            new[g.prod_rule[p]] = max(new[g.prod_rule[p]], t)
        if np.max(np.abs(new - x) / np.maximum(new, 1e-300)) < 1e-15:
            return new
        x = new
    return x


def cheapest(g, gamma):
    """Gamma_min(R) = min over derivations of the accumulated charge (Bellman relaxation)."""
    ch = n_children(g)
    x = np.full(len(g.n), np.inf)
    for _ in range(len(g.n) + 5):
        for p in range(len(g.productions)):
            v = gamma[p] + sum(x[s] for s in ch[p])
            R = g.prod_rule[p]
            if v < x[R]:
                x[R] = v
    return x


def count_derivations_acyclic(g):
    """Number of derivations from every rule when the reach is acyclic."""
    ch = n_children(g)
    x = np.zeros(len(g.n))
    for _ in range(len(g.n) + 2):
        new = np.zeros(len(g.n))
        for p in range(len(g.productions)):
            t = 1.0
            for s in ch[p]:
                t *= x[s]
            new[g.prod_rule[p]] += t
        x = new
    return x


def random_statistic(g, rng, signed=True):
    return rng.normal(0.0, 1.0, len(g.productions)) if signed else np.exp(rng.normal(0, 1, len(g.productions)))


def component_rho(Mb, comp):
    return O.rho(Mb[np.ix_(comp, comp)])


def powered_matrix(g, P, beta):
    return O.mean_matrix(g, P**beta)


def beta_C(g, P, comp):
    """The unique beta in [0, 1] with rho(M_beta|C) = 1 (my own bisection)."""
    def f(b):
        return np.log(component_rho(powered_matrix(g, P, b), comp))
    if f(0.0) <= 0:
        return 0.0
    return brentq(f, 0.0, 1.0, xtol=1e-14)


def cyclic_components(g):
    return [(c, k) for c, k in O.components(g) if k != "acyclic"]


def is_linear_grammar(g):
    return bool(np.all(g.C.sum(axis=1) <= 1))


# -------------------------------------------------------- closed forms: single-rule k-ary tree grammars
def kary_pressure(a, q, Bstay, leaves, beta):
    """Charge-graded pressure of a law on  S -> S^a | leaf_1 | ...  (a >= 2 references in the stay):
    `q` the stay probability, `Bstay` its charge in the grading, `leaves` a list of
    (probability, grading charge) for every complete leaf subtree. Trees with k internal nodes number
    ~ (a^a/(a-1)^(a-1))^k, so the sum  sum_tau P^beta e^{-z Gamma_B}  converges iff
      G(z) = C_a q^beta e^{-z Bstay} L(z)^(a-1) <= 1,   L(z) = sum_leaves prob^beta e^{-z B_leaf};
    the pressure is the root z of G(z) = 1."""
    Ca = a**a / (a - 1) ** (a - 1)

    def logG(z):
        logL = float(logsumexp([beta * math.log(p) - z * B for p, B in leaves]))
        return math.log(Ca) + beta * math.log(q) - z * Bstay + (a - 1) * logL

    return brentq(logG, -300.0, 300.0, xtol=1e-14)


KARY = {
    # grammar name -> (a, stay production index, the productions forming each complete leaf subtree)
    "branching": (2, 0, [(1,)]),
    "epsilon": (2, 0, [(1,)]),
    "ternary": (3, 0, [(1,), (2,)]),
    "wide": (7, 0, [(1, 2), (1, 3), (1, 4)]),
}


def kary_leaves(P, B, leaf_list):
    return [(float(np.prod([P[i] for i in lf])), float(sum(B[i] for i in lf))) for lf in leaf_list]


def kary_pressure_of(name, P, B, beta):
    a, stay, leaf_list = KARY[name]
    return kary_pressure(a, P[stay], B[stay], kary_leaves(P, B, leaf_list), beta)


# --------------------------------------------------------------------------------- selections (G70)
def selections(g):
    """All one-production-per-rule selections, as tuples of production indices."""
    per_rule = [list(np.flatnonzero(g.prod_rule == R)) for R in range(len(g.n))]
    return itertools.product(*per_rule)


def selection_matrix(g, Q, sel):
    A = np.zeros((len(g.n), len(g.n)))
    for R, p in enumerate(sel):
        A[R] = g.n[R] * Q[p] * g.C[p]
    return A


def max_selection_radius(g, Q):
    best, arg = -1.0, None
    for sel in selections(g):
        r = O.rho(selection_matrix(g, Q, sel))
        if r > best:
            best, arg = r, sel
    return best, arg


def nrel(a, b, atol=1e-13):
    """Max entrywise relative gap, after forgiving an absolute `atol * max|b|` of roundoff (entries that are
    exact zeros mathematically may come back as 1e-16)."""
    a, b = np.asarray(a, float), np.asarray(b, float)
    tol = atol * max(float(np.max(np.abs(b))), 1e-300)
    return float(np.max(np.maximum(np.abs(a - b) - tol, 0.0) / np.maximum(np.abs(b), tol)))


def rigid(g):
    """My own reading of II.D9 on every cyclic component of the grammar: linear, exactly one stay per rule, and every
    rule outside the component referenced by a stay has exactly one derivation."""
    comps = cyclic_components(g)
    ch = n_children(g)
    for c, kind in comps:
        if kind != "linear":
            return False
        inside = set(c)
        for R in c:
            stays = [p for p in np.flatnonzero(g.prod_rule == R) if any(S in inside for S in ch[p])]
            if len(stays) != 1:
                return False
            for S in ch[stays[0]]:
                if S not in inside:
                    if any(S in set(cc) for cc, _ in comps):
                        return False
                    if count_derivations_acyclic(g)[S] != 1:
                        return False
    return True


def charge_counting_sequence_iter(g, gamma, theta, maxit=400000, cap=1e150):
    """Z^gamma_theta(R) = sum over derivations of e^{-theta Gamma}, the least solution of
    Z(R) = sum_p e^{-theta gamma_p} prod_S Z(S)^c by iteration from zero; None if it diverges or is too slow."""
    ch = n_children(g)
    wgt = np.exp(-theta * gamma)
    Z = np.zeros(len(g.n))
    for _ in range(maxit):
        new = np.zeros(len(g.n))
        for p in range(len(g.productions)):
            t = wgt[p]
            for s in ch[p]:
                t *= Z[s]
            new[g.prod_rule[p]] += t
        if np.max(new) > cap:
            return None
        if np.max(np.abs(new - Z) / np.maximum(new, 1e-300)) < 1e-15:
            return new
        Z = new
    return None


def dearest(g, gamma):
    """Gamma_max(R) = max accumulated charge over derivations (acyclic reach only)."""
    ch = n_children(g)
    x = np.zeros(len(g.n))
    for _ in range(len(g.n) + 2):
        for p in range(len(g.productions)):
            v = gamma[p] + sum(x[s] for s in ch[p])
            R = g.prod_rule[p]
            x[R] = max(x[R], v)
    return x
