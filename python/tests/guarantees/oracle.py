"""An independent oracle for the guarantee tests.

Everything here is written from the book's formulas (I.D7, I.D8; I.21, the chart reading off) on top
of the numerical views a `Grammar` documents (`n`, `C`, `prod_rule`, `start_index`, `cost`). Nothing
here calls a solver, pricing or chart routine of the library.

Conventions: rules and productions are in the grammar's order; `gamma`, `m` are arrays over productions.
"""

from __future__ import annotations

import zlib

import numpy as np


# ---------------------------------------------------------------------------------------- randomness
def log_uniform(rng, size, lo=1e-3, hi=1e3):
    return np.exp(rng.uniform(np.log(lo), np.log(hi), size))


def random_charge(g, rng, lo=1e-3, hi=1e3):
    """A positive charge with ratios up to hi/lo."""
    return log_uniform(rng, len(g.productions), lo, hi)


def normalise_shares(g, w):
    """Positive weights per production -> shares summing to n_R per rule."""
    tot = np.bincount(g.prod_rule, w, minlength=len(g.n))
    return w * g.n[g.prod_rule] / tot[g.prod_rule]


def random_shares(g, rng, spread=1.0):
    """A share vector with log-normal spread (spread 1: moderate, 3: extreme)."""
    return normalise_shares(g, np.exp(rng.normal(0.0, spread, len(g.productions))))


def seeded_class(derivation, salt, k):
    """One of `k` classes, a function of the salt and of the productions of the derivation in preorder: the same in every
    process (the `hash` of a string is not)."""
    keys = [node.production.key for node in derivation.nodes()]
    return zlib.crc32(repr((salt, keys)).encode()) % k


def shares_dict(g, m):
    out = {}
    for r, name in enumerate(g.rules):
        out[name] = [float(m[i]) for i in np.flatnonzero(g.prod_rule == r)]
    return out


# ------------------------------------------------------------------------------------------ pricing
def through_of(g, gamma, x):
    """γ_x(p) = gamma(p) + sum_S c_p(S) x(S)."""
    return gamma + g.C @ x


def phi(g, gamma, m, x):
    """The charged operator Phi_{gamma,m}(x)(R) = n_R / sum_p m_p / γ_x(p)."""
    s = np.bincount(g.prod_rule, m / through_of(g, gamma, x), minlength=len(g.n))
    return g.n / s


def solve_fixed_point(g, gamma, m, tol=1e-14):
    """The fixed point of Phi, by my own iteration: Picard sweeps from 0 (monotone from below), then Newton on
    x - Phi(x) from ABOVE. Returns Γ̄ with a relative residual below tol (asserts otherwise).

    Phi is increasing and concave with Phi(0) > 0 (a harmonic mean of affine maps). So (i) at any x where the
    Jacobian D(x) has spectral radius below one, the Newton iterate y = x + (I - D)^{-1}(Phi(x) - x) is a
    supersolution, Phi(y) <= Phi(x) + D(x)(y - x) = y; (ii) at a positive supersolution y, D(y) y <= Phi(y) -
    Phi(0) < y, so rho(D(y)) < 1, and the Newton iterate lies between the fixed point and y: Newton from above
    decreases monotonically to the fixed point. An undamped Newton step from a point below where rho(D) >= 1
    diverges (`chain` at spread-3 shares, residual 1e300): there the Picard sweeps continue instead."""
    nR = len(g.n)

    def jacobian(x):
        gamma_x = through_of(g, gamma, x)
        s = np.bincount(g.prod_rule, m / gamma_x, minlength=nR)
        # d Phi_R / d x_S = (n_R / s_R^2) * sum_{p in R} m_p c_p(S) / γ_x(p)^2
        D = np.zeros((nR, nR))
        np.add.at(D, g.prod_rule, (m / gamma_x**2)[:, None] * g.C)
        return D * (g.n / s**2)[:, None], g.n / s - x

    def newton(x, D, F):
        return x + np.linalg.solve(np.eye(nR) - D, F)

    def relative_residual(x):
        return float(np.max(np.abs(phi(g, gamma, m, x) - x) / x))

    x = np.zeros(nR)
    for _ in range(300):
        x = phi(g, gamma, m, x)
    for _ in range(200000):  # below: Picard until rho(D(x)) < 1, then one Newton step lands above (a supersolution)
        if relative_residual(x) < tol:
            return x
        D, F = jacobian(x)
        if rho(D) < 1.0:
            y = newton(x, D, F)
            if np.all(np.isfinite(y)) and np.all(y > 0):
                x = y
                break
        x = phi(g, gamma, m, x)
    for _ in range(200):  # above: Newton, monotone decreasing to the fixed point
        if relative_residual(x) < tol:
            break
        D, F = jacobian(x)
        x = np.maximum(newton(x, D, F), 1e-300)
    res = relative_residual(x)
    assert res < 1e-11, f"oracle did not converge: residual {res}"
    return x


def output(g, gamma, m, gbar):
    """P(p|R) = m_p Γ̄(R) / (n_R Γ̄(p)) and Γ̄(·)."""
    gbar_prod = through_of(g, gamma, gbar)
    return m * gbar[g.prod_rule] / (g.n[g.prod_rule] * gbar_prod), gbar_prod


def mean_matrix(g, P):
    """M(R,S) = sum_{p in R} P(p|R) c_p(S)."""
    M = np.zeros((len(g.n), len(g.n)))
    np.add.at(M, g.prod_rule, P[:, None] * g.C)
    return M


def rho(M):
    return float(np.max(np.abs(np.linalg.eigvals(M))))


def expected_charge_of_law(g, gamma, P):
    """Γ̄^γ_Q: the expected charge of a law Q (rows P), by one linear solve (I - M) x = d.
    Returns None if rho(M) >= 1."""
    M = mean_matrix(g, P)
    if rho(M) >= 1.0 - 1e-12:
        return None
    d = np.bincount(g.prod_rule, P * gamma, minlength=len(g.n))
    return np.linalg.solve(np.eye(len(g.n)) - M, d)


def read_off(g, gamma, P):
    """I.21: m_p = n_R Q(p|R) Γ̄^γ_Q(p) / Γ̄^γ_Q(R). None if Q is not subcritical."""
    gbar_Q = expected_charge_of_law(g, gamma, P)
    if gbar_Q is None:
        return None
    gbar_prod = through_of(g, gamma, gbar_Q)
    return g.n[g.prod_rule] * P * gbar_prod / gbar_Q[g.prod_rule]


def random_subcritical_law(g, rng, tries=200, sharp=1.0):
    """A strictly positive proper law with rho < 1, by rejection (rows ~ Dirichlet(sharp))."""
    for _ in range(tries):
        P = np.empty(len(g.productions))
        for r in range(len(g.n)):
            idx = np.flatnonzero(g.prod_rule == r)
            P[idx] = rng.dirichlet(np.full(len(idx), sharp))
        P = np.maximum(P, 1e-6)
        P = P / np.bincount(g.prod_rule, P)[g.prod_rule]
        if rho(mean_matrix(g, P)) < 0.97:
            return P
    return None


def law_dict(g, P):
    return shares_dict(g, P)  # same shape: {rule: [row]}


# -------------------------------------------------------------------------------------------- graph
def rule_graph(g):
    """A[R,S] = 1 if some production of R references S."""
    A = np.zeros((len(g.n), len(g.n)), dtype=bool)
    for p in range(len(g.productions)):
        A[g.prod_rule[p]] |= g.C[p] > 0
    return A


def reach_closure(A):
    """Reflexive-transitive closure: Rch[R,S] = S reachable from R."""
    n = len(A)
    Rch = A | np.eye(n, dtype=bool)
    for _ in range(n):
        Rch = Rch | (Rch.astype(int) @ Rch.astype(int) > 0)
    return Rch


def components(g):
    """Strongly connected components in bottom-up order (callees first), each as a sorted list of
    rule indices, with its kind: 'acyclic' | 'linear' | 'branching'. My own SCC via closure."""
    A = rule_graph(g)
    Rch = reach_closure(A)
    mutual = Rch & Rch.T
    seen, comps = set(), []
    for r in range(len(g.n)):
        if r in seen:
            continue
        c = sorted(np.flatnonzero(mutual[r]))
        seen.update(c)
        comps.append(c)

    def below_count(c):  # number of rules reachable from c's rules (excluding c itself)
        return int(Rch[c[0]].sum())

    comps.sort(key=below_count)  # fewer reachable rules first: a callee reaches strictly fewer
    out = []
    for c in comps:
        cyc = len(c) > 1 or A[c[0], c[0]]
        if not cyc:
            kind = "acyclic"
        else:
            inside = np.zeros(len(g.n), dtype=bool)
            inside[c] = True
            refs = g.C[:, inside].sum(axis=1)  # references to the component per production
            mine = inside[g.prod_rule]
            kind = "branching" if np.any(refs[mine] > 1) else "linear"
        out.append((c, kind))
    return out


def solve_bottom_up(g, gamma, m):
    """Component by component, callees first, lower components frozen (G11)."""
    gbar = np.zeros(len(g.n))
    for c, _ in components(g):
        inside = np.zeros(len(g.n), dtype=bool)
        inside[c] = True
        ps = np.flatnonzero(inside[g.prod_rule])
        # priced-in subsystem: references outside c are fixed numbers (their Γ̄) added to the charge
        outside = g.C[ps][:, ~inside] @ gbar[~inside]
        sub_gamma = gamma[ps] + outside
        Cc = g.C[ps][:, inside]
        x = np.zeros(len(c))
        pr = np.searchsorted(c, g.prod_rule[ps])
        for _ in range(300):
            gamma_x = sub_gamma + Cc @ x
            x = g.n[c] / np.bincount(pr, m[ps] / gamma_x, minlength=len(c))
        for _ in range(100):  # Newton polish
            gamma_x = sub_gamma + Cc @ x
            s = np.bincount(pr, m[ps] / gamma_x, minlength=len(c))
            F = g.n[c] / s - x
            if np.max(np.abs(F) / x) < 1e-15:
                break
            coef = (m[ps] / gamma_x**2)[:, None] * Cc
            D = np.zeros((len(c), len(c)))
            np.add.at(D, pr, coef)
            D *= (g.n[c] / s**2)[:, None]
            x = x + np.linalg.solve(np.eye(len(c)) - D, F)
        gbar[c] = x
    return gbar


# ------------------------------------------------------------------------------------------- misc
def lib_arrays(p):
    """(gamma, m, Γ̄, Γ̄(·), P) of a library pricing, as arrays."""
    return (p.charge.array, p.shares.array, p.solved_charge.array,
            p.solved_charge_through.array, p.probabilities.array)


def rel(a, b):
    return np.max(np.abs(np.asarray(a) - np.asarray(b)) / np.maximum(np.abs(b), 1e-300))
