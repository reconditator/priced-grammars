"""Independent oracles for the L1 guarantee tests (sweep, flat base, enumeration).

Everything here is written from the book (I.D18, I.29, V.D12–V.D17, II.D24, V.27-V.31) on top of the numerical
views a `Grammar` documents (`n`, `C`, `prod_rule`, `productions`, `rules`, `start_index`) and nothing
else of the library: no counting table, no flat routine, no sweep routine is called.

Conventions: a derivation is the nested tuple `(rule_name, production_index, (children...))`; its size
is its node count.
"""

from __future__ import annotations

import itertools
import math
import os
import sys

import numpy as np

from scfg import Ref

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import oracle as O  # noqa: E402

# ---------------------------------------------------------------------------------------- references


def child_rules(g):
    """For every production (grammar order) the rule names of its references, in body order."""
    return [[x.name for x in p.body if isinstance(x, Ref)] for p in g.productions]


def prods_of(g):
    """{rule name: [production positions]} in grammar order."""
    out = {r: [] for r in g.rules}
    for i, p in enumerate(g.productions):
        out[p.rule].append(i)
    return out


# --------------------------------------------------------------------------------- derivations


def sig(d):
    """A library `Derivation` as the nested tuple (rule, production index, children)."""
    return (d.rule, d.production.index, tuple(sig(c) for c in d.children))


def size_of(s):
    return 1 + sum(size_of(c) for c in s[2])


def compositions(total, k):
    """All k-tuples of integers >= 1 summing to `total`, in lexicographic order."""
    if k == 0:
        if total == 0:
            yield ()
        return
    if k == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - (k - 1) + 1):
        for rest in compositions(total - first, k - 1):
            yield (first,) + rest


class Brute:
    """Explicit derivations by size, in the canonical order of II.D24 (my own reading):
    by root production, then by the tuple of the children's sizes (lexicographic), then by the tuple
    of the children's ranks (lexicographic, the first child most significant)."""

    def __init__(self, g):
        self.g = g
        self.kids = child_rules(g)
        self.prods = prods_of(g)
        self._memo = {}

    def der(self, rule, n):
        key = (rule, n)
        if key in self._memo:
            return self._memo[key]
        out = []
        if n >= 1:
            for pi in self.prods[rule]:
                p = self.g.productions[pi]
                ks = self.kids[pi]
                for comp in compositions(n - 1, len(ks)):
                    lists = [self.der(S, m) for S, m in zip(ks, comp)]
                    if any(not L for L in lists):
                        continue
                    for combo in itertools.product(*lists):
                        out.append((rule, p.index, tuple(combo)))
        self._memo[key] = out
        return out

    def start(self):
        return self.g.rules[self.g.start_index]

    def at_size(self, n):
        return self.der(self.start(), n)

    def counting_sequence(self, H):
        return [len(self.at_size(n)) for n in range(H + 1)]


def counting_sequence_dp(g, H):
    """d_n from the start, n = 0..H, by my own online power-series recursion on exact integers (no enumeration).

    T_R(z) = z sum_p prod_S T_S(z); for each production the partial products P_j = T_S1 ... T_Sj are kept
    coefficient by coefficient, so size n reads sizes below n only.
    """
    kids = child_rules(g)
    prods = prods_of(g)
    rules = list(g.rules)
    T = {r: [0] * (H + 1) for r in rules}
    # partial[i][j] = list of coefficients of P_j for production i (j = 0 is the series 1)
    partial = [[[1] + [0] * H] + [[0] * (H + 1) for _ in ks] for ks in kids]
    for n in range(1, H + 1):
        m = n - 1
        for i, ks in enumerate(kids):
            for j, S in enumerate(ks, start=1):
                tot = 0
                prev = partial[i][j - 1]
                TS = T[S]
                for a in range(m):
                    pa = prev[a]
                    if pa and TS[m - a]:
                        tot += pa * TS[m - a]
                partial[i][j][m] = tot
        for r in rules:
            tot = 0
            for pi in prods[r]:
                tot += partial[pi][len(kids[pi])][m]
            T[r][n] = tot
    return T[rules[g.start_index]], T


def catalan(k):
    return math.comb(2 * k, k) // (k + 1)


# ------------------------------------------------------------------------ counting series (I.D18)


def series(g, x, iters=100000, tol=1e-15):
    """𝒞_R(x), the iteration from zero of C = x sum_p prod_S C_S^{c_p(S)}; returns None if it blows up."""
    kids = child_rules(g)
    idx = {r: i for i, r in enumerate(g.rules)}
    pr = np.asarray(g.prod_rule)
    C = np.zeros(len(g.rules))
    for _ in range(iters):
        terms = np.array([x * np.prod([C[idx[S]] for S in kids[i]]) for i in range(len(kids))])
        new = np.bincount(pr, terms, minlength=len(C))
        if not np.all(np.isfinite(new)) or np.max(new) > 1e150:
            return None
        if np.max(np.abs(new - C) / np.maximum(new, 1e-300)) < tol:
            return new
        C = new
    return C


def series_by_newton(g, x, a=None):
    """The same least solution, by Newton from zero (fast near the singular point)."""
    kids = child_rules(g)
    idx = {r: i for i, r in enumerate(g.rules)}
    pr = np.asarray(g.prod_rule)
    nR = len(g.rules)
    a = np.ones(len(kids)) if a is None else np.asarray(a, dtype=float)
    C = np.zeros(nR)
    for _ in range(200):
        terms = np.array([a[i] * x * np.prod([C[idx[S]] for S in kids[i]]) for i in range(len(kids))])
        F = np.bincount(pr, terms, minlength=nR)
        J = np.zeros((nR, nR))
        for i in range(len(kids)):
            for S in set(kids[i]):
                c = kids[i].count(S)
                rest = [C[idx[T]] for T in kids[i]]
                rest.remove(C[idx[S]])
                J[pr[i], idx[S]] += a[i] * x * c * (np.prod(rest) if rest else 1.0)
        try:
            step = np.linalg.solve(np.eye(nR) - J, F - C)
        except np.linalg.LinAlgError:
            return None
        if np.any(~np.isfinite(step)) or np.any(step < -1e-12 * max(1.0, np.max(np.abs(C)))):
            return None  # Newton from zero is monotone on the least solution; anything else is junk
        C = C + step
        if np.max(np.abs(step)) < 1e-13 * max(1.0, np.max(np.abs(C))):
            if np.max(np.abs(np.linalg.eigvals(J))) >= 1.0 - 1e-9:
                return None  # critical or not the least solution
            return C
    return None


def expected_size_from_series(g, x, h=1e-5):
    """l_R(x) = x 𝒞_R'(x)/𝒞_R(x), the derivative by a central difference of my own series (h halved near rho)."""
    mid = series_by_newton(g, x)
    for _ in range(40):
        lo = series_by_newton(g, x * (1 - h))
        hi = series_by_newton(g, x * (1 + h))
        if lo is not None and hi is not None:
            return (hi - lo) / (2 * h) / mid
        h /= 2
    raise AssertionError("no neighbourhood where my series exists")


def flat_rows_own(g, x):
    """ℙ_x(p|R) = x prod_S C_S^{c_p(S)} / C_R."""
    C = series_by_newton(g, x)
    idx = {r: i for i, r in enumerate(g.rules)}
    kids = child_rules(g)
    out = np.empty(len(kids))
    for i, p in enumerate(g.productions):
        out[i] = x * np.prod([C[idx[S]] for S in kids[i]]) / C[idx[p.rule]]
    return out


def unit_expected_size(g):
    """l_U = Γ̄(start) of the unit base: unit charge, equal shares (my own fixed point)."""
    gamma = np.ones(len(g.productions))
    m = np.ones(len(g.productions))
    gbar = O.solve_fixed_point(g, gamma, m)
    return float(gbar[g.start_index])


def p_derivation(g, s, rows):
    """Probability of an explicit derivation under rows `P(p|R)` indexed by production position."""
    pos = {(p.rule, p.index): i for i, p in enumerate(g.productions)}
    r, i, ch = s
    out = rows[pos[(r, i)]]
    for c in ch:
        out *= p_derivation(g, c, rows)
    return out


def prob_dict(priced):
    """The library's output rows as an array over productions."""
    return np.asarray(priced.probabilities.array, dtype=float)


# ----------------------------------------------------------------------- base size laws (flat)


def flat_size_law(g, x, H):
    """p_n = d_n x^n / 𝒞_s(x), n = 0..H, from my own counting sequence and series (in logs: x^n alone underflows)."""
    d, _ = counting_sequence_dp(g, H)
    lC = math.log(series_by_newton(g, x)[g.start_index])
    return np.array([math.exp(math.log(d[n]) + n * math.log(x) - lC) if d[n] else 0.0 for n in range(H + 1)]), d


def log_counting_sequence(g, H):
    """ln d_n for n = 0..H as floats (-inf where zero), from the exact integers."""
    d, _ = counting_sequence_dp(g, H)
    return np.array([math.log(v) if v > 0 else -np.inf for v in d]), d


# --------------------------------------------------------------------- the run, at a uniform base


class Run:
    """Draws of a run through the stages, at a base uniform within every size (the flat law).

    A stage law is given by its size law `q_n` over sizes 1..H (the saturated class spread over
    n >= 𝒥 proportionally to the base, V.D17). `𝔼 U(N) = sum_n d_n [1 - prod_i (1 - q^i_n/d_n)^{n_i}]`
    (V.D13 at a uniform base: every derivation of size n has the same stage probability).
    """

    def __init__(self, logd, H):
        self.logd = logd
        self.H = H

    def eu(self, laws, counts):
        """Expected distinct derivations among draws of the given stage laws and draw counts."""
        H = self.H
        total = 0.0
        # beyond H the term d_n [1-(1-q/d)^N] -> N q (d astronomically large); add the tail mass
        s_log = np.zeros(H + 1)
        for q, k in zip(laws, counts):
            d = np.exp(np.minimum(self.logd[: H + 1], 700.0))
            with np.errstate(divide="ignore", invalid="ignore"):
                frac = np.where(np.isfinite(self.logd[: H + 1]), q[: H + 1] / d, 0.0)
            s_log += k * np.log1p(-np.minimum(frac, 1 - 1e-300))
        d = np.where(np.isfinite(self.logd[: H + 1]), np.exp(np.minimum(self.logd[: H + 1], 700.0)), 0.0)
        total = float(np.sum(d * (-np.expm1(s_log))))
        tail = sum(k * (1.0 - float(np.sum(q[: H + 1]))) for q, k in zip(laws, counts))
        return total + tail

    def rep(self, laws, counts):
        N = sum(counts)
        return 1.0 - self.eu(laws, counts) / N

    def staleness(self, laws, counts, j):
        """V.D14 per size n: 1 - prod_{i<j}(1-q^i_n/d_n)^{n_i} (1-q^j_n/d_n)^{n_j-1}."""
        H = self.H
        d = np.where(np.isfinite(self.logd[: H + 1]), np.exp(np.minimum(self.logd[: H + 1], 700.0)), np.inf)
        acc = np.zeros(H + 1)
        for i, (q, k) in enumerate(zip(laws, counts)):
            e = k - 1 if i == j else k
            acc += e * np.log1p(-np.minimum(q[: H + 1] / d, 1 - 1e-300))
        return -np.expm1(acc)


# ------------------------------------------------------------------------ the singular point (I.D18)


def _phi_and_jac(g, C, x):
    kids = child_rules(g)
    idx = {r: i for i, r in enumerate(g.rules)}
    pr = np.asarray(g.prod_rule)
    nR = len(g.rules)
    terms = np.array([x * np.prod([C[idx[S]] for S in kids[i]]) for i in range(len(kids))])
    F = np.bincount(pr, terms, minlength=nR)
    J = np.zeros((nR, nR))
    for i in range(len(kids)):
        for S in set(kids[i]):
            rest = [C[idx[T]] for T in kids[i]]
            rest.remove(C[idx[S]])
            J[pr[i], idx[S]] += x * kids[i].count(S) * (np.prod(rest) if rest else 1.0)
    return F, J


def critical_point(g, x_guess):
    """Solve the critical system C = x Phi(C), det(I - x Phi'(C)) = 0 from a guess near the singular point.

    Returns the singular point x* (the system's solution with the least solution C* of the series).
    """
    from scipy.optimize import fsolve

    nR = len(g.rules)
    C0 = series_by_newton(g, x_guess * (1 - 1e-4))
    assert C0 is not None, "series did not converge just below the guess"

    def eqs(v):
        C, x = v[:nR], v[nR]
        F, J = _phi_and_jac(g, C, x)
        return np.concatenate([F - C, [np.linalg.det(np.eye(nR) - J)]])

    sol, info, ier, msg = fsolve(eqs, np.concatenate([C0, [x_guess]]), full_output=True, xtol=1e-13)
    assert ier == 1, msg
    return float(sol[nR])


def first_derivs(g, k):
    """The first k derivations of the canonical order (fewer when the grammar has fewer), via the library."""
    from scfg.enumeration import Canonical

    c = Canonical(g)
    out = []
    for i in range(k):
        try:
            out.append(c.at(i))
        except IndexError:
            break
    return out


def size_tilt_rows(g, rows, y):
    """Rows of the size tilt of a law (rows P) at y: Z_R(y) = y sum_p P(p|R) prod_S Z_S, rows
    y P(p|R) prod_S Z_S / Z_R (I.D18, V.D12); None when y is at or beyond the radius of convergence (no least
    solution)."""
    Z = series_by_newton(g, y, a=rows)
    if Z is None:
        return None
    idx = {r: i for i, r in enumerate(g.rules)}
    kids = child_rules(g)
    return np.array([y * rows[i] * np.prod([Z[idx[S]] for S in kids[i]]) / Z[idx[p.rule]] for i, p in enumerate(g.productions)])
