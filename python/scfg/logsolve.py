"""One component's fixed point in logarithms, anchored rule by rule: for charges past a double.

The charge of a family that reads the solution below (IV.D6) can be astronomically small: the Diversity charge is the reciprocal of a
variety, and varieties multiply up the condensation. On grammars of a few hundred rules the logs of
the charges reach `−10^12`, past a thousand rules `−10^16`, and within one component they spread
over as much. On the cut skeleton every component's system is independent of the others (nothing is
priced in from below, II.D13), so `solve.solve_cut` hands each component its log-charges relative to
the component's own scale. Within the component, values of wildly different sizes still meet in one
sum (`Γ̄(p) = γ(p) + Σ_S c_p(S) Γ̄(S)`), and a log of size `10^16` holds no digit below one: the sum
must be formed from DIFFERENCES of logs, never from the logs themselves.

So each rule gets an *anchor* `σ(R)`, the bottleneck solution

    σ(R) = min_{p∈R} max(ln γ(p), max_{S ref'd by p} σ(S)),

the size `ln Γ̄(R)` has once every sum is replaced by its largest term and every harmonic mean by its
smallest (the solved charge through a production is at least its largest term and at most a few
times it; the harmonic mean of a rule is at least its least term). The state is held as
`v(R) = ln Γ̄(R) − σ(R)`, of the size of `ln n_R − ln m_p` and a few logs of reference counts, and
every quantity is read through anchored differences that a double computes exactly or to full
relative precision (Sterbenz): `ln γ(p) − σ(R)` and `σ(S) − σ(R)`. The anchored log through a production is
`ln Γ̄(p) − σ(R) = ln(e^{ln γ(p) − σ(R)} + Σ_S c_p(S) e^{σ(S) − σ(R) + v(S)})`, and

    ln Φ(u)(R) − σ(R) = ln n_R − ln Σ_{p∈R} e^{ln m_p − (ln Γ̄(p) − σ(R))},
    ln P(p|R) = ln m_p + v(R) − ln n_R − (ln Γ̄(p) − σ(R)).

The Newton–policy step of `operator.py` is written in `x`-scaled coordinates whose every entry is a
ratio (`Φ/Γ̄(·)`, `Φ/x`, `x/Γ̄(·)`, `γ/Γ̄(·)`); here each is the exponential of an anchored difference. The step is
`v ← v + ln z` with `(I − D̃) z = k̃`; from a supersolution it descends monotonically to the fixed
point (III.9(c)), and a step without a positive solution falls back to one plain pass, which keeps a
supersolution one. The start is the least of the warm start raised by `ln 2` until it is a
supersolution and the structural bound `B` (I.D9), or else plain passes from `v = −∞` (fair iteration
from zero, I.10(c)). The result is verified: `max_R |e^{ln Φ(u)(R) − u(R)} − 1|` is at most the
solver's tolerance, or the resolution of `v` when that is coarser (`resolution`).

`LogSystem.phi_bounds` is the operator under outward rounding: `lo ≤ ln Φ(u) − σ ≤ hi` in exact
arithmetic for the stored anchored inputs, from a-priori bounds on the absolute error of every
anchored difference and log-sum-exp (each logarithm and exponential within one ulp, as in `certify`),
doubled; on it rest the CHECKED tests `is_checked_subsolution` and `is_checked_supersolution` of a
bracket (I.11(a), (b)) in logs.

## Implements
G1 (I.10, I.11(c)) and G10 (III.9, III.D6) on one priced-in system, in anchored logarithms; G5 (the
system is scale-free: the anchors absorb any scale); I.11(a), (b) checked (`phi_bounds`); I.22 on one
component (`log_read_off`).

## Scope
Floating point; only `phi_bounds`, `through_bounds` and the checked tests count rounding. The anchors
make the solve exact relative to its INPUTS; the inputs themselves (the
log-charges a family supplies) carry their own rounding, `eps·|ln γ|` in absolute terms, which no
arithmetic downstream recovers: past `|ln γ| ≈ 10^15` two charges within a factor `e` of each other
are not told apart by a double. The tangent is dense within `DENSE_BLOCK` rules and sparse past it.
"""

from __future__ import annotations

import numpy as np
import scipy.sparse as sp

from . import graph
from .certify import U, down, up
from .certify import gamma as dot_error
from .errors import SolveFailed
from .linear import DENSE_BLOCK, MAX_DOUBLINGS, resolvent_solve

LN2 = float(np.log(2.0))
SLACK = 1e-12


def log_sum_exp(log_terms: np.ndarray, groups: np.ndarray, size: int) -> np.ndarray:
    """`ln Σ_{k: groups[k]=g} e^{log_terms[k]}` per group (`-inf` for an empty group)."""
    top = np.full(size, -np.inf)
    np.maximum.at(top, groups, log_terms)
    safe = np.where(np.isfinite(top), top, 0.0)
    with np.errstate(divide="ignore", under="ignore", invalid="ignore"):
        return safe + np.log(np.bincount(groups, np.exp(log_terms - safe[groups]), minlength=size))


def lse_error(k, value) -> np.ndarray:
    """An a-priori bound on the absolute error of a float `log_sum_exp` of `k` exact terms with result
    `value`: each `e^{t − top} ≤ 1` off by `2u` of the sum (`≥ 1`), the sum by `γ_{k+1}` of itself
    (`≤ k`), the logarithm and the final addition by `u` of their sizes; doubled."""
    k = np.asarray(k, dtype=float)
    value = np.where(np.isfinite(value), value, 0.0)
    return 2.0 * (k * (2 * U + dot_error(k + 1)) + 2 * U * (np.abs(value) + np.log(k + 1) + 1.0))


def anchors(log_gamma: np.ndarray, C: sp.csr_matrix, rule_of: np.ndarray, size: int) -> np.ndarray:
    """`σ(R) = min_{p∈R} max(ln γ(p), max_S σ(S))` over the productions' references `C` (local
    columns): value iteration from `+∞`, at most `size + 1` rounds (each round fixes a rule for good)."""
    C = sp.csr_matrix(C)
    row = np.repeat(np.arange(C.shape[0]), np.diff(C.indptr))
    sigma = np.full(size, np.inf)
    for _ in range(size + 1):
        tau = np.array(log_gamma, dtype=float)
        if C.nnz:
            np.maximum.at(tau, row, sigma[C.indices])
        new = np.full(size, np.inf)
        np.minimum.at(new, rule_of, tau)
        if np.array_equal(new, sigma):
            break
        sigma = new
    return sigma


def anchored_through(log_gamma, C, rule_of, sigma, v) -> np.ndarray:
    """The anchored log through each production, `ln Γ̄(p) − σ(R_p)`, with
    `Γ̄(p) = γ(p) + Σ_S c_p(S) Γ̄(S)`, `ln Γ̄ = σ + v`, from anchored differences only (`C` the
    references into the component, local columns)."""
    C = sp.csr_matrix(C)
    row = np.repeat(np.arange(C.shape[0]), np.diff(C.indptr))
    home = sigma[rule_of]
    terms = np.concatenate([log_gamma - home,
                            np.log(C.data) + (sigma[C.indices] - home[row]) + v[C.indices]])
    groups = np.concatenate([np.arange(len(log_gamma)), row])
    return log_sum_exp(terms, groups, len(log_gamma))


class LogSystem:
    """One component's system, in anchored logs: `C` its references into itself (sparse CSR, local
    columns), `rule_of` the local rule of each production, `log_gamma` and `log_m` per production
    (the charge relative to any common scale), `n` per rule. The state is `v = ln Γ̄ − σ`."""

    def __init__(self, log_gamma, C, log_m, n, rule_of, sigma=None):
        self.log_gamma = np.asarray(log_gamma, dtype=float)
        self.C = sp.csr_matrix(C, dtype=float)
        self.log_m = np.asarray(log_m, dtype=float)
        self.n = np.asarray(n, dtype=float)
        self.rule_of = np.asarray(rule_of)
        self.size = len(self.n)
        # the anchors: the bottleneck solution of this charge, or any given ones (a system at a nearby
        # charge read in the frame of another, `solve.band_systems`; every formula reads differences)
        self.sigma = anchors(self.log_gamma, self.C, self.rule_of, self.size) if sigma is None \
            else np.asarray(sigma, dtype=float)
        self._row = np.repeat(np.arange(self.C.shape[0]), np.diff(self.C.indptr))
        self._log_c = np.log(self.C.data)
        self._g = self.log_gamma - self.sigma[self.rule_of]               # ln γ(p) − σ(R_p)
        self._d = self.sigma[self.C.indices] - self.sigma[self.rule_of[self._row]]  # σ(S) − σ(R_p)

    def on(self, rules: np.ndarray) -> "LogSystem":
        """The system of the rules in the mask `rules` alone, which reference no other rule."""
        prods, local = rules[self.rule_of], np.cumsum(rules) - 1
        return LogSystem(self.log_gamma[prods], self.C[prods][:, rules], self.log_m[prods], self.n[rules],
                         local[self.rule_of[prods]], sigma=self.sigma[rules])

    def through(self, v: np.ndarray) -> np.ndarray:
        """The anchored log through each production, `ln Γ̄(p) − σ(R_p)`."""
        terms = np.concatenate([self._g, self._log_c + self._d + v[self.C.indices]])
        groups = np.concatenate([np.arange(len(self._g)), self._row])
        return log_sum_exp(terms, groups, len(self._g))

    def phi(self, v: np.ndarray, through: np.ndarray | None = None) -> np.ndarray:
        """`ln Φ(u)(R) − σ(R) = ln n_R − ln Σ_{p∈R} m_p e^{−(ln Γ̄(p) − σ(R))}`."""
        through = self.through(v) if through is None else through
        return np.log(self.n) - log_sum_exp(self.log_m - through, self.rule_of, self.size)

    def through_bounds(self, v: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        """`(through, lo, hi)`: the anchored log through each production as `through` computes it,
        and `lo ≤ ln Γ̄(p) − σ(R_p) ≤ hi` in exact arithmetic at the state `v` (taken as exact).
        A term `ln c + (σ(S) − σ(R)) + v(S)` is off by at most `4u` of the sum of its parts' sizes,
        `ln γ − σ` by `2u` of its size; a log-sum-exp
        moves by at most the largest error of its terms, plus its own rounding (`lse_error`)."""
        v = np.asarray(v, dtype=float)
        vs = v[self.C.indices]
        part = np.where(np.isfinite(vs), np.abs(self._log_c) + np.abs(self._d) + np.abs(vs), 0.0)
        err = np.concatenate([2 * U * np.abs(self._g), 4 * U * part])  # a term at v = −∞ is exactly 0
        groups = np.concatenate([np.arange(len(self._g)), self._row])
        through = self.through(v)
        worst = np.zeros(len(self._g))
        np.maximum.at(worst, groups, err)
        k = np.bincount(groups, minlength=len(self._g))
        e = 2.0 * (worst + lse_error(k, through))
        return through, down(through - e), up(through + e)

    def phi_bounds(self, v: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`(lo, hi)` with `lo ≤ ln Φ(u)(R) − σ(R) ≤ hi` in exact arithmetic at the state `v`
        (outward rounding, see `through_bounds`): the error of the anchored log through `p`, of
        `ln m_p` minus it, of the rule's log-sum-exp and of `ln n_R − ·`, each bounded a priori and
        doubled."""
        through, through_lo, through_hi = self.through_bounds(v)
        e_through = np.maximum(through - through_lo, through_hi - through)
        terms = self.log_m - through
        with np.errstate(invalid="ignore"):
            e_t = e_through + 2 * U * (np.abs(np.where(np.isfinite(self.log_m), self.log_m, 0.0)) + np.abs(through))
        e_t = np.where(np.isfinite(terms), e_t, 0.0)
        L = log_sum_exp(terms, self.rule_of, self.size)
        worst = np.zeros(self.size)
        np.maximum.at(worst, self.rule_of, e_t)
        k = np.bincount(self.rule_of, minlength=self.size)
        log_n = np.log(self.n)
        phi = log_n - L
        e = 2.0 * (worst + lse_error(k, L) + 2 * U * (np.abs(log_n) + np.abs(np.where(np.isfinite(L), L, 0.0))))
        return down(phi - e), up(phi + e)

    def is_checked_subsolution(self, v: np.ndarray) -> bool:
        """`Φ(y) ≥ y` at `ln y − σ = v`, CHECKED under outward rounding: then `y ≤ Γ̄` (I.11(b))."""
        v = np.asarray(v, dtype=float)
        return bool(np.all(np.isfinite(v)) and np.all(self.phi_bounds(v)[0] >= v))

    def is_checked_supersolution(self, v: np.ndarray) -> bool:
        """`Φ(y) ≤ y` at `ln y − σ = v`, CHECKED under outward rounding: then `Γ̄ ≤ y` (I.11(a))."""
        v = np.asarray(v, dtype=float)
        return bool(np.all(np.isfinite(v)) and np.all(self.phi_bounds(v)[1] <= v))

    def residual(self, v: np.ndarray) -> float:
        """`max_R |Φ(u)(R)/x(R) − 1|`, the relative residual."""
        return float(np.max(np.abs(np.expm1(self.phi(v) - v)))) if self.size else 0.0

    def is_supersolution(self, v: np.ndarray) -> bool:
        """Whether `Φ(v) ≤ v` at a finite `v`, up to the relative `SLACK`, in floats."""
        return bool(np.all(np.isfinite(v)) and np.all(self.phi(v) <= v + np.log1p(SLACK)))

    def scaled_tangent(self, v: np.ndarray) -> tuple[sp.csr_matrix, np.ndarray]:
        """The tangent in `x`-scaled coordinates at `ln x − σ = v`, `(D̃, k̃)` (`operator.scaled_tangent`),
        every entry a ratio formed from anchored logs."""
        through = self.through(v)
        phi = self.phi(v, through)
        r = self.rule_of
        with np.errstate(under="ignore", over="ignore"):
            # coef(p)·Γ̄(p) = (m_p/n_R)(Φ_R/Γ̄(p))(Φ_R/x_R), all ratios on the anchor of R_p
            log_cw = self.log_m - np.log(self.n[r]) + 2 * phi[r] - through - v[r]
            k = np.bincount(r, np.exp(log_cw + self._g - through), minlength=self.size)
            e = self._row
            values = np.exp(log_cw[e] + self._log_c + self._d + v[self.C.indices] - through[e])
        return sp.csr_matrix((values, (r[e], self.C.indices)), shape=(self.size, self.size)), k

    def newton(self, v: np.ndarray) -> np.ndarray | None:
        """`v + ln z`, `(I − D̃) z = k̃`, every entry a ratio formed from anchored logs; None when the
        scaled system has no positive finite solution."""
        D, k = self.scaled_tangent(v)
        try:
            z = resolvent_solve(D.toarray() if self.size <= DENSE_BLOCK else D, k)
        except np.linalg.LinAlgError:
            return None
        if not (np.all(np.isfinite(z)) and np.all(z > 0)):
            return None
        return v + np.log(z)

    def bound(self) -> np.ndarray:
        """The structural bound `ln B − σ` over witness productions (I.D9), a supersolution."""
        depth, witness = graph.productivity(self.C, self.rule_of, self.size)
        B = np.full(self.size, -np.inf)
        for R in np.argsort(depth, kind="stable"):
            p = witness[R]
            lo, hi = self.C.indptr[p], self.C.indptr[p + 1]
            refs = np.concatenate([[self._g[p]], self._log_c[lo:hi] + self._d[lo:hi] + B[self.C.indices[lo:hi]]])
            top = refs.max()
            B[R] = np.log(self.n[R]) - self.log_m[p] + top + np.log(np.exp(refs - top).sum())
        return B


def solve_log(sys: LogSystem, warm: np.ndarray | None = None, rtol: float = 1e-13,
              tolerance: float = 1e-10, max_newton: int = 5_000, max_epochs: int = 1_000_000):
    """`(v, epochs, newton_steps)` with `ln Γ̄ = σ + v` on one cyclic component (`sys.sigma`),
    verified to `tolerance` or to the resolution of `v` when that is coarser. `warm` is `ln Γ̄ − σ`."""
    v, epochs = _start(sys, warm, max_epochs)
    previous = np.inf
    for steps in range(1, max_newton + 1):
        z = sys.newton(v)
        if z is None:
            z = sys.phi(v)
        step = float(np.max(np.abs(np.expm1(z - v))))
        v = z
        if step <= rtol or (step >= previous and sys.residual(v) <= floor(v, step, tolerance)):
            break
        previous = step
    else:
        raise SolveFailed(f"Newton–policy iteration (in logs) did not settle within {max_newton} steps",
                          sys.residual(v))
    found = sys.residual(v)
    if not found <= floor(v, step, tolerance):
        raise SolveFailed(f"the solve reached relative residual {found:.3g}, above {tolerance:g}", found)
    return v, epochs, steps


def log_read_off(log_gamma: np.ndarray, C: sp.csr_matrix, log_Q: np.ndarray, n: np.ndarray,
                 rule_of: np.ndarray) -> np.ndarray:
    """The log-shares the chart of one component's cut system reads off the rows `Q = e^{log_Q}` at the charge
    `e^{log_gamma}` (I.D12, I.22): `ln m_p = ln n_R + ln Q(p|R) + ln Γ̄(p) − ln Γ̄(R)`, with
    `Γ̄ = (I − M_C)^{-1} d` the expected charge of the piece and `Γ̄(p) = γ(p) + Σ_S c_p(S) Γ̄(S)`.

    `C` are the references into the component (local columns), and `log_gamma` is relative to any scale: the
    shares do not depend on it. Read against the component's largest charge, a charge below the smallest double
    adds nothing the floats could show to an expected charge, and keeps its digits in its own share. The law's
    subcriticality is the caller's to check."""
    size = len(n)
    C = sp.csr_matrix(C, dtype=float)
    row = np.repeat(np.arange(C.shape[0]), np.diff(C.indptr))
    g = log_gamma - np.max(log_gamma)
    log_gbar = log_sum_exp(log_Q + g, rule_of, size)  # ln d, the charge paid at the rule itself
    if C.nnz:
        top = float(np.max(log_gbar))
        with np.errstate(under="ignore", divide="ignore"):
            d = np.exp(log_gbar - top)
            M = sp.csr_matrix((np.exp(log_Q), (rule_of, np.arange(len(log_Q)))), shape=(size, len(log_Q))) @ C
            x = resolvent_solve(M, d)
            x = x + resolvent_solve(M, d - (x - M @ x))  # one refinement, as in `chart.read_off`
            log_gbar = np.maximum(log_gbar, top + np.log(np.maximum(x, 0.0)))  # Γ̄ ≥ d, also where x underflows
    terms = np.concatenate([g, np.log(C.data) + log_gbar[C.indices]])
    through = log_sum_exp(terms, np.concatenate([np.arange(len(g)), row]), len(g))
    work = log_Q + through
    return np.log(n[rule_of]) + work - log_sum_exp(work, rule_of, size)[rule_of]


def resolution(v: np.ndarray) -> float:
    """The relative resolution of `e^v` for logs `v` held in doubles: `eps·max|v|` (with a margin of
    16 roundings); below the solver's tolerance unless `v` itself is very large."""
    return 16 * float(np.finfo(float).eps) * max(1.0, float(np.max(np.abs(v))))


SETTLED = 1e-8  # a last relative step this small: the iterate is at the solution, up to the floats


def floor(v: np.ndarray, step: float, tolerance: float) -> float:
    """The residual accepted: `tolerance`, or the resolution of `v` once the steps have settled (never
    while the iterate is still far from the solution, where `v` can be large)."""
    return max(tolerance, resolution(v)) if step <= SETTLED else tolerance


def _start(sys: LogSystem, warm: np.ndarray | None, max_epochs: int) -> tuple[np.ndarray, int]:
    """A supersolution (I.11(c)): the least of the raised warm start and `ln B − σ`; else plain passes."""
    found = []
    if warm is not None and np.all(np.isfinite(warm)):
        y = np.asarray(warm, dtype=float)
        for _ in range(MAX_DOUBLINGS + 1):
            if sys.is_supersolution(y):
                found.append(y)
                break
            y = y + LN2
    B = sys.bound()
    if sys.is_supersolution(B):
        found.append(B)
    if found:
        return np.minimum.reduce(found), 0
    v = np.full(sys.size, -np.inf)
    for epoch in range(1, max_epochs + 1):
        v = sys.phi(v)
        z = sys.newton(v)
        for y in (v + LN2,) if z is None else (z, z + LN2, v + LN2):
            if sys.is_supersolution(y):
                return y, epoch
    raise SolveFailed(f"no supersolution reached within {max_epochs} epochs")
