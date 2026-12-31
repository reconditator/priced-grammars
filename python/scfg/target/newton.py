"""Newton's method for the count function (G88): `min 𝒟(U) − μ Σ ln s` subject to `G (U, s) = h`.

`newton(g, G, h, log_P, x, P, mu)` runs the damped Newton method from a positive `x = (U, s)` (the
first `P` entries are the expected uses, the rest the slacks of the inequalities) and returns `(x, w)`
with `w` the multipliers of the equations, `∇f + Gᵀ w = 0`. `uses.py` drives it (the barrier, the
crossover); this module is the method and the linear algebra of one step:

- `_structured_solve`: the flow-constrained block through the grammar's own solves (two
  block-triangular solves per right-hand side, `k + 1` right-hand sides, a `k × k` Schur complement,
  iterative refinement), used while it meets its own linearised equations;
- `_kkt_solve`: the whole sparse system factored (`productions + slacks + 2·rules + conditions`
  unknowns, LU in symmetric mode on the quasi-definite system, partial pivoting only below
  `PIVOTED_MAX` unknowns).

## Implements
VI.31(b), (e): the minimiser over the strictly positive flow vectors and its multipliers, by Newton's
method (Boyd and Vandenberghe, *Convex Optimization*, §10.2–10.3, §11.3).

## Scope
Floating point: see the constants. VI.31(g): no bound on the work is claimed.
"""

from __future__ import annotations

from typing import Any

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from ..errors import SolveFailed
from ..measure import common
from ..systems import blocks, by_rule, mean_matrix, resolvent_solve
from .problem import TINY

NEWTON_TOLERANCE = 1e-11  # the largest residual of the exponential form, in nats per production
STALL_TOLERANCE = 1e-7  # with no descent left in floating point, a stationarity residual below this is done
BARRIER_END = 1e-13  # the barrier at which the path ends: there the exponential form is held to NEWTON_TOLERANCE
PATH_TOLERANCE = 1e-6  # the residual accepted at a barrier value before the last
STEP_ACCURACY = 1e-10  # a structured step must meet its linearised equations this closely (relative)
SCHUR_MAX = 64  # with at most this many conditions the Newton system goes through the grammar's solves
RULE_DAMPING = 1e-8  # the damping of each rule's own scale in the factored Newton system
KKT_USABLE = 1e-6  # a solve this accurate (relative residual) is used without trying another
KKT_INEXACT = 1e-3  # the most accurate solve is still used down to this: Newton's method tolerates it
PIVOTED_MAX = 40_000  # a Newton system larger than this is not factored with partial pivoting
VANISHING = 1e-280  # a use or a slack this small has been driven to zero
NEGLIGIBLE = 1e-10  # a production with this small a part of its rule's uses: its residual is not judged
EQUATIONS = 1e-12  # the largest residual of an equation (flow, a condition), relative to its size
REFINEMENTS = 10  # rounds of iterative refinement of each Newton solve
MAX_NEWTON_STEPS = 200  # per barrier value
RESIDUAL_FALL = 0.9  # a whole step that f cannot judge gains when it cuts the best residual to this fraction
REGULARISATION = (1e-12, 1e-9, 1e-6)  # damping of the Newton system: nonsingular where conditions depend


class Unreachable(SolveFailed):
    """Newton's method could not bring the equations to hold from its start (e.g. an inequality that
    every vector meeting the conditions meets with equality, given a slack at the start)."""


def newton(g: Any, G: sp.csr_matrix, h: np.ndarray, log_P: np.ndarray, x: np.ndarray, P: int,
           mu: float) -> tuple[np.ndarray, np.ndarray]:
    """Newton's method for `min 𝒟(U) − μ Σ ln s` subject to `G (U, s) = h`, from a positive `x = (U, s)`.
    Returns `(x, w)`, `w` the multipliers: `∇f + Gᵀ w = 0` (see `_Newton`)."""
    return _Newton(g, G, h, log_P, P, mu).run(x)


class _Newton:
    """One run of Newton's method at a barrier value `μ`.

    Each step solves the Newton system in relative coordinates (`Δx = x ∘ dx`, each equation divided
    by its size), so expected uses of every magnitude are alike, and keeps `x` positive (at most 99%
    of the way to zero). While the equations do not hold, the step is taken as far as positivity
    allows (their residual falls by that fraction). Once they hold, it is halved until `f` falls
    enough (Armijo); a step whose gain is below what `f` can show in floating point is taken whole
    (Newton's local, quadratic phase) and judged by the residual instead. Done when `∇f + Gᵀw` — on
    the uses, the exponential form's residual in nats per production; on a slack, relative to it —
    is within the tolerance; or, once three steps in a row gain nothing (neither in `f` nor by
    cutting the best residual to `RESIDUAL_FALL` of itself), within `STALL_TOLERANCE`. (On a
    heavy-tailed law the residual falls slowly and unevenly before Newton's quadratic phase while `f`
    cannot see the gain: asking each step to halve it stopped a run at 4,000 synthetic rules a few
    steps short of that phase.) The step goes through the grammar's solves (`_structured_step`)
    while there are few conditions and that keeps its digits, else it is factored (`_kkt_solve`)
    from then on.
    """

    def __init__(self, g: Any, G: sp.csr_matrix, h: np.ndarray, log_P: np.ndarray, P: int, mu: float):
        self.g, self.G, self.h, self.log_P, self.P, self.mu = g, G, h, log_P, P, mu
        self.structured = G.shape[0] - len(g.rules) <= SCHUR_MAX  # few conditions: the grammar's solves

    def gradient(self, x: np.ndarray) -> np.ndarray:
        """`∂𝒟/∂U(p) = ln(U(p) / (U(R) P_b(p|R)))` on the uses; `−μ/s` on the slacks."""
        U, r = x[:self.P], self.g.prod_rule
        return np.concatenate([np.log(U / common.row_sum(self.g, U)[r]) - self.log_P, -self.mu / x[self.P:]])

    def value(self, x: np.ndarray, grad: np.ndarray) -> float:
        """`𝒟(U) = U·∇𝒟(U)`, minus the barrier."""
        return float(x[:self.P] @ grad[:self.P]) - self.mu * float(np.sum(np.log(x[self.P:])))

    def direction(self, x: np.ndarray, grad: np.ndarray, size: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """The Newton step `(Δx / x, w)`: structured while that keeps its digits, else factored."""
        G, h, P, mu = self.G, self.h, self.P, self.mu
        step = _structured_step(self.g, G, h, x, P, mu, grad) if self.structured else None
        if step is not None:
            return step
        self.structured = False  # the structured step has lost the digits it needs here: factor from now on
        d = np.concatenate([np.sqrt(x[:P]), x[P:]])  # unit Hessian diagonal: Δx = d ∘ (solution)
        rows = 1.0 / np.sqrt(size)  # each equation in the same metric: √(its size)
        GD = sp.diags(rows) @ G @ sp.diags(d)
        sol = _kkt_solve(self.g, x, P, mu, d, GD, np.concatenate([-d * grad, rows * (h - G @ x)]))
        return d * sol[:len(x)] / x, rows * sol[len(x):]

    def stationarity(self, x: np.ndarray, grad: np.ndarray, w: np.ndarray) -> float:
        """The largest residual of `∇f + Gᵀw` (on a slack relative to it; a use below the floats in
        every sum over its rule is not judged)."""
        P = self.P
        dual = grad + self.G.T @ w
        dual[P:] *= x[P:]
        U = x[:P]
        dual[:P][NEGLIGIBLE * common.row_sum(self.g, U)[self.g.prod_rule] > U] = 0.0
        return float(np.max(np.abs(dual)))

    def line_search(self, x: np.ndarray, dx: np.ndarray, reach: float, start: float, decrement: float,
                    floor: float) -> tuple[np.ndarray, bool]:
        """Armijo backtracking from the step `reach`; returns the new point and whether it stalled
        (gained no more than `floor`, or found no step)."""
        t = reach
        while t > 1e-14 and self.value(x * (1.0 + t * dx), self.gradient(x * (1.0 + t * dx))) > start - 0.25 * t * decrement:
            t /= 2
        if t <= 1e-14:
            return x, True
        trial = x * (1.0 + t * dx)
        return trial, start - self.value(trial, self.gradient(trial)) <= floor

    def run(self, x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        G, h, P, mu = self.G, self.h, self.P, self.mu
        tolerance = NEWTON_TOLERANCE if mu * (len(x) - P) <= BARRIER_END else PATH_TOLERANCE  # loose on the way
        w, stationarity, off, stalls, best, blocked = np.zeros(G.shape[0]), np.inf, np.inf, 0, np.inf, 0
        kept = (x, w, np.inf)  # the best point seen: rounding can make a later step worse
        for _ in range(MAX_NEWTON_STEPS):
            if float(x.min(initial=1.0)) < VANISHING:  # driven to zero: a face, not a strictly positive answer
                raise Unreachable("Newton's method on the count function drives a use or a slack to zero: "
                                  "no strictly positive vector meets the conditions in floating point")
            grad = self.gradient(x)
            size = np.maximum(np.abs(h) + np.abs(G) @ x, TINY)  # each equation's size, as `_report` reads it
            dx, w = self.direction(x, grad, size)
            reach = min(1.0, 0.99 / max(float(-dx.min(initial=0.0)), np.finfo(float).tiny))  # stay positive
            off = float(np.max(np.abs(G @ x - h) / size))  # how far the equations are from holding
            if off > STALL_TOLERANCE:  # reach toward the equations first
                x = x * (1.0 + reach * dx)
                blocked = blocked + 1 if reach < 1e-3 else 0  # positivity stops every step short: no room
                if blocked >= 5:
                    break
                continue
            stationarity = self.stationarity(x, grad, w)
            if stationarity <= tolerance and off <= EQUATIONS:
                return x, w
            if off <= STALL_TOLERANCE and stationarity < kept[2]:
                kept = (x, w, stationarity)
            decrement, start = -float((x * grad) @ dx), self.value(x, grad)  # −∇f·Δx: twice the model's gain
            floor = 1e-12 * (1.0 + abs(start))  # the gain f can show in floating point
            if decrement <= floor:  # f cannot judge the step: take it whole, judged by the residual
                stalled = stationarity >= RESIDUAL_FALL * best
                best = min(best, stationarity)
                x = x * (1.0 + reach * dx)
            else:
                x, stalled = self.line_search(x, dx, reach, start, decrement, floor)
            stalls = stalls + 1 if stalled else 0
            if stalls >= 3 and self.structured:  # the structured step's rounding: finish with the factored one
                self.structured, stalls = False, 0
            elif stalls >= 3:
                break
        if kept[2] <= STALL_TOLERANCE:
            return kept[0], kept[1]  # converged as far as the floats can tell; the conditions are re-read after
        failure = Unreachable if off > STALL_TOLERANCE else SolveFailed
        raise failure(
            f"Newton's method on the count function did not converge (barrier {mu:.3g}): the largest "
            f"residual of the optimality conditions is {stationarity:.3g} (tolerance {NEWTON_TOLERANCE:g}) "
            f"and of the equations {off:.3g}; no bound on this work is claimed (VI.31(g))")


def _structured_step(g: Any, G: sp.csr_matrix, h: np.ndarray, x: np.ndarray, P: int, mu: float,
                     grad: np.ndarray) -> tuple[np.ndarray, np.ndarray] | None:
    """`_structured_solve` with the floats' complaints silenced: a step that is not finite, or that
    does not meet its own linearised equations to `STEP_ACCURACY`, is None (the caller factors)."""
    with np.errstate(all="ignore"):
        try:
            return _structured_solve(g, G, h, x, P, mu, grad)
        except np.linalg.LinAlgError:
            return None


def _structured_solve(g: Any, G: sp.csr_matrix, h: np.ndarray, x: np.ndarray, P: int, mu: float,
                      grad: np.ndarray) -> tuple[np.ndarray, np.ndarray] | None:
    """The Newton step `(Δx / x, w)` of `[∇²f, Gᵀ; G, 0] (Δx, w) = (−∇f, h − G x)`, the flow block
    solved through the grammar and the conditions by their `k × k` Schur complement.

    With `Q = U/U(R)` the current rows and `M` their mean matrix, the flow-constrained system
    `∇²𝒟 ΔU + flowᵀ λ = r₁`, `flow ΔU = r₂` (`∇²𝒟 = diag(1/U) − 1/U(R)` within a rule) has, per
    production, `ΔU(p)/U(p) − ΔU(R)/U(R) = y(p) := r₁(p) − λ(R) + Σ_S c_p(S) λ(S)`; summing `U·y` over
    a rule gives `(I − M) λ = ⟨r₁⟩_Q`, and the flow equations give `(I − Mᵀ) ΔU(rules) = r₂ + Cᵀ(U∘y)`:
    two solves of the program's linear engine, component by component over the condensation, for all
    `k + 1` right-hand sides at once (no factorisation of anything the size of the grammar). The slacks
    are eliminated through their barrier Hessian `μ/s²`, and the conditions' multipliers `ν` solve
    `(A Z − S (s²/μ) Sᵀ) ν = r_c − A ΔU₀ + S (s²/μ) ∇_s f`, `Z` the responses to each condition row.
    The solve is refined iteratively against the full system. On a law with heavy tails (a size
    variance of 10¹⁹, expected sizes of 10¹⁸ from rarely visited rules) the elimination of the flow
    block costs the digits the conditions need, the step misses its own equations, and None sends the
    caller to the factored system, which carries no such elimination.
    """
    V = len(g.rules)
    U, s = x[:P], x[P:]
    r = g.prod_rule
    flow, A, S = G[:V, :P], G[V:, :P], G[V:, P:]
    q = U / common.row_sum(g, U)[r]
    M, parts = mean_matrix(g, q, sparse=True), blocks(g)
    average = by_rule(g, q, sp.identity(P, format="csr"))
    k, n_s = A.shape[0], len(s)
    inverse = s**2 / mu if n_s else s  # the slacks' barrier Hessian, inverted

    def flow_block(r1: np.ndarray, r2: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """`(ΔU, λ)` of `∇²𝒟 ΔU + flowᵀ λ = r₁`, `flow ΔU = r₂`, column by column."""
        lam = resolvent_solve(M, average @ r1, parts=parts)
        y = r1 - lam[r] + g.C_sparse @ lam
        rules = resolvent_solve(M, r2 + g.C_sparse.T @ (U[:, None] * y), transpose=True, parts=parts)
        return U[:, None] * y + q[:, None] * rules[r], lam

    Z, Z_lam = flow_block(np.column_stack([-A[i].toarray().ravel() for i in range(k)]) if k
                          else np.zeros((P, 0)), np.zeros((V, k)))  # the responses to each condition row
    schur = np.atleast_2d(A @ Z - ((S @ sp.diags(inverse) @ S.T).toarray() if n_s else 0.0))
    # equilibrated: a condition on the size of a heavy-tailed law has a variance of 10¹⁹ beside others of 1
    scale = np.sqrt(np.maximum(np.abs(np.diag(schur)), TINY)) if k else np.ones(0)
    scaled = schur / scale[:, None] / scale[None, :] if k else schur

    def solve(r_U, r_s, r_f, r_c):
        """`(ΔU, Δs, λ, ν)` for one right-hand side of the full system."""
        dU0, lam0 = flow_block(r_U[:, None], r_f[:, None])
        dU0, lam0 = dU0[:, 0], lam0[:, 0]
        rhs = r_c - A @ dU0 - (S @ (inverse * r_s) if n_s else 0.0)
        nu = np.linalg.lstsq(scaled, rhs / scale, rcond=1e-14)[0] / scale if k else np.zeros(0)
        return dU0 + Z @ nu, inverse * (r_s - S.T @ nu) if n_s else s[:0], lam0 + Z_lam @ nu, nu

    def apply(dU, ds, lam, nu):
        """The full system applied: the residual's other side."""
        R_U = common.row_sum(g, U)[r]
        top = dU / U - common.row_sum(g, dU)[r] / R_U + flow.T @ lam + A.T @ nu
        return top, (mu / s**2) * ds + S.T @ nu if n_s else s[:0], flow @ dU, A @ dU + S @ ds

    rhs = (-grad[:P], -grad[P:], h[:V] - flow @ U, h[V:] - A @ U - S @ s)
    sol = solve(*rhs)
    for _ in range(REFINEMENTS):  # iterative refinement with the same structured solver
        residual = [b - a for b, a in zip(rhs, apply(*sol))]
        size = max(float(np.max(np.abs(v), initial=0.0)) for v in residual)
        if size <= 1e-15 * max(1.0, max(float(np.max(np.abs(v), initial=0.0)) for v in rhs)):
            break
        sol = tuple(a + b for a, b in zip(sol, solve(*residual)))
    dU, ds, lam, nu = sol
    dx, w = np.concatenate([dU, ds]), np.concatenate([lam, nu])
    # the linearised equations must hold: else (a nearly singular Schur complement) the caller factors
    if not np.all(np.isfinite(dx)) or not np.all(np.isfinite(w)):
        return None
    miss = np.abs(G @ dx - (h - G @ x)) / np.maximum(np.abs(h) + np.abs(G) @ x, TINY)
    if float(np.max(miss, initial=0.0)) > STEP_ACCURACY:
        return None
    return dx / x, w


def _kkt_solve(g: Any, x: np.ndarray, P: int, mu: float, d: np.ndarray, GD: sp.csr_matrix,
               rhs: np.ndarray) -> np.ndarray:
    """Solve the Newton system `[D∇²fD, (GD)ᵀ; GD, −δ] (dx, w) = rhs`, `D = diag(d)` with `d = (√U, s)`,
    damped by `δ` and refined toward `δ = 0` (the damping would otherwise floor the equations' residual).

    `d` makes the Hessian's diagonal one on every use (`√U` is the entropy's own metric), so that a use
    of `10⁻²²` beside one of `10³` leaves no pivot at the floats' edge. Within a rule the Hessian is
    then `I − √q √qᵀ` (`q = U/U(R)`, the rule's rows), dense, so it is not assembled: one extra unknown
    `z_R` per rule carries the rank-one part, `[I, √q; √qᵀ, 1]`, whose elimination of `z` gives it back.
    That block is singular along each rule's own scale (the count function is homogeneous per rule;
    the flow equations fix the scale), so `z`'s diagonal is damped by `RULE_DAMPING`, relatively, and
    the refinement removes it. The damped system is then sparse as the skeleton and
    quasi-definite (positive definite above, negative definite below), so it has a symmetric
    factorisation under any symmetric ordering (Vanderbei, SIAM J. Optim. 1995): sparse LU in
    symmetric mode with a minimum-degree ordering of `K + Kᵀ` and no pivoting keeps the fill near the
    skeleton's. A stronger damping, then partial pivoting (more fill), are tried only when that solve
    (iteratively refined) is not accurate to `KKT_USABLE`: each factorisation is the dear part.
    Returns `(dx, w)` stacked.
    """
    n, V, m = len(x), len(g.rules), GD.shape[0]
    U = x[:P]
    share = U / common.row_sum(g, U)[g.prod_rule]
    rank_one = sp.csr_matrix((np.sqrt(share), (np.arange(P), g.prod_rule)), shape=(n, V))  # √q_p: p, R
    rhs_aug = np.concatenate([rhs[:n], np.zeros(V), rhs[n:]])
    best, best_residual, scale = None, np.inf, 1.0 + np.linalg.norm(rhs_aug)
    attempts = [(delta, True) for delta in REGULARISATION]
    if n + V + m <= PIVOTED_MAX:  # partial pivoting's fill grows fast with the system: small ones only
        attempts.append((REGULARISATION[0], False))
    for delta, symmetric in attempts:  # symmetric mode first at every damping; pivoting (more fill) last
        top = sp.diags(np.concatenate([d[:P]**2 / U * (1.0 + delta), mu * d[P:]**2 / x[P:]**2]))
        K = sp.bmat([[top, rank_one, GD.T],
                     [rank_one.T, (1.0 + RULE_DAMPING) * sp.identity(V), None],
                     [GD, None, -delta * sp.identity(m)]], format="csc")
        exact = K + sp.block_diag([sp.csr_matrix((n, n)), -RULE_DAMPING * sp.identity(V),
                                   delta * sp.identity(m)], format="csc")
        try:
            if symmetric:
                lu = spla.splu(K, permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.0,
                               options=dict(SymmetricMode=True))
            else:
                lu = spla.splu(K)
        except (RuntimeError, MemoryError):  # a zero pivot, or more fill than memory allows
            continue
        with np.errstate(all="ignore"):
            sol = lu.solve(rhs_aug)
            residual = np.linalg.norm(rhs_aug - exact @ sol)
            for _ in range(REFINEMENTS):  # refine toward the undamped system while it helps
                trial = sol + lu.solve(rhs_aug - exact @ sol)
                trial_residual = np.linalg.norm(rhs_aug - exact @ trial)
                if not trial_residual < 0.5 * residual:
                    break
                sol, residual = trial, trial_residual
        if np.all(np.isfinite(sol)) and residual < best_residual:
            best, best_residual = sol, residual
        if best_residual <= KKT_USABLE * scale:  # each factorisation is the dear part: the first usable one
            break
    if best is not None and best_residual <= KKT_INEXACT * scale:  # Newton's method tolerates an inexact step
        return np.concatenate([best[:n], best[n + V:]])
    raise SolveFailed(f"the Newton system of the count function could not be solved (best relative "
                      f"residual {best_residual / scale:.3g}) at any damping up to {REGULARISATION[-1]:g}")
