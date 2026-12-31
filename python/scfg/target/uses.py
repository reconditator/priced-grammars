"""The closest expected uses: Newton's method on the count function under count conditions (G88).

`closest_uses(g, log_base, A, b, senses)` returns the minimiser `U⋆` of

    𝒟(U) = Σ_R Σ_{p∈R} U(p) ln(U(p) / (U(R)·P_b(p|R)))

over the positive vectors that conserve flow with root mass one at the start and meet the conditions
`A U (≤ | ≥ | =) b`, with the multipliers `ζ` of the conditions and `π` of the flow equations, which
are those of the exponential form `ln(U(p)/(U(R) P_b(p|R))) = −Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R)`
(VI.31(b), (e)). `closest.py` says why this problem and not the dual, and how its answer is read and
installed. This module drives the five moves described there: from the base (`closest_uses`), the
active set (`_active_set`), then, when that does not settle, the barrier on the slacks (`_barrier`),
the crossover (`_crossover`), the always-tight inequalities found by the linear programs of
`problem.py`; and it picks signed multipliers where the conditions depend on each other
(`_signed_multipliers`). Each Newton run is `newton.py`.

On a peeled skeleton (VI.31(j)) `log_base` is the base's rows on the kept productions, not
renormalised: `KL_s(μ ‖ P_b)` of a law living on the face reads the base's own rows, so `𝒟` does.

## Implements
VI.31(b) (the minimiser over the strictly positive flow vectors), (e) (its multipliers); (j) on the
peeled skeleton.

## Scope
When no strictly positive vector meets the conditions, `SolveFailed` (the caller then asks the
refusal certificate, or the peel). Floating point: see the constants here and in `newton.py`.
A path from the base that runs into a face restarts once from the linear program's interior point
(`problem.interior_point`), after the always-tight inequalities are held. Those linear programs run only when
the barrier fails (past `TIGHT_SEARCH_MAX` productions, only when it cannot reach the equations).
"""

from __future__ import annotations

import contextlib
from collections.abc import Sequence
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.optimize import lsq_linear

from ..errors import SolveFailed
from ..measure import common
from ..systems import MATCH, visitation
from .newton import BARRIER_END, Unreachable, newton
from .problem import TINY, CountProblem, interior_point, loose_inequalities

BARRIER_START = 1e-2  # the barrier's first pull, in nats on the smallest slack; lowered tenfold to BARRIER_END
BARRIER_CROSS = 1e-9  # where the barrier pauses for the crossover
CROSSOVER = 1e-6  # a slack this small (relative) at the pause marks an inequality met with equality
START_SLACK = 1e-3  # the slack given, at the base's uses, to an inequality they violate or barely meet
TIGHT_SEARCH_MAX = 20_000  # productions past which only an unreachable start triggers the tight-inequality search
ACTIVE_SLACK = 1e-8  # a slack above this (relative) at the barrier's end is a condition met strictly
SIGN_TOLERANCE = 1e-9  # a multiplier of the wrong sign beyond this (relative) is re-solved with signs held
ACTIVE_SIGN = 1e-9  # a held inequality whose multiplier pulls the wrong way by more nats than this is dropped
ACTIVE_RESIDUAL = 1e-7  # the exponential form's residual, in nats, the active-set answer must meet everywhere
ACTIVE_ROUNDS = 64  # the most held sets the active-set move tries before the barrier decides


def uses(g: Any, Q: np.ndarray) -> np.ndarray:
    """`U(p) = v_s(R)·Q(p|R)`, the expected uses from the start under the rows `Q`."""
    return visitation(g, Q, g.start_index)[g.prod_rule] * Q


def closest_uses(g: Any, log_base: np.ndarray, A: sp.csr_matrix, b: np.ndarray,
                 senses: Sequence[str]) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """`(U⋆, ζ, π)`: the minimiser of `𝒟` over the positive flow vectors meeting the conditions, with
    the multipliers of the conditions and of the flow equations (see the module docstring)."""
    problem = CountProblem.of(g, log_base, A, b, senses)
    U, pi, zeta = _solve(problem)
    return U, zeta / problem.unit, pi


def _solve(problem: CountProblem) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """`(U⋆, π, ζ)` of the problem, its conditions at size one: the moves in their order."""
    g, log_base, A, b, sign = problem.grammar, problem.log_base, problem.A, problem.b, problem.sign
    # from the base's uses; on a peeled skeleton (VI.31(j)) its rows are the base's on the kept
    # productions, summing below one, and the start is read from them made proper (`𝒟` keeps them as given)
    Q = np.exp(log_base)
    base_uses = uses(g, Q / common.row_sum(g, Q)[g.prod_rule])
    if not np.all((base_uses > 0) & np.isfinite(base_uses)):
        # those rows need not finish (what the peel took out may be what ended the derivations): they then have no
        # expected uses, and the start is read from the unit base of the peeled skeleton
        base_uses = uses(g, common.output(g.unit_base()))

    def from_base(slack: np.ndarray):  # 𝒟 = 0 at the base's uses; the conditions are reached as residuals
        room = sign[slack] * (b[slack] - A[slack] @ base_uses)
        s = np.maximum(room, START_SLACK * np.maximum(np.abs(b[slack]) + np.abs(A[slack]) @ base_uses, TINY))
        return _barrier(problem, slack, base_uses, s)

    ineq = problem.inequalities
    found = _active_set(problem, base_uses) if len(ineq) else None
    if found is not None:
        return found  # signed and met by construction (`_active_set`)
    try:
        U, pi, zeta = from_base(ineq)
    except SolveFailed as first:
        if not isinstance(first, Unreachable) and len(g.productions) > TIGHT_SEARCH_MAX:
            raise  # a numerical failure on a large grammar: the linear programs below would not help
        # an inequality that every strictly positive vector meeting the conditions meets with equality
        # leaves its slack no room: find those by linear programs, hold them as equalities, start again
        slack = np.array(loose_inequalities(problem) if len(ineq) else [], dtype=np.int64)
        found = None
        if len(slack) < len(ineq):
            with contextlib.suppress(SolveFailed):
                found = from_base(slack)
        if found is None:  # the path from the base ran into a face: last, from the linear program's own interior point
            try:
                U0, s0, slack = interior_point(problem)
                found = _barrier(problem, slack, U0, s0)
            except SolveFailed:
                raise first from None
        U, pi, zeta = found
    if np.any(sign * zeta < -SIGN_TOLERANCE * (1.0 + np.abs(zeta).max(initial=0.0))):
        room = np.abs(A @ U - b) > ACTIVE_SLACK * problem.scale(U)
        loose = np.flatnonzero((sign != 0) & room)
        pi, zeta = _signed_multipliers(problem, U, loose)  # dependent conditions
    return U, pi, zeta


def _active_set(problem: CountProblem, U: np.ndarray):
    """The inequalities held as equalities or dropped (a primal active set): from the base, the
    inequalities its uses violate are held with the equalities and Newton's method solves the
    equality-constrained problem from the last answer (no slacks, no barrier). The inequalities that
    answer violates are then held; else a held one whose multiplier has the wrong sign (its pull,
    `σ_i ζ_i·max_p |a_i(p)|`, below `−ACTIVE_SIGN` nats) is dropped, the most wrong first. When
    neither is left the answer meets the optimality conditions of VI.31(e) with every inequality: met,
    its multiplier signed, zero where it is not held. When Newton's method fails on a set just
    enlarged by several inequalities (two bounds on one quantity, say, that cannot both hold with
    equality), only the most violated of them is held instead. Returns `(U, π, ζ)`, or None when
    Newton's method fails otherwise, a held set comes round again, or `ACTIVE_ROUNDS` pass (the
    barrier then decides).

    Why first: the barrier's pull `μ/s` is in nats while a condition's multiplier is in nats per unit
    of the condition, which on a heavy-tailed law (the multiplier of a 10% move of the expected size
    is `3·10⁻¹⁰` at 1,000 synthetic rules) leaves the barrier's slack wanting to be `μ/ζ`, far past
    the room any vector has: the barrier path then runs toward a face and does not converge in its
    budget. Holding a condition as an equality has no such scale."""
    flow, A, b, sign = problem.flow, problem.A, problem.b, problem.sign
    V, P = flow.shape[0], flow.shape[1]
    ineq = problem.inequalities
    reach = np.asarray(abs(A).max(axis=1).todense()).ravel()  # max_p |a_i(p)|: a multiplier's pull, in nats

    def violated(U: np.ndarray, among: set, margin: float) -> list[int]:
        """The inequalities in `among` that `U` violates by more than `margin` of their size, most first."""
        excess = sign * (A @ U - b) / problem.scale(U)
        return sorted((int(i) for i in ineq if i in among and excess[i] > margin), key=lambda i: -excess[i])

    before = set(problem.equal.tolist())
    added = violated(U, set(ineq.tolist()), 0.0)
    held = before | set(added)
    seen: set[frozenset] = set()
    for _ in range(ACTIVE_ROUNDS):
        if frozenset(held) in seen:
            return None
        seen.add(frozenset(held))
        rows = np.array(sorted(held), dtype=np.int64)
        G = sp.vstack([flow, A[rows]], format="csr")
        try:
            U_new, w = newton(problem.grammar, G, np.concatenate([problem.root, b[rows]]), problem.log_base,
                              U, P, 0.0)
            # the exponential form at EVERY production: Newton's method does not judge a production
            # whose uses it has driven below the floats' reach in its rule, which a first step reaching
            # toward the held equations can do (`newton.NEGLIGIBLE`); such a point is not the minimiser
            residual = np.log(U_new / common.row_sum(problem.grammar, U_new)[problem.grammar.prod_rule]) \
                - problem.log_base + G.T @ w
            if not np.all(np.isfinite(residual)) or float(np.max(np.abs(residual))) > ACTIVE_RESIDUAL:
                raise SolveFailed("the exponential form does not hold at a production Newton's method left")
        except SolveFailed:
            if len(added) <= 1:
                return None
            added = added[:1]  # hold only the most violated of those just added
            held = before | set(added)
            continue
        U = U_new
        zeta = np.zeros(len(b))
        zeta[rows] = w[V:]
        added = violated(U, set(ineq.tolist()) - held, MATCH)
        if added:
            before, held = set(held), held | set(added)
            continue
        pull = {int(i): sign[i] * zeta[i] * reach[i] for i in ineq if i in held}
        wrong = min(pull, key=pull.get, default=None)
        if wrong is None or pull[wrong] >= -ACTIVE_SIGN:
            return U, w[:V], zeta
        held.discard(wrong)
    return None


def _barrier(problem: CountProblem, slack: np.ndarray, U: np.ndarray, s: np.ndarray):
    """Newton's method on `𝒟(U) − μ Σ ln s`, the barrier lowered tenfold to `BARRIER_CROSS`, then
    the crossover (`_crossover`); if that is not kept, on down to `BARRIER_END`. The inequalities not
    in `slack` are held as equalities. Returns `(U, π, ζ)`."""
    flow, A, b = problem.flow, problem.A, problem.b
    k, V, P, n_s = len(b), flow.shape[0], flow.shape[1], len(slack)
    S = sp.csr_matrix((problem.sign[slack], (slack, np.arange(n_s))), shape=(k, n_s))
    G = sp.vstack([sp.hstack([flow, sp.csr_matrix((V, n_s))]), sp.hstack([A, S])], format="csr")
    h = np.concatenate([problem.root, b])
    # the barrier's pull μ/s starts at BARRIER_START nats on the smallest slack: a slack left small
    # (a condition with little room) is not pushed open at the expense of 𝒟
    mu = BARRIER_START * min(1.0, float(s.min())) if n_s else 0.0
    x, crossed = np.concatenate([U, s]), False
    while True:
        x, w = newton(problem.grammar, G, h, problem.log_base, x, P, mu)
        if not crossed and mu * n_s <= BARRIER_CROSS:
            crossed = True
            answer = _crossover(problem, slack, x)
            if answer is not None:
                return answer
        if mu * n_s <= BARRIER_END:
            return x[:P], w[:V], w[V:]
        mu /= 10.0


def _crossover(problem: CountProblem, slack: np.ndarray, x: np.ndarray):
    """From the barrier's answer, the inequalities whose slack is at the barrier's scale are taken as
    met with equality, the others dropped, and Newton's method finishes the equality-constrained
    problem without slacks — whose Newton system stays well conditioned where the barrier's (a slack
    of `μ/ζ`, `μ → 0`) does not. Kept when every dropped inequality still holds and every held one's
    multiplier has its sign; else None (the barrier's answer stands)."""
    flow, A, b, sign = problem.flow, problem.A, problem.b, problem.sign
    V, P = flow.shape[0], flow.shape[1]
    U, s = x[:P], x[P:]
    scale = problem.scale(U)  # each condition against its own size
    active = slack[s <= CROSSOVER * scale[slack]]
    held = np.array(sorted(set(problem.equal.tolist())
                           | (set(problem.inequalities.tolist()) - set(slack.tolist()))
                           | set(active.tolist())), dtype=np.int64)
    G = sp.vstack([flow, A[held]], format="csr")
    try:
        U_new, w = newton(problem.grammar, G, np.concatenate([problem.root, b[held]]), problem.log_base, U, P, 0.0)
    except SolveFailed:
        return None
    zeta = np.zeros(len(b))
    zeta[held] = w[V:]
    values = A @ U_new
    dropped = np.setdiff1d(problem.inequalities, held)
    holds = np.all(sign[dropped] * (values[dropped] - b[dropped]) <= MATCH * scale[dropped])
    signed = np.all(sign[held] * zeta[held] >= -SIGN_TOLERANCE * (1.0 + np.abs(zeta).max(initial=0.0)))
    return (U_new, w[:V], zeta) if holds and signed else None


def _signed_multipliers(problem: CountProblem, U: np.ndarray, loose: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`(π, ζ)` solving the exponential form `flowᵀ π + Aᵀ ζ = −∇𝒟(U)` with each inequality's
    multiplier of its sign and those met strictly (`loose`) at zero, by bounded least squares: where
    conditions depend on each other the multipliers are not unique (VI.31(e)), and this picks signed
    ones."""
    g, flow, A, sign = problem.grammar, problem.flow, problem.A, problem.sign
    V, k = flow.shape[0], A.shape[0]
    grad = np.log(U / common.row_sum(g, U)[g.prod_rule]) - problem.log_base
    free = np.setdiff1d(np.arange(k), loose)  # the strictly met conditions keep a zero multiplier
    M = sp.hstack([flow.T, A[free].T], format="csr")
    low = np.concatenate([np.full(V, -np.inf), np.where(sign[free] > 0, 0.0, -np.inf)])
    high = np.concatenate([np.full(V, np.inf), np.where(sign[free] < 0, 0.0, np.inf)])
    found = lsq_linear(M, -grad, bounds=(low, high), method="trf", tol=1e-15, lsmr_tol="auto",
                       max_iter=10_000)
    zeta = np.zeros(k)
    zeta[free] = found.x[V:]
    return found.x[:V], zeta
