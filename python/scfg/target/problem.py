"""The count-condition problem (G88) and the linear programs that find its room.

`CountProblem` holds what every move of the closest-uses solve reads: the base's logarithms, the conditions `A U (≤ |
≥ | =) b`, each scaled to size one (`unit_scales`: the unit a condition is written in changes no answer), with their
senses as signs (`σ_i = +1` on `<=`, `−1` on `>=`, `0` on `==`), and the flow equations `flow U = 𝟙_s` (`(flow U)(R) =
U(R) − Σ_q c_q(R) U(q)`, root mass one at the start). The linear programs here (sparse, HiGHS) answer two questions
about the strictly positive flow vectors meeting the conditions: is there one with room on every inequality
(`interior_point`), and which inequalities does some such vector meet strictly (`loose_inequalities`) — the others are
met with equality by every one, and are held as equalities.

## Implements
VI.31(b)'s feasible set (the strictly positive flow vectors meeting the conditions), as linear
programs.

## Scope
Floating point: a margin at or below `MARGIN_TOLERANCE` is no margin. One linear program per
inequality in `loose_inequalities`.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from functools import cached_property
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

from ..errors import InvalidArgument, SolveFailed

TINY = np.finfo(float).tiny  # the size below which an equation or a condition counts as zero
MARGIN_TOLERANCE = 1e-12  # a linear program's margin at or below this is no margin


def unit_scales(A: sp.csr_matrix, b: np.ndarray) -> np.ndarray:
    """Per condition the power of two that brings its largest coefficient into `[1/2, 1)`: dividing by it is
    exact, and the linear programs and Newton's method then see every condition at the same size."""
    largest = np.asarray(abs(A).max(axis=1).todense()).ravel()
    scale = np.ldexp(1.0, np.maximum(np.frexp(np.where(largest > 0, largest, 0.5))[1], -1000))
    with np.errstate(over="ignore"):
        if not np.all(np.isfinite(b / scale)):
            raise InvalidArgument("a condition's bound is past the largest double once its coefficients are of size one")
    return scale


@dataclass(frozen=True, eq=False)
class CountProblem:
    """The closest-uses problem: `min 𝒟(U)` over the positive flow vectors meeting `A U (σ) b`.

    `log_base` is `ln P_b(p|R)`; `sign[i]` is `σ_i`; `A` and `b` are the caller's divided by `unit`, so a
    multiplier divided by `unit` is the caller's. `flow`, `root`, `equal` and `inequalities` are
    derived; `scale(U)` is each condition's size at `U`, against which it is judged.
    """

    grammar: Any
    log_base: np.ndarray
    A: sp.csr_matrix
    b: np.ndarray
    sign: np.ndarray
    unit: np.ndarray

    @classmethod
    def of(cls, g: Any, log_base: np.ndarray, A: sp.csr_matrix, b: np.ndarray,
           senses: Sequence[str]) -> "CountProblem":
        """The problem from the caller's conditions `A U (senses) b`, each condition scaled to unit size."""
        sign = np.array([{"<=": 1.0, ">=": -1.0, "==": 0.0}[s] for s in senses])
        unit = unit_scales(A, b)
        return cls(g, log_base, sp.csr_matrix(sp.diags(1.0 / unit) @ A), b / unit, sign, unit)

    @cached_property
    def flow(self) -> sp.csr_matrix:
        """The matrix of the flow equations: `(flow U)(R) = U(R) − Σ_q c_q(R) U(q)`."""
        g = self.grammar
        V, P = len(g.rules), len(g.productions)
        incidence = sp.csr_matrix((np.ones(P), (g.prod_rule, np.arange(P))), shape=(V, P))
        return (incidence - g.C_sparse.T).tocsr()  # (flow U)(R) = U(R) − Σ_q c_q(R) U(q)

    @cached_property
    def root(self) -> np.ndarray:
        """The flow equations' right-hand side: one at the start, zero elsewhere."""
        return np.eye(1, len(self.grammar.rules), self.grammar.start_index).ravel()

    @property
    def equal(self) -> np.ndarray:
        """The positions of the equalities."""
        return np.flatnonzero(self.sign == 0)

    @property
    def inequalities(self) -> np.ndarray:
        """The positions of the inequalities."""
        return np.flatnonzero(self.sign != 0)

    def scale(self, U: np.ndarray) -> np.ndarray:
        """Each condition's size at `U`: `|b| + |A| U` (at least the smallest double)."""
        return np.maximum(np.abs(self.b) + np.abs(self.A) @ U, TINY)


def interior_point(problem: CountProblem) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """A strictly positive flow vector meeting the conditions, with a strictly positive slack on every
    inequality that some such vector meets strictly: `(U, s, slack)`, `slack` the indices of those
    inequalities. The others are met with equality by every such vector, and are held as equalities.

    The largest common margin `τ` of `U` and of every slack. When there is none, the largest margin of
    `U` alone, then, one inequality at a time, its largest slack while `U` keeps half that margin: an
    inequality with none is met with equality throughout.
    """
    ineq = problem.inequalities
    found = _margin_lp(problem, ineq, slack_margin=True)
    if found is not None:
        return found[0], found[1], ineq
    margin = _margin_lp(problem, ineq, slack_margin=False)
    if margin is None:
        raise SolveFailed("no strictly positive flow vector meets the conditions in floating point "
                          "(the certificate's linear programs found none to refuse)")
    slack = np.array(loose_inequalities(problem, margin[2]), dtype=np.int64)
    tight = set(ineq.tolist()) - set(slack.tolist())
    found = _margin_lp(problem, slack, slack_margin=True, held=tight)
    if found is None:
        raise SolveFailed("no strictly feasible start for the count function in floating point")
    return found[0], found[1], slack


def loose_inequalities(problem: CountProblem, margin: float | None = None) -> list[int]:
    """The inequalities some strictly positive flow vector meeting the conditions meets strictly: one
    linear program each, its largest slack while every use keeps half the largest common margin."""
    ineq = problem.inequalities
    if margin is None:
        found = _margin_lp(problem, ineq, slack_margin=False)
        if found is None:
            return ineq.tolist()
        margin = found[2]
    return [int(i) for i in ineq if _largest_slack(problem, int(i), 0.5 * margin) > MARGIN_TOLERANCE]


def _margin_lp(problem: CountProblem, slack: np.ndarray, slack_margin: bool, held: Any = ()):
    """`max τ ≤ 1` over `flow U = 𝟙_s`, the equalities (and `held`) met, `A_i U + σ_i s_i = b_i` on
    `slack`, `U ≥ τ` and (with `slack_margin`) `s ≥ τ`. Returns `(U, s, τ)`, or None when `τ ≤ 0`."""
    flow, A, b, sign = problem.flow, problem.A, problem.b, problem.sign
    P, n_s = flow.shape[1], len(slack)
    equal = sorted(set(problem.equal.tolist()) | set(held))
    rows_eq, rhs_eq = [sp.hstack([flow, sp.csr_matrix((flow.shape[0], n_s + 1))])], [problem.root]
    if equal:
        rows_eq.append(sp.hstack([A[equal], sp.csr_matrix((len(equal), n_s + 1))]))
        rhs_eq.append(b[equal])
    if n_s:
        S = sp.csr_matrix((sign[slack], (np.arange(n_s), np.arange(n_s))), shape=(n_s, n_s))
        rows_eq.append(sp.hstack([A[slack], S, sp.csr_matrix((n_s, 1))]))
        rhs_eq.append(b[slack])
    upper = [sp.hstack([-sp.identity(P), sp.csr_matrix((P, n_s)), sp.csr_matrix(np.ones((P, 1)))])]
    if slack_margin and n_s:
        upper.append(sp.hstack([sp.csr_matrix((n_s, P)), -sp.identity(n_s), sp.csr_matrix(np.ones((n_s, 1)))]))
    A_ub = sp.vstack(upper, format="csr")
    cost = np.zeros(P + n_s + 1)
    cost[-1] = -1.0
    found = linprog(cost, A_ub=A_ub, b_ub=np.zeros(A_ub.shape[0]), A_eq=sp.vstack(rows_eq, format="csr"),
                    b_eq=np.concatenate(rhs_eq), bounds=[(0, None)] * (P + n_s) + [(None, 1.0)],
                    method="highs")
    if found.status != 0 or found.x[-1] <= MARGIN_TOLERANCE:
        return None
    return found.x[:P], found.x[P:P + n_s], float(found.x[-1])


def _largest_slack(problem: CountProblem, i: int, floor: float) -> float:
    """`max s_i ≤ 1` over the strictly positive flow vectors (`U ≥ floor`) meeting the conditions."""
    flow, A, b, sign = problem.flow, problem.A, problem.b, problem.sign
    P = flow.shape[1]
    equal, ineq = problem.equal, problem.inequalities
    A_eq = sp.vstack([sp.hstack([flow, sp.csr_matrix((flow.shape[0], 1))])]
                     + ([sp.hstack([A[equal], sp.csr_matrix((len(equal), 1))])] if len(equal) else []),
                     format="csr")
    others = [j for j in ineq if j != i]
    rows = [sp.hstack([sign[j] * A[j], sp.csr_matrix((1, 1))]) for j in others]  # σ_j a_j·U ≤ σ_j b_j
    rows.append(sp.hstack([sign[i] * A[i], sp.csr_matrix(np.ones((1, 1)))]))  # σ_i a_i·U + s ≤ σ_i b_i
    A_ub = sp.vstack(rows, format="csr")
    b_ub = np.array([sign[j] * b[j] for j in others] + [sign[i] * b[i]])
    cost = np.zeros(P + 1)
    cost[-1] = -1.0
    found = linprog(cost, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq,
                    b_eq=np.concatenate([problem.root, b[equal]]), bounds=[(floor, None)] * P + [(None, 1.0)],
                    method="highs")
    return float(found.x[-1]) if found.status == 0 else 0.0
