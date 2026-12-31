"""A linear objective of the expected uses under count conditions: its value, a vertex, and whether a law attains it.

A caller who asks "how large can a linear combination of the expected production uses be, among the laws
meeting these count conditions?" — the most uses of one production at an expected size of at most `L`, the
largest expected charge at a bounded visit count — is answered by a linear program over the flow vectors,
not by a law (VI.41, G88). Let `𝒩` be the nonnegative vectors `N` on the productions that conserve flow with
root mass one at the start,

    N(R) = [R = s] + Σ_q N(q)·c_q(R)        at every rule,  N(R) := Σ_{p∈R} N(p)      (VI.D3),

and meet the conditions (`Expect`, VI.D17), and `val := sup_{N∈𝒩} Σ_p lin(p) N(p)`. Then (VI.41):

- (a) every law on derivations from the start with finite expected uses meeting the conditions has
  `Σ_p lin(p) t_s(p) ≤ val`; when some strictly positive flow vector meets the conditions, with equality
  allowed, the supremum over those laws is `val`, finite or not, approached by share vectors at every charge;
- (b) when `val < ∞` it is attained on `𝒩` at a vertex with at most `|V| + k` positive entries;
- (c) `val` is attained by a LAW iff some `N ∈ 𝒩` of value `val` is anchored (every rule it visits reached from
  the start through productions it uses); that law is the pricing of a closed share vector on its support
  mask (VI.24(b), (c)). An optimum that is not anchored carries flow on a cyclic component no derivation
  enters (VI.32(a)'s phenomenon).

`linear_objective(grammar, objective, conditions)` reads these: the value, an optimal vertex, a
Slater point (a strictly positive flow vector that meets every condition strictly) when there is one,
and an anchored optimum when one exists (`LinearObjectiveReading`). An anchored
optimum goes back in through TARGET (`from_expected_counts`, G50) if the caller wants its law; a strictly
positive flow near the value, such as `(1 − ε)·vertex + ε·slater_point`, does too. The well-posed request
for a law is the closest law under the conditions (`count_conditions`, VI.31).

How an anchored optimum is found: on the optimal face (the flows of `𝒩` of value `val`; it may be unbounded,
as it is without a condition on the size) a point of largest support is the mean of a few of its points, each the
maximiser of `Σ_p min(N(p), cap)` over the productions no earlier point uses (a cap small enough for all of them to
reach it together), until none of them can be used; the productions it uses at rules the start
does not reach through its positive productions are held at zero, and the face is read again, until either
every used rule is reached (that point is anchored) or the face is empty (no optimum is anchored). Every
anchored optimum survives each round (its support lies in the face's largest support and is reached from
the start through its own productions), so an empty face proves there is none.

## Implements
VI.41(a) the value and the Slater point, (b) an optimal vertex and its count of positive entries, (c) the
anchored optimum or its absence (G88, the linear-objective sentence). VI.41(e), the classical form, is the
linear-programming fact (b) rests on; VI.41(d) is a witness (`tests/witnesses/W_VI_41_d.py`).

## Scope
A reading: it returns numbers and flow vectors and installs nothing; no probability row is read or edited.
The charge (default: the step charge, or the priced grammar's own) is read only by `Expect.total_charge()`
terms. Conditions are the closed `<=`, `>=`, `==` of `Expect`; an equality counts as two inequalities in
`bound` (VI.D17), and no Slater point exists with one,
though (a) can hold there. Floating point: the linear programs are HiGHS's
(dual simplex for the vertex) at feasibility tolerance `LP_TOLERANCE`; a use above `POSITIVE` times the
vertex's largest entry (at least one) is positive; the optimal face is read at value `val − VALUE_SLACK·(1 +
|val|)`. A production's use positive only below `POSITIVE` on every optimum is read as zero. Cost: sparse
linear programs of at most `2·productions + 1` unknowns: one for the value, one for the Slater point, and for the
anchored optimum a few per reading of the face (one per production at worst, two or three in practice).
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

from .. import graph
from ..charge import resolve
from ..errors import SolveFailed, WrongType
from ..grammar import Grammar
from .expect import Expect, as_conditions
from .problem import unit_scales

LP_TOLERANCE = 1e-10  # HiGHS's primal and dual feasibility tolerances
POSITIVE = 1e-8  # a use above this times the scale (the vertex's largest entry, at least one) is positive
VALUE_SLACK = 1e-11  # the optimal face is read at value val − VALUE_SLACK·(1 + |val|)
SLATER_MARGIN = 1e-9  # a Slater point's common margin must exceed this


@dataclass(frozen=True)
class LinearObjectiveReading:
    """What `linear_objective` read (VI.41).

    - `value`: `val`, the supremum of the objective over `𝒩`; `inf` when unbounded, `-inf` when `𝒩` is empty;
    - `vertex`: an optimal vertex of `𝒩` (a `ProductionMap`), None unless `value` is finite;
    - `positive`: its number of positive entries; `bound`: `|V| + k`, `k` the conditions read as inequalities
      (an equality counts two), which `positive` never exceeds (VI.41(b));
    - `slater`: whether a strictly positive flow vector meets every condition strictly, `slater_point` one such
      (a `ProductionMap`, the largest common margin), else None; with one, `value` is the supremum over laws
      meeting the conditions, approached by share vectors at every charge (VI.41(a), which asks a strictly
      positive flow vector that meets the conditions, not that it meet them strictly);
    - `anchored`: an optimal flow vector that is anchored (a `ProductionMap`), None when none is;
      `attained` is whether one is: whether some law on derivations attains `value` (VI.41(c));
    - `circulating`: the rules an optimum of largest support uses that the start does not reach through its
      positive productions (flow on a cyclic component no derivation enters; empty when that optimum is
      anchored).
    """

    value: float
    vertex: Any
    positive: int | None
    bound: int
    slater: bool
    slater_point: Any
    anchored: Any
    circulating: tuple[str, ...]

    @property
    def attained(self) -> bool:
        """Whether an anchored flow vector attains `value` (`anchored` is one)."""
        return self.anchored is not None


def linear_objective(grammar: Any, objective: Any, conditions: Any = (), charge: Any = None) -> LinearObjectiveReading:
    """The linear program of VI.41: `sup Σ_p lin(p) N(p)` over the flow vectors meeting `conditions`.

    `grammar` is a `Grammar` or a priced grammar (only its skeleton and charge are read); `objective` an
    `Expect` (its coefficients are `lin`); `conditions` a `Condition`, a list of them, or none. `charge` resolves
    `Expect.total_charge()` terms (default: the priced grammar's charge, else the step charge). A reading:
    nothing is installed (module docstring)."""
    g, resolved = _frame(grammar, charge)
    if not isinstance(objective, Expect):
        raise WrongType(f"the objective is an Expect (a linear combination of expected uses); got {objective!r}")
    items = as_conditions(conditions)
    gamma = np.asarray(resolved.values, dtype=float)
    exact_lin = objective.coefficients(g, gamma)
    lin = exact_lin / unit_scales(sp.csr_matrix(exact_lin), np.zeros(1))[0]  # the program's objective, at size one
    lp = _Program.of(g, items, gamma)
    bound = len(g.rules) + sum(2 if c.sense == "==" else 1 for c in items)
    slater_point = lp.slater_point()
    slater = None if slater_point is None else g.production_map(slater_point)

    found = lp.solve(-lin, method="highs-ds")
    if found.status == 2:
        return LinearObjectiveReading(-np.inf, None, None, bound, False, None, None, ())
    if found.status == 3:
        if lp.solve(np.zeros(len(lin))).status == 2:  # HiGHS may say "unbounded" of an infeasible program
            return LinearObjectiveReading(-np.inf, None, None, bound, False, None, None, ())
        return LinearObjectiveReading(np.inf, None, None, bound, slater is not None, slater, None, ())
    if found.status != 0:
        raise SolveFailed(f"the linear program of the objective did not finish: {found.message}")
    x = np.maximum(found.x, 0.0)
    value = float(lin @ x)
    scale = max(1.0, float(x.max(initial=0.0)))
    positive = int(np.count_nonzero(x > POSITIVE * scale))
    anchored, circulating = _anchored_optimum(g, lp, lin, value, scale)
    return LinearObjectiveReading(
        float(exact_lin @ x), g.production_map(x), positive, bound, slater is not None, slater,
        None if anchored is None else g.production_map(anchored), circulating)


# -- the linear programs ------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class _Program:
    """`flow N = 𝟙_s`, the conditions, `N ≥ 0`, as HiGHS reads them."""

    grammar: Any
    flow: sp.csr_matrix
    root: np.ndarray
    A_ub: sp.csr_matrix
    b_ub: np.ndarray
    A_eq: sp.csr_matrix
    b_eq: np.ndarray

    @classmethod
    def of(cls, g: Any, conditions: tuple, gamma: np.ndarray) -> "_Program":
        V, P = len(g.rules), len(g.productions)
        incidence = sp.csr_matrix((np.ones(P), (g.prod_rule, np.arange(P))), shape=(V, P))
        flow = (incidence - g.C_sparse.T).tocsr()  # (flow N)(R) = N(R) − Σ_q c_q(R) N(q)
        root = np.zeros(V)
        root[g.start_index] = 1.0
        ub, rhs_ub, eq, rhs_eq = [], [], [], []
        for c in conditions:
            a = c.coefficients(g, gamma)
            if c.sense == "<=":
                ub.append(a), rhs_ub.append(c.bound)
            elif c.sense == ">=":
                ub.append(-a), rhs_ub.append(-c.bound)
            else:
                eq.append(a), rhs_eq.append(c.bound)
        def rows(a: list, rhs: list) -> tuple[sp.csr_matrix, np.ndarray]:  # each condition at size one
            A, b = sp.csr_matrix(np.array(a, dtype=float).reshape(len(a), P)), np.array(rhs, dtype=float)
            unit = unit_scales(A, b) if len(a) else b
            return sp.csr_matrix(sp.diags(1.0 / unit) @ A), b / unit

        return cls(g, flow, root, *rows(ub, rhs_ub), *rows(eq, rhs_eq))

    def solve(self, cost: np.ndarray, method: str = "highs"):
        """`min cost·N` over the program."""
        return _linprog(cost, self.A_ub, self.b_ub, sp.vstack([self.flow, self.A_eq], format="csr"),
                        np.concatenate([self.root, self.b_eq]), [(0.0, None)] * len(cost), method)

    def widest(self, among: np.ndarray, floor: tuple, zero: np.ndarray, cap: float):
        """`max Σ_{p ∈ among} min(N(p), cap)` over the program with `a·N ≤ b` for `floor = (a, b)` and the uses in
        `zero` held at 0: one variable `y_p ≤ N(p)`, `y_p ≤ cap` per production of `among`, so it is finite wherever
        the program has a point."""
        P, k = len(zero), len(among)
        pick = sp.csr_matrix((np.ones(k), (np.arange(k), among)), shape=(k, P))
        rows = sp.vstack([self.A_ub, sp.csr_matrix(floor[0])], format="csr")
        A_ub = sp.bmat([[rows, sp.csr_matrix((rows.shape[0], k))], [-pick, sp.identity(k)]], format="csr")
        A_eq = sp.vstack([self.flow, self.A_eq], format="csr")
        return _linprog(np.concatenate([np.zeros(P), -np.ones(k)]), A_ub,
                        np.concatenate([self.b_ub, [floor[1]], np.zeros(k)]),
                        sp.hstack([A_eq, sp.csr_matrix((A_eq.shape[0], k))], format="csr"),
                        np.concatenate([self.root, self.b_eq]),
                        [(0.0, 0.0) if z else (0.0, None) for z in zero] + [(0.0, cap)] * k)

    def polish(self, N: np.ndarray, support: np.ndarray) -> np.ndarray:
        """`N` moved by the least-squares correction on `support` that meets the flow equations and the equality
        conditions to rounding (the linear programs meet them to `LP_TOLERANCE` only); kept when it stays positive."""
        rows = sp.vstack([self.flow, self.A_eq], format="csr")[:, np.flatnonzero(support)].toarray()
        rhs = np.concatenate([self.root, self.b_eq])
        fixed = N.copy()
        fixed[support] -= np.linalg.lstsq(rows, rows @ N[support] - rhs, rcond=None)[0]
        return fixed if np.all(fixed[support] > 0) else N

    def slater_point(self) -> np.ndarray | None:
        """A strictly positive flow vector meeting every inequality strictly (largest common margin `τ ≤ 1`),
        or None (always None with an equality condition)."""
        if len(self.b_eq):
            return None
        P, k = self.flow.shape[1], len(self.b_ub)
        A_ub = sp.bmat([[-sp.identity(P), np.ones((P, 1))],  # τ − N_p ≤ 0
                        [self.A_ub, np.ones((k, 1))]], format="csr")  # a·N + τ ≤ b
        b_ub = np.concatenate([np.zeros(P), self.b_ub])
        A_eq = sp.hstack([self.flow, sp.csr_matrix((self.flow.shape[0], 1))], format="csr")
        cost = np.zeros(P + 1)
        cost[-1] = -1.0
        found = _linprog(cost, A_ub, b_ub, A_eq, self.root, [(0.0, None)] * P + [(None, 1.0)])
        if found.status != 0 or not found.x[-1] > SLATER_MARGIN:
            return None
        return np.maximum(found.x[:P], 0.0)


def _linprog(cost: np.ndarray, A_ub: Any, b_ub: np.ndarray, A_eq: Any, b_eq: np.ndarray, bounds: list,
             method: str = "highs"):
    """HiGHS at `LP_TOLERANCE`."""
    return linprog(cost, A_ub=A_ub if len(b_ub) else None, b_ub=b_ub if len(b_ub) else None, A_eq=A_eq, b_eq=b_eq,
                   bounds=bounds, method=method, options={"primal_feasibility_tolerance": LP_TOLERANCE,
                                                          "dual_feasibility_tolerance": LP_TOLERANCE})


def _anchored_optimum(g: Any, lp: _Program, lin: np.ndarray, value: float,
                      scale: float) -> tuple[np.ndarray | None, tuple[str, ...]]:
    """An anchored flow vector of value `value` (module docstring), and the rules the first largest-support
    optimum circulates on."""
    P = len(lin)
    floor = (-lin, -(value - VALUE_SLACK * (1.0 + abs(value))))  # lin·N ≥ val − slack
    zero = np.zeros(P, dtype=bool)
    circulating: tuple[str, ...] | None = None
    while True:
        points, used = [], np.zeros(P, dtype=bool)
        while not np.all(used | zero):
            among = np.flatnonzero(~used & ~zero)
            found = lp.widest(among, floor, zero, scale / len(among))  # a cap all of them can reach at once
            if found.status != 0:
                if found.status == 2:  # the face is empty: no optimum survives the holding
                    return None, circulating or ()
                raise SolveFailed(f"a linear program on the optimal face did not finish: {found.message}")
            x = np.maximum(found.x[:P], 0.0)
            new = (x > POSITIVE * scale) & ~used
            if not new.any():  # no optimum uses another production
                break
            points.append(x)
            used |= new
        if not points:  # the face is a single point with no use above the floor: cannot happen for a flow
            return None, circulating or ()
        point = np.mean(points, axis=0)
        support = np.flatnonzero(used)
        reach = graph.reachable(g.C_sparse[support], g.prod_rule[support], len(g.rules), g.start_index)
        loose = used & ~reach[g.prod_rule]
        if circulating is None:
            circulating = tuple(g.rules[R] for R in np.unique(g.prod_rule[loose]))
        if not loose.any():
            point[~used] = 0.0
            return lp.polish(point, used), circulating
        zero |= loose


def _frame(source: Any, charge: Any) -> tuple[Any, Any]:
    """The skeleton and the resolved charge: a priced grammar's own unless `charge` is given."""
    if isinstance(source, Grammar):
        return source, resolve(charge, source)
    g = getattr(source, "grammar", None)
    if not isinstance(g, Grammar):
        raise WrongType(f"linear_objective reads a Grammar or a priced grammar; got {type(source).__name__}")
    if charge is None and hasattr(source, "resolved_charge"):
        return g, source.resolved_charge
    return g, resolve(charge, g)
