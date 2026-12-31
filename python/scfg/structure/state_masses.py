"""The state masses of an automaton under a law, as the least solution of one positive polynomial system.

The state mass `P_𝒜(R, q)` is the probability that a derivation from `R` evaluates to `q` (VII.25(d)). The
masses are the least solution of the tree system `β(R, q) = Σ_p P(p|R) Σ_{c: δ(p, c) = q} Π_i β(S_i, c_i)`. Listed
that way a production with `r` references has `|𝒬|^r` terms; read from its last reference to its first, one
unknown per value the references `j, j + 1, …` can carry (the *suffix* unknowns), it has at most `r` times the pairs
of values. `StateSystem` collects those terms and `solve` hands them to the package's one solver
(`systems.certified_least_solution`): the masses come back as logarithms, each with a bracket checked under
outward rounding, so a mass far below the smallest double, or one reached only by a long route, keeps its digits.

`automaton_draw.FoldTables` (a fold automaton) and `yield_automaton.YieldTables` (the effect of the yield) are its
two readers.

## Implements
VII.25(d) (the state masses), solved as I.34's least solution.

## Scope
A mass is refused (`Undecided`, from the solver) where the floats certify no bracket: a law within about `2e-8` of
critical. An unknown that no derivation reaches is zero.
"""

from __future__ import annotations

from collections.abc import Sequence

import numpy as np
import scipy.sparse as sp

from .. import graph
from ..systems import LeastSolution, certified_least_solution


class StateSystem:
    """The terms of a system `x(v) = Σ_k a_k Π_j x(c_kj)`, added block by block, and its least solution."""

    def __init__(self) -> None:
        self.size = 0
        self._of: list[np.ndarray] = []
        self._log: list[np.ndarray] = []
        self._children: list[np.ndarray] = []

    def unknowns(self, count: int) -> np.ndarray:
        """`count` new unknowns, by number."""
        first, self.size = self.size, self.size + int(count)
        return np.arange(first, self.size, dtype=np.int64)

    def add(self, unknown: np.ndarray, log_coefficient: float, *children: np.ndarray) -> None:
        """One term `a · Π_j x(children[j])` of `x(unknown)` per entry of the arrays (at most two children)."""
        if log_coefficient == -np.inf:
            return
        n = len(unknown)
        kids = np.full((n, 2), -1, dtype=np.int64)
        for j, c in enumerate(children):
            kids[:, j] = c
        self._of.append(np.asarray(unknown, dtype=np.int64))
        self._log.append(np.full(n, float(log_coefficient)))
        self._children.append(kids)

    def solve(self) -> LeastSolution:
        """`ln x` with its certified bracket, `−∞` at an unknown that no derivation reaches."""
        of = np.concatenate(self._of)
        kids = np.concatenate(self._children)
        log = np.concatenate(self._log)
        reached = graph.productivity(_references(kids, self.size), of, self.size)[0] >= 0
        use = reached[of] & (reached[kids] | (kids < 0)).all(axis=1)
        live = np.flatnonzero(reached)
        number = np.full(self.size + 1, -1, dtype=np.int64)  # the last entry: no child
        number[live] = np.arange(len(live))
        found = certified_least_solution(_Skeleton(_references(number[kids[use]], len(live)), number[of[use]], len(live)),
                                         log[use])
        values = {name: np.full(self.size, -np.inf) for name in ("log", "upper", "lower")}
        for name, out in values.items():
            out[live] = getattr(found, name)
        radius = np.zeros(self.size)
        radius[live] = found.radius
        return LeastSolution(values["log"], values["upper"], values["lower"], radius)


class _Skeleton:
    """What the solver reads of a grammar, for unknowns without names: the references of each term, the unknown
    it belongs to, and the components."""

    def __init__(self, C: sp.csr_matrix, prod_rule: np.ndarray, size: int):
        self.rules = range(size)
        self.C_sparse, self.prod_rule = C, prod_rule
        self.condensation = graph.condensation(C, prod_rule, size)
        self.C_cut_sparse = graph.cut_references(C, prod_rule, self.condensation)


def _references(kids: np.ndarray, size: int) -> sp.csr_matrix:
    """How often each term references each unknown."""
    rows, column = np.nonzero(kids >= 0)
    C = sp.csr_matrix((np.ones(len(rows), dtype=np.int64), (rows, kids[rows, column])), shape=(len(kids), size))
    C.sum_duplicates()
    return C


def choose(log_w: Sequence[float] | np.ndarray, rng: np.random.Generator) -> int:
    """An index drawn with probability proportional to `e^{log_w}` (some entry finite)."""
    log_w = np.asarray(log_w, dtype=float)
    with np.errstate(under="ignore"):
        c = np.cumsum(np.exp(log_w - log_w.max()))
    return int(min(np.searchsorted(c, rng.random() * c[-1], side="right"), len(log_w) - 1))
