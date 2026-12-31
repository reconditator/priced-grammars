"""The refusal certificate of count conditions and the peel (VI.D17, VI.31(d), (j)): `Certificate`,
`RefusedConditions`, `Peel`, and the linear programs that find a round (`peel`).

A certificate is one number per condition (`ζ_i`, signed: `≥ 0` on `<=`, `≤ 0` on `>=`, free on
`==`) and one per rule (`π(R)`): the reduced cost `r(p) = Σ_i ζ_i a_i(p) + π(R) − Σ_S c_p(S) π(S)` is
`≥ 0` at every production and the total `Σ_i ζ_i ā_i + π(s)` is `< 0` — or `≤ 0` with `r(p) > 0`
somewhere. Linear programming over a sparse constraint matrix (`productions × (conditions + rules)`) finds
a candidate in floats, and the candidate is then PROVED in exact arithmetic: the inequalities it meets with
equality are solved in fractions (`_exact_point`) and every sign, every reduced cost and the total are read
off in fractions, at the coefficients and bounds as the doubles hold them (`_read`). A candidate that fails
is no certificate and refuses nothing.

**The peel** (VI.31(j)). A certificate of total `≤ 0` read on a masked skeleton is a *round*: every production of
positive reduced cost is a forced zero — no law meeting the conditions uses it
(`PricedGrammars.Skeleton.isPeelRound_flow`). The forced zeros are masked and the skeleton preconditioned
(`Grammar.restricted`: a rule the start no longer reaches is an orphan, pruned and reported). Where the forced zeros
leave a rule without a finite derivation, nothing can use that rule: the round's potential is lowered by one small
amount at all such rules, which leaves every reduced cost `≥ 0` (a production kept there references such a rule) and
makes that of every production outside that references one positive, so the same certificate forces it to zero too;
where the start is such a rule the total falls below zero, and the round refuses. The next round is read on what is
left: the kept productions are `PricedGrammars.Skeleton.peelMask`, each round `IsPeelRound` of
`PricedGrammars.Estimation.CountConditionsPeelFace` (its reduced costs judged only at the rules the masked skeleton
still reaches, which here are all the rules it has). The peel stops at the first round whose total is negative — the
chain of rounds is then a complete refusal: no law on `Der(s)` has expected uses meeting the conditions — or when no
round is left: then a strictly positive flow vector meets the conditions on the peeled skeleton
(`PricedGrammars.Skeleton.exists_isPeelRound_of_not_exists`), and `closest.py` answers there. One round per production
at most (each round masks one at least); both ends and the "exactly when" are
`PricedGrammars.Skeleton.expectedCountsUnder_eq_zero_of_not_mem_peelMask` and
`PricedGrammars.Skeleton.not_exists_usesMeetCountConditions_iff`
(PricedGrammars.Book.ChapterVI.not_usesMeetCountConditions_iff_peel_refusal).

Each round is two linear programs on the current skeleton: first a certificate of negative total
(the chain ends); else the largest total reduced cost `Σ_p r(p)`, `0 ≤ r ≤ 1`, at total `≤ 0`.
*Implementation choice:* that objective finds many forced zeros at once (a sum of rounds is a
round), not necessarily all of them; the next round finds the rest, so the result does not depend
on it, only the number of rounds.

## Implements
VI.D17, VI.31(d) (the certificate), (j) (the peel and its chain of certificates), VI.32(a), (c).

## Scope
A certificate is exact for the coefficients and bounds as stored (doubles); a total within `ROUNDING` of the terms it
is summed from is not read as a contradiction, since rounding in the caller's own numbers (`0.1 + 0.2` against `0.3`)
makes one; for the same reason a production is read as a forced zero only where its reduced cost is above
`CERTIFICATE_TOLERANCE`, or where it references a rule that such zeros leave without a finite derivation. Only the
search is in floats: a refusal that exists may be missed (the linear programs' tolerance, or the exact solve past
`EXACT_WORK` operations), and nothing is then claimed. The linear programs are sparse (HiGHS), one pair per round,
each on the skeleton the round reads. """

from __future__ import annotations

import heapq
from collections.abc import Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

from ..errors import NotProductive, Refused, SolveFailed
from ..grammar import NamedArray, ProductionMap
from ..graph import productivity
from .expect import ROUNDING, Condition
from .problem import unit_scales

CERTIFICATE_TOLERANCE = 1e-9  # a reduced cost or a total of the linear programs' candidate this small is zero
EXACT_WORK = 2_000_000  # the operations on fractions the exact solve of one candidate may take


@dataclass(frozen=True, eq=False)
class Certificate:
    """A refusal certificate (VI.D17), or one round of the peel (VI.31(j)): one number per condition,
    one per rule, read on the skeleton `grammar`.

    `multipliers` are `ζ_i` (signed: `≥ 0` on `<=`, `≤ 0` on `>=`, free on `==`); `potentials` are `π(R)` on the rules
    of `grammar`; `reduced_costs` are `r(p) = Σ_i ζ_i a_i(p) + π(R) − Σ_S c_p(S) π(S)` on its productions; `total` is
    `Σ_i ζ_i ā_i + π(s)`. `forced_zero` lists the productions with `r(p) > CERTIFICATE_TOLERANCE`, and those that
    reference a rule which these leave without a finite derivation (`r(p) > 0`), by their keys in the ORIGINAL
    skeleton (the base's): no law meeting the conditions uses them. `grammar` is the masked, preconditioned skeleton
    the round reads (None: the original one) and `kept` the position in the original skeleton of each of its
    productions (None: all).

    The numbers above are the doubles nearest the certificate; `exact` holds it: the multipliers and
    the potentials as fractions, which `verify` reads with the skeleton and the conditions' coefficients.
    """

    conditions: tuple[Condition, ...]
    multipliers: tuple[float, ...]
    potentials: NamedArray
    reduced_costs: ProductionMap
    total: float
    forced_zero: tuple[tuple[str, int], ...]
    grammar: Any = None
    kept: np.ndarray | None = None
    exact: tuple[tuple[Fraction, ...], tuple[Fraction, ...]] = field(default=((), ()), repr=False)
    skeleton: Any = field(default=None, repr=False)  # the skeleton read (`grammar`, or the original one)
    coefficients: Any = field(default=None, repr=False)  # `a_i(p)`: conditions × productions of `skeleton`

    @property
    def ends_chain(self) -> bool:
        """True when the total is negative: the round refuses on its own (VI.31(d), (j)(1))."""
        return self.total < 0

    def verify(self, tolerance: float = 0.0) -> bool:
        """Re-check the certificate in exact arithmetic from `exact`, the skeleton and the conditions: the signs,
        `r ≥ 0` at every production, and a total `< 0`, or `≤ 0` with `r > 0` somewhere; and that the numbers shown
        are the doubles of these. A `tolerance` above zero lets a sign, a reduced cost or the total miss by that
        much, and what passes is then no proof."""
        zeta, pi = self.exact
        r, total, size = _read(self.skeleton, self.coefficients, [c.bound for c in self.conditions], zeta, pi)
        shown = (*self.multipliers, *self.potentials.array.tolist(), *self.reduced_costs.array.tolist(), self.total)
        if shown != (*map(_float, zeta), *map(_float, pi), *map(_float, r), _shown_total(total, size)):
            return False
        if not all(_sign_ok(c.sense, z, tolerance) for c, z in zip(self.conditions, zeta)) or min(r) < -tolerance:
            return False
        return total < -tolerance or (total <= tolerance and max(r) > tolerance)


class RefusedConditions(Refused):
    """No law on derivations meets the count conditions; `chain` proves it (VI.31(d), (j)), every round of it
    checked in exact arithmetic.

    `chain` holds one certificate per round of the peel: every round but the last has total `≤ 0`
    and certifies its `forced_zero`; the last has total `< 0` on the skeleton the earlier rounds
    left. `certificate` is the last one (the whole proof when the chain has one round).
    """

    def __init__(self, reason: str, chain: Sequence[Certificate]):
        super().__init__(reason)
        self.chain = tuple(chain)
        self.certificate = self.chain[-1]


@dataclass(frozen=True, eq=False)
class Peel:
    """The peeled skeleton on which a strictly positive flow vector meets the conditions (VI.31(j)(2)).

    `grammar` is the masked skeleton, preconditioned (`grammar.pruned`: the orphans); `kept` the
    position in the original skeleton of each of its productions; `chain` the rounds that peeled it
    (empty: nothing was forced to zero).
    """

    grammar: Any
    kept: np.ndarray
    chain: tuple[Certificate, ...]


# -- the peel -------------------------------------------------------------------------------------


def peel(g: Any, conditions: tuple, A: sp.csr_matrix, b: np.ndarray, senses: Sequence[str]) -> Peel:
    """Peel the forced zeros round by round (VI.31(j)). Returns the peeled skeleton (`Peel`), or
    raises `RefusedConditions` carrying the chain when a round's total is negative."""
    keep = np.ones(len(g.productions), dtype=bool)
    G, kept, chain = g, np.arange(len(g.productions)), []
    for _ in range(len(g.productions) + 1):  # each round masks one production at least
        cert = _round(G, kept, g, conditions, A[:, kept], b, senses)
        if cert is None:
            return Peel(G, kept, tuple(chain))
        chain.append(cert)
        if cert.ends_chain:
            raise RefusedConditions(_reason(chain), chain)
        keep[[g.production_positions[key] for key in cert.forced_zero]] = False
        try:
            G, kept = g.restricted(keep)
        except NotProductive as err:  # the start cannot finish, by a total within rounding of zero (`_shown_total`)
            raise SolveFailed("the forced zeros leave the start without a finite derivation, but the total that would refuse "
                              f"the conditions is within rounding of the numbers it is summed from: {err}") from None
    raise SolveFailed("the peel did not settle in one round per production")


def _round(G: Any, kept: np.ndarray, g: Any, conditions: tuple, A: sp.csr_matrix, b: np.ndarray,
           senses: Sequence[str]) -> Certificate | None:
    """One round on the skeleton `G`: a proved certificate of negative total, else a proved one
    of total `≤ 0` with a positive reduced cost somewhere, else None (`SolveFailed` where the linear programs find
    one of these and its proof fails).

    Variables `x = (ζ, π)`, the conditions at size one (`unit_scales`); `r = R x`, `total = t·x`. First:
    minimise the total with `r ≥ 0` and `total ≥ −1`. Else: maximise `Σ_p r(p)` with `0 ≤ r ≤ 1` and
    `total ≤ 0`."""
    V, P = len(G.rules), len(G.productions)
    incidence = sp.csr_matrix((np.ones(P), (np.arange(P), G.prod_rule)), shape=(P, V))
    unit = unit_scales(A, b)
    R = sp.hstack([sp.csr_matrix(A.T @ sp.diags(1.0 / unit)), incidence - G.C_sparse], format="csr")  # P × (k + V)
    t = np.concatenate([b / unit, np.eye(1, V, G.start_index).ravel()])
    bounds = [_sign_bounds(s) for s in senses] + [(None, None)] * V

    strict = linprog(t, A_ub=sp.vstack([-R, sp.csr_matrix(-t)], format="csr"),
                     b_ub=np.concatenate([np.zeros(P), [1.0]]), bounds=bounds, method="highs")
    if strict.status == 0 and strict.fun < -CERTIFICATE_TOLERANCE:
        cert = _prove(G, kept, g, conditions, A, R, t, unit, strict.x)
        if cert is not None and cert.ends_chain:
            return cert
    face = linprog(-np.asarray(R.sum(axis=0)).ravel(), A_ub=sp.vstack([-R, R, sp.csr_matrix(t)], format="csr"),
                   b_ub=np.concatenate([np.zeros(P), np.ones(P), [0.0]]),
                   bounds=bounds, method="highs")
    if face.status == 0 and -face.fun > CERTIFICATE_TOLERANCE:
        cert = _prove(G, kept, g, conditions, A, R, t, unit, face.x)
        if cert is None:
            raise SolveFailed("the linear programs find productions that no law meeting the count conditions uses, but the "
                              "certificate could not be proved in exact arithmetic, and nothing is claimed of the "
                              "conditions; state them with more room")
        return cert
    return None


def _prove(G: Any, kept: np.ndarray, g: Any, conditions: tuple, A: sp.csr_matrix, R: sp.csr_matrix, t: np.ndarray,
           unit: np.ndarray, x: np.ndarray) -> Certificate | None:
    """The certificate at the linear program's answer `x`, proved in fractions, or None. Where `x` itself does not
    pass, the vertex it stands for does: the inequalities it meets with equality, solved exactly."""
    k = len(conditions)
    bounds = [c.bound for c in conditions]
    for point in ([Fraction(v) for v in x.tolist()], _exact_point(R, t, x)):
        if point is None:
            continue
        zeta = tuple(z / Fraction(u) for z, u in zip(point[:k], unit.tolist()))  # in the caller's units
        pi = tuple(point[k:])
        r, total, size = _read(G, A, bounds, zeta, pi)
        if min(r) < 0 or not all(_sign_ok(c.sense, z, 0) for c, z in zip(conditions, zeta)):
            continue
        forced = np.array([v > CERTIFICATE_TOLERANCE for v in r])
        stuck = productivity(G.C_sparse[~forced], G.prod_rule[~forced], len(G.rules))[0] <= 0
        if total <= 0 and stuck.any():  # rules left with no finite derivation: their users are forced to zero too
            least = min(v for v, f, R in zip(r, forced, G.prod_rule) if f and stuck[R])
            pi = tuple(v - least / 2 if stuck[R] else v for R, v in enumerate(pi))
            before, (r, total, size) = r, _read(G, A, bounds, zeta, pi)
            forced |= np.array([v > w for v, w in zip(r, before)])
        if (total < 0 and -total > Fraction(ROUNDING) * size) or (total <= 0 and forced.any()):
            break
    else:
        return None
    whole = G is g
    return Certificate(
        conditions=conditions,
        multipliers=tuple(_float(z) for z in zeta),
        potentials=G.rule_map(np.array([_float(v) for v in pi])),
        reduced_costs=G.production_map(np.array([_float(v) for v in r])),
        total=_shown_total(total, size),
        forced_zero=tuple(g.productions[kept[i]].key for i in np.flatnonzero(forced)),
        grammar=None if whole else G,
        kept=None if whole else kept,
        exact=(zeta, pi),
        skeleton=G,
        coefficients=A,
    )


def _shown_total(total: Fraction, size: Fraction) -> float:
    """The total as a double, zero when it is within a rounding of the numbers it is summed from."""
    return _float(total) if -total > Fraction(ROUNDING) * size else 0.0


def _read(G: Any, A: sp.csr_matrix, bounds: Sequence[float], zeta: Sequence[Fraction],
          pi: Sequence[Fraction]) -> tuple[list[Fraction], Fraction, Fraction]:
    """`(r, total, size)` in fractions: the reduced costs, the total and the sizes it is summed from."""
    columns, C = sp.csr_matrix(A.T), G.C_sparse
    a_ptr, a_idx, a_val = columns.indptr.tolist(), columns.indices.tolist(), columns.data.tolist()
    c_ptr, c_idx, c_val = C.indptr.tolist(), C.indices.tolist(), C.data.tolist()
    r = []
    for p, R in enumerate(G.prod_rule.tolist()):
        value = pi[R]
        for j in range(a_ptr[p], a_ptr[p + 1]):
            value += zeta[a_idx[j]] * Fraction(a_val[j])
        for j in range(c_ptr[p], c_ptr[p + 1]):
            value -= int(c_val[j]) * pi[c_idx[j]]
        r.append(value)
    terms = [z * Fraction(b) for z, b in zip(zeta, bounds)] + [pi[G.start_index]]
    return r, sum(terms, Fraction(0)), sum(map(abs, terms), Fraction(0))


def _exact_point(R: sp.csr_matrix, t: np.ndarray, x: np.ndarray) -> list[Fraction] | None:
    """The exact solution of the equations the linear program's answer `x` meets: a reduced cost at `0` or `1`, the
    total at `0` or `−1`, a variable at `0`, each to `CERTIFICATE_TOLERANCE`. Gaussian elimination in fractions,
    the shortest equation first; a variable the equations leave free keeps its double. None when the equations
    contradict each other or take more than `EXACT_WORK` operations."""
    rows: list[tuple[dict[int, Fraction], Fraction]] = [({j: Fraction(1)}, Fraction(0)) for j in np.flatnonzero(x == 0)]
    whole = sp.vstack([R, sp.csr_matrix(t)], format="csr")
    values = whole @ x
    for i, v in enumerate(values.tolist()):
        for level in (0, 1 if i < len(values) - 1 else -1):
            if abs(v - level) <= CERTIFICATE_TOLERANCE:
                a, b = whole.indptr[i], whole.indptr[i + 1]
                rows.append(({j: Fraction(c) for j, c in zip(whole.indices[a:b].tolist(), whole.data[a:b].tolist())
                              if c != 0}, Fraction(level)))
                break
    row = [dict(r) for r, _ in rows]
    rhs = [h for _, h in rows]
    uses: dict[int, set[int]] = {}
    for i, r in enumerate(row):
        for j in r:
            uses.setdefault(j, set()).add(i)
    queue = [(len(r), i) for i, r in enumerate(row)]
    heapq.heapify(queue)
    pivots, done, work = [], [False] * len(row), 0
    while queue:
        length, i = heapq.heappop(queue)
        if done[i] or length != len(row[i]):
            continue  # settled, or queued again since at its present length
        done[i] = True
        if not row[i]:
            if rhs[i] != 0:
                return None
            continue
        j = min(row[i], key=lambda v: len(uses[v]))
        for v in row[i]:
            uses[v].discard(i)
        pivots.append((i, j))
        for q in list(uses[j]):
            factor = row[q][j] / row[i][j]
            for v, c in row[i].items():
                value = row[q].get(v, 0) - factor * c
                if value == 0:
                    del row[q][v]
                    uses[v].discard(q)
                else:
                    row[q][v] = value
                    uses[v].add(q)
            rhs[q] -= factor * rhs[i]
            work += len(row[i])
            heapq.heappush(queue, (len(row[q]), q))
        if work > EXACT_WORK:
            return None
    point = [Fraction(v) for v in x.tolist()]
    for i, j in reversed(pivots):
        rest = sum((c * point[v] for v, c in row[i].items() if v != j), Fraction(0))
        point[j] = (rhs[i] - rest) / row[i][j]
    return point


def _float(q: Fraction) -> float:
    """The double nearest `q`; one past the largest double is that double, a nonzero one below the smallest is it."""
    try:
        value = float(q)
    except OverflowError:
        return float(np.copysign(np.finfo(float).max, 1 if q > 0 else -1))
    return value if value != 0 or q == 0 else float(np.copysign(np.finfo(float).smallest_subnormal, 1 if q > 0 else -1))


def _reason(chain: list[Certificate]) -> str:
    last = chain[-1]
    if len(chain) == 1:
        return ("no law on derivations meets the count conditions (refusal certificate: "
                f"total {last.total:.6g} < 0)")
    zeros = ", ".join(str(p) for c in chain[:-1] for p in c.forced_zero)
    return (f"no law on derivations meets the count conditions: {len(chain) - 1} round(s) of the peel "
            f"force {zeros} to zero, and on the skeleton left a certificate has total {last.total:.6g} < 0 "
            "(a chain of certificates, VI.31(j))")


# -- helpers ---------------------------------------------------------------------------------------


def _sign_bounds(sense: str) -> tuple[float | None, float | None]:
    return {"<=": (0.0, None), ">=": (None, 0.0), "==": (None, None)}[sense]


def _sign_ok(sense: str, z: Any, tolerance: float) -> bool:
    return {"<=": z >= -tolerance, ">=": z <= tolerance, "==": True}[sense]
