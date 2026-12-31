"""The bottleneck and the dearest chain of calls: the least possible dearest step of a derivation, and the tail of
the charge a derivation piles up along one path from its root.

**The bottleneck charge (II.D26).** At a charge `γ` (or any real table on the productions) the bottleneck charge of a
rule is the least possible dearest step of a derivation from it, and through a production the larger of its own value
and the bottleneck charges of the rules it references:

    bt_γ(R) = min_{τ∈Der(R)} max_{u∈τ} γ(p_u),     bt_γ(p) = max(γ(p), max_{S∈dest(p)} bt_γ(S)).

It is the greatest solution of the minimax system `y(R) = min_{p∈out(R)} bt_y(p)`, the limit of its iteration from
`+∞` (II.60(a)); `bottleneck_charge` runs that iteration, which is exact after at most `|V|` rounds (a derivation
attaining `bt_γ(R)` can be taken of height at most `|V|`) and is stopped when a round changes nothing. `N_G`
(`shallow_node_bound`) is the largest number of nodes of a derivation in which every path from the root to a leaf
carries at most `|V|` nodes.

**The bottleneck bounds (II.60(b), (c)).** At every priced grammar,
`bt_γ(R) ≤ Γ̄(R) ≤ (max_{R′} n_{R′}/min_p m_p)^{|V|} N_G bt_γ(R)` and
`P(p|R) ≤ (m_p/n_R)(max_{R′} n_{R′}/min_{p′} m_{p′})^{|V|} N_G bt_γ(R)/bt_γ(p)`; the factor reads the skeleton and the
shares, never the charge. `bottleneck_bounds` reads both sides, the factor in logarithms (it is astronomically large on
a grammar of many rules, and the upper sides are then `inf` in floats: true, and no information).

**The dearest chain of calls (I.56).** A node has `x` of charge above it when the charges of the productions at its
strict ancestors sum to `x`. For a proper law `Q`, a table `γ` and a rate `𝔱 ≥ 0`, the mean matrix discounted by the
charge is `M^γ_𝔱(R, S) = Σ_p Q(p|R) e^{𝔱γ(p)} c_p(S)` (`discounted_mean_matrix`; `M^γ_0 = M_Q`), a reading of `Q` and
`γ`. If `Q` is subcritical, `h ≥ 0`, `M^γ_𝔱 h ≤ h` and `0 < c ≤ h`, a derivation from `R` has a node with at least `x`
of charge above it with probability at most `e^{−𝔱x} h(R)/c` (I.56(b)). At a priced grammar the vector is the solved
charge and `c` the least charge: the inequality `M^γ_𝔱 Γ̄ ≤ Γ̄` at `Q = P` is the row condition

    Σ_{p∈out(R)} (m_p/n_R) e^{𝔱γ(p)} (1 − γ(p)/Γ̄(p)) ≤ 1     at every rule,

read off the shares and the solved charges (I.56(c)); the row is nondecreasing in `𝔱` and below one at `𝔱 = 0`, so the
rates that satisfy it are an interval from zero, and `chain_rate` finds its right end by bisection (the largest rate found
to satisfy it in floats). `dearest_chain` returns the reading (`DearestChain`): `node_tail(x)` is the bound on a node
with at least `x` of charge above it, `height_tail(x)` the bound `e^{𝔱b} e^{−𝔱x} h(R)/c` on the charged height
exceeding `x ≥ 0`, `b` the largest charge (I.56(e)). `law_chain` reads a caller's law: at a vector the caller gives
(I.56(b)), or at the Perron vector of an irreducible `M^γ_𝔱` of spectral radius at most one (I.56(f)).

## Implements
II.D26 (`bottleneck_charge`, `shallow_node_bound`; Lean `PricedGrammars.Skeleton.bottleneckCharge`,
`PricedGrammars.Skeleton.prodBottleneckCharge`, `PricedGrammars.Skeleton.shallowNodeBound`); II.60(a) (the iteration
from `+∞`; `PricedGrammars.Book.ChapterII.bottleneckCharge_greatest_fixedPoint_bottleneckStep`), (b), (c)
(`bottleneck_bounds`; `PricedGrammars.Book.ChapterII.bottleneckCharge_le_solvedCharge_le_mul`,
`PricedGrammars.Book.ChapterII.output_le_bottleneckCharge_div`), G4. I.56 (G99): the discounted mean matrix
(`PricedGrammars.Book.ChapterI.chargeDiscountedMeanMatrix_zero`), (b) and (f) (`law_chain`;
`PricedGrammars.Book.ChapterI.derivationMeasure_hasChargeDepth_le_div`,
`PricedGrammars.Book.ChapterI.derivationMeasure_hasChargeDepth_le_of_perron`), (c) and (e) (`chain_rate`,
`dearest_chain`; `PricedGrammars.Book.ChapterI.derivationMeasure_hasChargeDepth_le`,
`PricedGrammars.Book.ChapterI.exists_pos_chargeDepthRow`,
`PricedGrammars.Book.ChapterI.derivationMeasure_lt_chargedHeight_le`). I.56(a), (d) and (g) are read through these
(the tests say how).

## Scope
Readings: a caller's law is read, never installed, and no probability row is formed or edited; every function returns
numbers, arrays or a frozen report. A charge goes through `charge.resolve`; a component family is read at its frozen
values on the full grammar. `table=` gives any real table on the productions instead (II.D26 and I.56(b), (f) read one),
which is read as it is. A cut pricing is refused by `bottleneck_bounds` and `dearest_chain`: the statements read the
pricing of the full grammar. Floating point: the row condition and `M^γ_𝔱 h ≤ h` are checked to a relative slack of
`ROW_SLACK`; `law_chain` checks the law proper to `chart.ROW_TOLERANCE` and subcritical by a checked certificate of its spectral radius (a law
within rounding of critical is `Undecided`); the upper sides of `bottleneck_bounds` are rounded outward; the
Perron vector is a dense eigenvector (tens of rules). `shallow_node_bound` is an exact integer; its loop is in Python, for
grammars of tens of rules (`bottleneck_bounds` reads it in logarithms, at every size). Not claimed: that a tail falls at
the rate read (the bounds are upper bounds), or which rate is the exact one (I.56).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import numpy as np
from scipy.sparse import csgraph

from .. import charge as charges
from ..certify import certify_radius, up
from ..chart import ROW_TOLERANCE, per_production, per_rule
from ..errors import InvalidArgument, Refused, SolveFailed, Undecided
from ..grammar import Grammar, NamedArray, ProductionMap
from . import common

__all__ = [
    "BISECTION_STEPS", "ROW_SLACK", "Bottleneck", "BottleneckBounds", "DearestChain", "bottleneck_bounds",
    "bottleneck_charge", "chain_rate", "dearest_chain", "discounted_mean_matrix", "law_chain", "shallow_node_bound",
]

ROW_SLACK = 1e-12  # relative slack of the float checks `row ≤ 1`, `M h ≤ h`
BISECTION_STEPS = 200


# -- the bottleneck charge (II.D26, II.60(a)) ---------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class Bottleneck:
    """The bottleneck charge at a table (II.D26): `rule` is `bt(R)` by rule, `through` is `bt(p)` by production,
    `rounds` the number of rounds of the iteration from `+∞` until a round changed nothing (II.60(a))."""

    rule: NamedArray
    through: ProductionMap
    rounds: int


def _table(grammar: Grammar, charge: Any, table: Any) -> np.ndarray:
    """The values on the productions: `table` as given (any real values), else the charge through `charge.resolve`."""
    if table is not None:
        if charge is not None:
            raise InvalidArgument("give a charge or a table, not both")
        values = per_production(grammar, table, "table")
        if not np.all(np.isfinite(values)):
            raise InvalidArgument("table: one finite real value per production")
        return values
    return np.asarray(charges.resolve(charge, grammar).values, dtype=float)


def _children_max(grammar: Grammar, y: np.ndarray) -> np.ndarray:
    """`max_{S∈dest(p)} y(S)` per production, `-inf` at a production that references nothing."""
    C = grammar.C_sparse
    out = np.full(C.shape[0], -np.inf)
    starts = C.indptr[:-1]
    has = np.diff(C.indptr) > 0
    if C.nnz:
        out[has] = np.maximum.reduceat(y[C.indices], starts[has])
    return out


def _bottleneck(grammar: Grammar, values: np.ndarray) -> tuple[np.ndarray, np.ndarray, int]:
    k = len(grammar.rules)
    y = np.full(k, np.inf)
    for rounds in range(1, k + 3):
        through = np.maximum(values, _children_max(grammar, y))
        new = np.full(k, np.inf)
        np.minimum.at(new, grammar.prod_rule, through)
        if np.array_equal(new, y):
            return y, through, rounds
        y = new
    raise SolveFailed("the minimax iteration did not settle in |V| + 2 rounds")  # pragma: no cover (II.60(a))


def bottleneck_charge(grammar: Grammar, charge: Any = None, *, table: Any = None) -> Bottleneck:
    """`bt(R)` and `bt(p)` (II.D26) at a charge (default the step charge) or at a real table, by the iteration of the
    minimax system from `+∞` (II.60(a)): the greatest solution, which can exceed the least (witness `W-II.60(a)`)."""
    values = _table(grammar, charge, table)
    y, through, rounds = _bottleneck(grammar, values)
    return Bottleneck(grammar.rule_map(y), grammar.production_map(through), rounds)


def _shallow_counts(grammar: Grammar) -> list[int | None]:
    """`f(R)`, the largest node count of a derivation from `R` of height at most `|V|` (None: no such derivation)."""
    C = grammar.C_sparse
    k = len(grammar.rules)
    rows = [list(zip(C.indices[C.indptr[p]:C.indptr[p + 1]].tolist(), C.data[C.indptr[p]:C.indptr[p + 1]].tolist()))
            for p in range(C.shape[0])]
    f: list[int | None] = [None] * k  # height at most 0: no derivation (every derivation applies a production)
    for _ in range(k):
        new: list[int | None] = [None] * k
        for p, refs in enumerate(rows):
            if any(f[S] is None for S, _ in refs):
                continue
            count = 1 + sum(int(c) * f[S] for S, c in refs)
            R = int(grammar.prod_rule[p])
            if new[R] is None or count > new[R]:
                new[R] = count
        f = new
    return f


def shallow_node_bound(grammar: Grammar) -> int:
    """`N_G` (II.D26): the largest number of nodes of a derivation of `grammar` (from any rule) with at most `|V|`
    nodes on every path from the root to a leaf. Exact; a Python loop of `|V|` rounds over the productions."""
    return max(c for c in _shallow_counts(grammar) if c is not None)


def _log_shallow_node_bound(grammar: Grammar) -> float:
    """`ln N_G` by the same recursion in logarithms, vectorised: for a grammar of any size."""
    C = grammar.C_sparse
    k = len(grammar.rules)
    r = grammar.prod_rule
    lf = np.full(k, -np.inf)
    counts = np.diff(C.indptr)
    starts = C.indptr[:-1]
    has = counts > 0
    logc = np.log(C.data.astype(float)) if C.nnz else np.zeros(0)
    for _ in range(k):
        dead = np.zeros(C.shape[0], dtype=bool)
        total = np.zeros(C.shape[0])  # ln Σ_S c_p(S) f(S), -inf for a production with no reference
        total[:] = -np.inf
        if C.nnz:
            child = lf[C.indices]
            dead[has] = np.minimum.reduceat(child, starts[has]) == -np.inf
            terms = logc + np.where(np.isfinite(child), child, 0.0)
            peak = np.maximum.reduceat(terms, starts[has])
            sums = np.add.reduceat(np.exp(terms - np.repeat(peak, counts[has])), starts[has])
            total[has] = peak + np.log(sums)
        lp = np.logaddexp(0.0, total)
        lp[dead] = -np.inf
        new = np.full(k, -np.inf)
        np.maximum.at(new, r, lp)
        lf = new
    return float(np.max(lf))


@dataclass(frozen=True, eq=False)
class BottleneckBounds:
    """II.60(b), (c) at a priced grammar.

    - `bottleneck`: `bt_γ(R)`; `through`: `bt_γ(p)`; `solved_charge`: `Γ̄(R)`;
    - `log_factor`: `ln[(max_{R′} n_{R′}/min_p m_p)^{|V|} N_G]`, the factor of the upper bound (it reads the skeleton
      and the shares, never the charge); `factor` its float value (`inf` past the floats);
    - `upper`: `factor · bt_γ(R)` (II.60(b)); `row_bound`: `(m_p/n_R) · factor · bt_γ(R)/bt_γ(p)` (II.60(c));
    - `probabilities`: the pricing output `P(p|R)` the rows bound.
    """

    bottleneck: NamedArray
    through: ProductionMap
    solved_charge: NamedArray
    probabilities: ProductionMap
    log_factor: float
    upper: NamedArray
    row_bound: ProductionMap

    @property
    def factor(self) -> float:
        """The factor of the upper bound, `e^{log_factor}` (`inf` past the floats)."""
        return math.exp(self.log_factor) if self.log_factor < 709.0 else math.inf


def _rate(rate: Any) -> float:
    t = common.real(rate, "rate")
    if t < 0:
        raise InvalidArgument(f"rate: a number at least zero, got {rate!r}")
    return t


def _full_pricing(priced: Any, what: str) -> None:
    if priced.cut:
        raise Refused(f"{what} reads the pricing of the full grammar, and this is a cut pricing (II.D13): price the "
                      "full grammar at the frozen values as a fixed charge")


def bottleneck_bounds(priced: Any) -> BottleneckBounds:
    """The bottleneck bounds on the solved charge and the rows of a priced grammar (II.60(b), (c); G4)."""
    _full_pricing(priced, "bottleneck_bounds")
    grammar = priced.grammar
    gamma = np.asarray(priced.charge.array, dtype=float)
    bt, through, _ = _bottleneck(grammar, gamma)
    log_m = np.asarray(priced.shares.log, dtype=float)
    log_factor = (len(grammar.rules) * (math.log(float(np.max(grammar.n))) - float(np.min(log_m)))
                  + _log_shallow_node_bound(grammar))
    r = grammar.prod_rule
    # the factor's logarithm is a sum over |V| rounds, each within a few units of rounding of its terms: moved up by
    # more than the sum of those, and each upper side by the rounding of the logarithms it adds
    eps = np.finfo(float).eps
    arity = int(np.max(np.diff(grammar.C_sparse.indptr), initial=0))
    log_factor = float(up(log_factor + 8 * eps * len(grammar.rules) * (abs(log_factor) + arity + 2)))
    slack = 8 * eps * (log_factor + float(np.max(np.abs(log_m))) + 3 * float(np.max(np.abs(np.log(gamma)))) + 10)
    with np.errstate(over="ignore"):
        upper = up(np.exp(log_factor + np.log(bt) + slack))
        rows = up(np.exp(log_m - np.log(grammar.n[r]) + log_factor + np.log(bt[r]) - np.log(through) + slack))
    return BottleneckBounds(grammar.rule_map(bt), grammar.production_map(through), priced.solved_charge,
                            priced.probabilities, float(log_factor), grammar.rule_map(upper),
                            grammar.production_map(rows))


# -- the dearest chain of calls (I.56) --------------------------------------------------------------------------


def discounted_mean_matrix(grammar: Grammar, law: Any, rate: float, charge: Any = None, *, table: Any = None
                           ) -> np.ndarray:
    """`M^γ_𝔱(R, S) = Σ_p Q(p|R) e^{𝔱γ(p)} c_p(S)` (I.56), dense, for the rows `law` (an array or a mapping per
    production), a rate and a charge or a real table: a reading of `Q` and `γ`; `M^γ_0 = M_Q`."""
    Q = common.given_law(grammar, law)
    if not np.all(np.isfinite(Q)) or np.any(Q < 0):
        raise InvalidArgument("law: one nonnegative value per production")
    values = _table(grammar, charge, table)
    with np.errstate(over="ignore", under="ignore", divide="ignore"):
        weights = np.where(Q > 0, np.exp(np.log(np.where(Q > 0, Q, 1.0)) + common.real(rate, "rate") * values), 0.0)
    C = grammar.C_sparse
    M = np.zeros((len(grammar.rules),) * 2)
    rows = np.repeat(grammar.prod_rule, np.diff(C.indptr))
    np.add.at(M, (rows, C.indices), np.repeat(weights, np.diff(C.indptr)) * C.data)
    return M


@dataclass(frozen=True, eq=False)
class DearestChain:
    """The tail of the dearest chain of calls (I.56) on `grammar`: a rate `𝔱`, a vector `h` with `M^γ_𝔱 h ≤ h`, its floor
    `c ≤ h` and the largest value `b` of the table.

    `source` is "pricing" (I.56(c): `h = Γ̄`, `c = γ_min`), "vector" (I.56(b): the caller's `h`, `c = min h`) or
    "perron" (I.56(f): the Perron vector, `c = min v`). `row` is the row condition at `𝔱` by rule (the vector
    `M^γ_𝔱 h / h`: at a pricing, `Σ_p (m_p/n_R) e^{𝔱γ(p)}(1 − γ(p)/Γ̄(p))`), at most one.
    """

    grammar: Grammar
    rate: float
    vector: NamedArray
    floor: float
    largest: float
    row: NamedArray
    source: str

    def node_tail(self, x: float) -> NamedArray:
        """`e^{−𝔱x} h(R)/c` by rule: the bound on the probability that a derivation from `R` has a node with at least
        `x` of charge above it (I.56(b), (c), (f)); any real `x`."""
        return self._tail(-self.rate * common.real(x, "x"))

    def height_tail(self, x: float) -> NamedArray:
        """`e^{𝔱b} e^{−𝔱x} h(R)/c` by rule, `b` the largest value of the table: the bound on the probability that the
        charged height of a derivation from `R` exceeds `x ≥ 0` (I.56(e); I.56(a)'s second half and (b) at `x − b`)."""
        x = common.real(x, "x")
        if x < 0:
            raise InvalidArgument("height_tail reads x ≥ 0 (I.56(e))")
        return self._tail(self.rate * (self.largest - x))

    def _tail(self, exponent: float) -> NamedArray:
        """`e^{exponent} h(R)/c`, formed in logarithms: neither factor leaves the floats before the product does."""
        with np.errstate(over="ignore", under="ignore"):
            return self.grammar.rule_map(np.exp(exponent + np.log(self.vector.array) - math.log(self.floor)))


def _pricing_row(priced: Any, rate: float) -> np.ndarray:
    grammar = priced.grammar
    gamma = np.asarray(priced.charge.array, dtype=float)
    x = np.asarray(priced.solved_charge.array, dtype=float)
    r = grammar.prod_rule
    # 1 − γ(p)/Γ̄(p) = (Σ_S c_p(S) Γ̄(S))/Γ̄(p), read without the cancellation
    lean = (grammar.C_sparse @ x) / np.asarray(priced.solved_charge_through.array, dtype=float)
    with np.errstate(over="ignore", under="ignore", divide="ignore"):
        terms = np.exp(common.logs(priced.shares) - np.log(grammar.n[r]) + rate * gamma + np.log(lean))
    return np.bincount(r, terms, minlength=len(grammar.rules))


def chain_rate(priced: Any) -> float:
    """The largest rate `𝔱` (found by bisection, a float that satisfies it) of the row condition of I.56(c),
    `Σ_{p∈out(R)} (m_p/n_R) e^{𝔱γ(p)}(1 − γ(p)/Γ̄(p)) ≤ 1` at every rule: positive at every priced grammar
    (`PricedGrammars.Book.ChapterI.exists_pos_chargeDepthRow`); `inf` when no production references a rule."""
    _full_pricing(priced, "chain_rate")
    if priced.grammar.C_sparse.nnz == 0:
        return math.inf

    def holds(t: float) -> bool:
        return bool(np.all(_pricing_row(priced, t) <= 1.0))

    if not holds(0.0):  # pragma: no cover (I.13(c): the row at zero is 1 − d(R)/Γ̄(R) < 1)
        raise InvalidArgument("the row condition fails at rate zero: not a solved pricing")
    lo, hi = 0.0, 1.0 / float(np.max(priced.charge.array))
    while holds(hi):
        lo, hi = hi, 2.0 * hi
    for _ in range(BISECTION_STEPS):
        mid = 0.5 * (lo + hi)
        if mid <= lo or mid >= hi:
            break
        if holds(mid):
            lo = mid
        else:
            hi = mid
    return lo


def dearest_chain(priced: Any, rate: float | None = None) -> DearestChain:
    """The tail of the dearest chain of calls at a priced grammar (I.56(c), (e); G99): `h = Γ̄`, `c = γ_min`, at
    `rate` (default `chain_rate(priced)`), which must satisfy the row condition (to `ROW_SLACK`). On a grammar in
    which no production references a rule every rate satisfies it, and the caller gives the one to read."""
    _full_pricing(priced, "dearest_chain")
    if rate is None and priced.grammar.C_sparse.nnz == 0:
        raise InvalidArgument("rate: no production of this grammar references a rule, so nothing lies above a node "
                              "and every rate satisfies the row condition: give the finite rate to read")
    t = _rate(chain_rate(priced) if rate is None else rate)
    row = _pricing_row(priced, t)
    if np.any(row > 1.0 + ROW_SLACK):
        raise InvalidArgument(f"the row condition of I.56(c) fails at rate {t!r}: largest row {float(row.max())!r}")
    gamma = np.asarray(priced.charge.array, dtype=float)
    return DearestChain(priced.grammar, t, priced.solved_charge, float(gamma.min()), float(gamma.max()),
                        priced.grammar.rule_map(row), "pricing")


def _irreducible(M: np.ndarray) -> bool:
    if len(M) == 1:
        return True
    count, _ = csgraph.connected_components(M > 0, directed=True, connection="strong")
    return count == 1


def law_chain(grammar: Grammar, law: Any, rate: float, charge: Any = None, *, table: Any = None,
              vector: Any = None) -> DearestChain:
    """The tail of the dearest chain of calls at a caller's proper, subcritical law (I.56(b), (f)), read and not
    installed. With `vector` (one value per rule, or `{rule: h}`), it must be nonnegative with `M^γ_𝔱 h ≤ h` (to
    `ROW_SLACK`) and positive at every rule (I.56(b), `c = min h`). Without, `M^γ_𝔱` must be irreducible with spectral
    radius at most one, and `h` is its Perron vector (I.56(f), `c = min v`)."""
    t = _rate(rate)
    Q = common.given_law(grammar, law)
    if not np.all(np.isfinite(Q)) or np.any(Q < 0):
        raise InvalidArgument("law: one nonnegative value per production")
    sums = np.bincount(grammar.prod_rule, Q, minlength=len(grammar.rules))
    if np.any(np.abs(sums - 1.0) > ROW_TOLERANCE):
        raise InvalidArgument("law: the rows of a proper law sum to one (I.56)")
    radius = certify_radius(discounted_mean_matrix(grammar, Q, 0.0, table=np.zeros(len(Q))))
    if radius.infinite:
        raise Refused("law_chain reads a subcritical law (I.56(b)); this one is not",
                      spectral_radius=radius.float_estimate)
    if radius.undecided:
        raise Undecided("law_chain reads a subcritical law (I.56(b)), and the floats cannot tell whether this one is: "
                        f"{radius.describe()}", radius, radius.float_estimate)
    values = _table(grammar, charge, table)
    M = discounted_mean_matrix(grammar, Q, t, table=values)
    if vector is None:
        if not _irreducible(M):
            raise InvalidArgument("the discounted mean matrix is reducible: give a vector it does not raise (I.56(b))")
        eig, vecs = np.linalg.eig(M)
        k = int(np.argmax(eig.real))
        rho = float(eig[k].real)
        if rho > 1.0 + ROW_SLACK:
            raise InvalidArgument(f"the discounted mean matrix has spectral radius {rho!r} > 1 at rate {t!r} (I.56(f))")
        h = np.abs(vecs[:, k].real)
        source = "perron"
    else:
        h = per_rule(grammar, vector, "vector", positive=False)
        if not np.all(np.isfinite(h)) or np.any(h < 0):
            raise InvalidArgument("vector: one finite nonnegative value per rule")
        source = "vector"
    if np.any(h <= 0):
        raise InvalidArgument("the vector must be positive at every rule (c = min h > 0)")
    Mh = M @ h
    if np.any(Mh > h * (1.0 + ROW_SLACK)):
        raise InvalidArgument("the discounted mean matrix raises the vector (I.56(b) needs M h ≤ h)")
    return DearestChain(grammar, t, grammar.rule_map(h), float(h.min()), float(values.max()), grammar.rule_map(Mh / h), source)
