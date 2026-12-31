"""Visitation: how often a derivation visits each rule and applies each production.

From a start `s` the expected number of `R`-labelled nodes solves (II.2)

    v_s = 𝟙_s + Mᵀ v_s,        v_s = Σ_k (Mᵀ)^k 𝟙_s,

with `M(R, S) = Σ_p P(p|R) c_p(S)` built from `(m, Γ̄, Γ̄(·))`; the expected number of applications of a
production is `t_s(p) = v_s(R) m_p Γ̄(R) / (n_R Γ̄(p))`, and the expected size is `Σ_R v_s(R)`.

**Enclosures (II.44(a)).** `visits_bracket` encloses the visitation of the EXACT pricing output from
the solve's checked bracket `Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi`, never from the float law: with the row bounds
`P_lo ≤ P ≤ P_hi` it gives (`bracket.row_bounds`), a checked `y ≥ 0`, `y ≤ 𝟙_s + M_loᵀ y`, lies below
`v_s` and a checked `x ≥ 0`, `𝟙_s + M_hiᵀ x ≤ x`, above it (`bracket.visits_bounds`);
`expected_size_bracket` sums them (II.41(a)). At a cut pricing the rows are the cut bracket's cut law
rows and the visitation is read on the full skeleton (II.44(f)).

## Implements
G3 (II.2: visitation is the Neumann series of the mean matrix; II.1(f):
`Σ_R v_s(R) d(R) = Γ̄(s)`, checked in the tests); II.41(a) (counting pointed derivations is
visitation: their total mass is the expected size); II.44(a), (e) (pointing), (f): Lean
`PricedGrammar.visits_bracket_affine_checks`, `nodeCountMass_bracket_enclosure` and their cut forms. The
visitation itself is Lean `PricedGrammars.LawVisitation.visits` (the expected visits as a sum over
complete derivations, true even when infinite), finite at a subcritical law
(`PricedGrammars.LawVisitation.visits_ne_top`) and the Neumann series of the mean matrix
(`PricedGrammars.LawVisitation.toReal_visits`); applications are visits times the row
(`PricedGrammars.LawVisitation.uses_eq_visits_mul`; at a priced grammar,
expected uses are expected visits times the output row,
`PricedGrammars.VisitationNeumann.expectedUses_eq_expectedVisits_mul`); the expected size is
`PricedGrammars.LawVisitation.tsum_prob_mul_nodeCount_eq_sum_visits`. Bridges to the shipped readings:
`PricedGrammars.LawVisitation.visits_ne_top_and_toReal_eq_priced_expectedVisits` (a priced grammar),
whose expected visits are the pricing-coordinate visitation `meanVisitation`
(`PricedGrammars.VisitationNeumann.expectedVisits_eq_meanTreeLawVisitation`); at a cut pricing's cut law rows, the
general `PricedGrammars.LawVisitation.visits_ne_top_and_toReal_eq_expectedVisits` with their
subcriticality `PricedGrammars.Skeleton.CutPricing.isSubcriticalLaw_drawnRows`, and
`PricedGrammars.LawVisitation.toReal_visits_eq_drawnTreeLawVisitation`. II.42(b), (c), (d) and II.43(a) at
every proper law (`law_visits`; Lean `PricedGrammars.Book.ChapterII.uses_eq_visits_mul`, `PricedGrammars.Book.ChapterII.finishProb_eq_one_of_isSubcriticalLaw`, `PricedGrammars.Book.ChapterII.toReal_visits_eq_treeLawVisitation_of_isSubcriticalLaw`, `PricedGrammars.Book.ChapterII.witness_lawVisitsFinishing_uses_ne_visits_mul`,
`PricedGrammars.Book.ChapterII.lawVisitation_tsum_prob_mul_pathStat`), II.41(b), (c) (`pointed_label_law`, `uniform_node_label_law`; `PricedGrammars.Book.ChapterII.pointed_label_law_of_isDrawnRows`, `PricedGrammars.Book.ChapterII.uniform_node_label_of_const_size_of_isDrawnRows`), I.40
(`generation_counts`; `PricedGrammars.Book.ChapterI.lintegral_derivCensus_one_eq_ofReal`, `PricedGrammars.Book.ChapterI.lintegral_derivCensus_eq_meanMat_pow`, G99).

**Any proper law (II.42).** `law_visits` reads the one visitation of II.D4 at ANY proper law `Q` — a
pricing output, a mask's output, an external table, a critical or supercritical law — as the true sums over the
complete derivations, infinite included: with `q` the finishing probabilities (I.31) and `Q̂` the law conditioned
on finishing (I.31(a)), every complete derivation from `s` has `Q(τ) = q_s Q̂(τ)`, so `v^Q_s = q_s v^{Q̂}_s` and
`t^Q_s(p) = q_s v^{Q̂}_s(R) Q̂(p|R)`; `Q̂` is never supercritical, and its visitation is solved top-down over the
strongly connected pieces of its support, `∞` on (and below) a piece of radius one that the start reaches. The
pointed law (II.41(b)) is the visitation normalised; a uniform node of a drawn derivation (II.41(c)) is read by
quadrature of `𝔼[N_R x^{|τ|}]/x` over `x ∈ (0, 1]` (`1/n = ∫_0^1 x^{n−1} dx`); `generation_counts` is `M^k` (I.40).

## Scope
One linear solve per start (four for an enclosure); a start is any rule. Every reading here is of the
pricing's own rows: at a cut pricing, its cut law's rows on the full skeleton (II.D13). The enclosures are
Collatz–Wielandt vectors, not the exact Neumann solves of the row bounds (any `0 ≤ y ≤ v ≤ x` serves II.44(b)).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.sparse import csgraph

from .. import graph, systems
from ..bracket import UnitRow, row_bounds, visit_weighted, visits_bounds
from ..certify import exact_at_least_one, perron
from ..errors import InvalidArgument, SolveFailed, Undecided, WrongType
from ..finishing import conditioned_law, failure_probabilities, finishing_from
from ..grammar import Grammar, NamedArray, ProductionMap
from ..linear import blocks, mean_matrix, resolvent_solve
from ..systems import certified_least_solution
from . import common


def visits(priced: Any, start: str | None = None) -> NamedArray:
    """`v_s(R)`, the expected number of nodes labelled `R` in a derivation from `start` (II.2).

    `v_s = 𝟙_s + Mᵀ v_s`: the start is visited once, and every visit to a rule passes on its
    expected children. Lean: `PricedGrammars.LawVisitation.visits`, read as
    `PricedGrammars.LawVisitation.visits_ne_top_and_toReal_eq_priced_expectedVisits` at a subcritical
    pricing output.
    """
    g = priced.grammar
    return g.rule_map(systems.visitation(g, common.output(priced), common.start_index(g, start)))


def production_visits(priced: Any, start: str | None = None) -> ProductionMap:
    """`t_s(p) = v_s(R) m_p Γ̄(R) / (n_R Γ̄(p))`, the expected number of applications of `p` (II.2).

    Each visit to a rule applies its productions in the proportions of the pricing output. Lean:
    `PricedGrammars.LawVisitation.uses_eq_visits_mul` (uses = visits × row, at a law that finishes with
    probability one) and, at a priced grammar, the shipped
    `PricedGrammars.VisitationNeumann.expectedUses_eq_expectedVisits_mul` (expected uses = expected visits ×
    `m_p Γ̄(R) / (n_R Γ̄(p))`).
    """
    g = priced.grammar
    P = common.output(priced)
    v = systems.visitation(g, P, common.start_index(g, start))
    return g.production_map(v[g.prod_rule] * P)


def expected_size(priced: Any, start: str | None = None) -> float:
    """`𝔼|τ| = Σ_R v_s(R) = ((I − M)^{-1} 1)(s)`, the expected number of production applications from `start`.

    Every node is a visit to some rule; at the unit charge this is `Γ̄(s)` (II.1(b), II.41(a)). Solved
    as `systems.expected_sizes`, the one expected-size solve. Lean:
    `PricedGrammars.LawVisitation.tsum_prob_mul_nodeCount_eq_sum_visits` (expected node count = total
    visits).
    """
    g = priced.grammar
    z = systems.expected_sizes(g, common.output(priced))
    return float(z[common.start_index(g, start)])


def visits_bracket(priced: Any, start: str | None = None) -> tuple[NamedArray, NamedArray]:
    """`(lower, upper)` with `lower ≤ v_s ≤ upper` at every rule, for the exact pricing output (II.44(a)).

    Read from the solve's checked bracket of the solved charges, through the row bounds it gives;
    each end is a vector checked against the transposed system of one bound under outward rounding.
    Raises `Undecided` when a check fails (the upper rows too close to critical for the floats).
    """
    g = priced.grammar
    y, x = visits_bounds(g, row_bounds(priced), common.start_index(g, start))
    return g.rule_map(y), g.rule_map(x)


def expected_size_bracket(priced: Any, start: str | None = None) -> tuple[float, float]:
    """`(lower, upper)` around `𝔼|τ| = Σ_R v_s(R)` for the exact pricing output (II.41(a), II.44(e)):
    clause (b) at the exact row value `1`, the sums of the two visitation ends rounded outward."""
    g = priced.grammar
    return visit_weighted(priced, UnitRow(), common.start_index(g, start))


# ================================================================================================
# The one visitation at any proper law (II.42, II.43(a)); the pointed law and a uniform node (II.41(b), (c));
# the mean matrix counts children at every depth (I.40, G99).

QUADRATURE_NODES = 12  # Gauss–Legendre nodes of a panel for `uniform_node_label_law`, doubled until two rounds agree
QUADRATURE_LIMIT = 192  # the most nodes of a panel tried
QUADRATURE_TOLERANCE = 1e-11  # two rounds agree within this (absolute, on a probability)
PANEL_RATIO = 4.0  # each panel ends this many times farther from x = 1 (in u, x = 1 − u²) than it begins
TOTAL_STEPS = 100  # Newton steps of a tree total (a few are used)
TOTAL_STRIDE = 0.25  # the largest step in ln x from one tree total to the next
SETTLED_STEP = 1e-9  # a Newton step this small has settled: the next would be of the order of its square
NEAR_ONE = 1e-4  # the 1 − x below which a tree total is followed by its distance from one


@dataclass(frozen=True, eq=False)
class LawVisits:
    """The one visitation of a proper law from a start (II.D4, II.42), true values in `[0, ∞]`.

    - `visits[R] = v^Q_s(R) = Σ_τ Q(τ) N_R(τ)` over the complete derivations from `s`;
    - `uses[p] = t^Q_s(p) = Σ_τ Q(τ) N_p(τ)`;
    - `finishing[R] = q_R`, the probability that a derivation from `R` finishes (I.31), at every rule whose
      derivations meet given rows only; `nan` at a rule the start does not reach whose row, or a row below it,
      was not given. The law finishes from `s` when `finishing[s] = 1`, and then `uses = visits × row`
      (II.42(b));
    - `rows`: the law read, one value per production (what was given, `nan` where a rule the start does not
      reach was given no row; nothing is installed).
    """

    grammar: Any
    start: str
    rows: np.ndarray
    visits: NamedArray
    uses: ProductionMap
    finishing: NamedArray

    def mean(self, statistic: Any) -> float:
        """`𝔼_Q[X^f_s] = Σ_τ Q(τ) Σ_{u∈τ} f(p_u)` over the complete derivations, for `f ≥ 0`, in `[0, ∞]`
        (II.43(a)): `Σ_p t^Q_s(p) f(p)`, which is `Σ_R v^Q_s(R) ⟨f⟩^Q_R` when the law finishes from
        `s`. `statistic`: `"size"` (`f ≡ 1`), `{(rule, i): f}` naming every production, or an array over
        productions."""
        if statistic is None:
            raise InvalidArgument("statistic: 'size', or one value per production (a law has no charge of its own)")
        f = common.statistic(self, statistic)
        if np.any(f < 0):
            raise InvalidArgument("II.43(a) reads a finite statistic f >= 0, one value per production")
        t = self.uses.array
        terms = np.where(f > 0, t * f, 0.0)
        return float(np.sum(terms))


def _law_rows(grammar: Any, law: Any, start: int) -> np.ndarray:
    """A proper law as one value per production: every row given is nonnegative and sums to one (within
    `chart.ROW_TOLERANCE`), and the rows the start reaches through the support are given. A row it never reaches
    may be left out, or be all zeros (a mask's output at a rule it cut off): `nan` in the result."""
    from ..chart import ROW_TOLERANCE  # the chart sits at this module's rank in the import order

    Q = common.given_law(grammar, law)
    r, size = grammar.prod_rule, len(grammar.rules)
    support = np.nan_to_num(Q) > 0
    keep = np.flatnonzero(support)
    reached = graph.reachable(grammar.C_sparse[keep], r[keep], size, start)
    missing = reached & (np.bincount(r, np.isnan(Q), minlength=size) > 0)
    if missing.any():
        raise InvalidArgument(f"law: the row of rule {grammar.rules[int(np.flatnonzero(missing)[0])]!r}, which the "
                              "start reaches, must be given")
    absent = ~reached & (np.bincount(r, np.nan_to_num(Q) != 0, minlength=size) == 0)
    sums = np.bincount(r, np.nan_to_num(Q), minlength=size)
    with np.errstate(invalid="ignore"):
        proper = (np.bincount(r, Q < 0, minlength=size) == 0) & (np.abs(sums - 1) <= ROW_TOLERANCE)
    if (~proper & ~absent).any():
        k = int(np.flatnonzero(~proper & ~absent)[0])
        raise InvalidArgument(f"law: the row of rule {grammar.rules[k]!r} must be >= 0 and sum to 1 (a proper law, "
                              f"II.D4), got {Q[r == k].tolist()}")
    return np.where(absent[r], np.nan, Q)


def _reads_whole_law(grammar: Any, Q: np.ndarray) -> np.ndarray:
    """The rules whose derivations meet given rows only: those that reach, through the support, no rule whose
    row is `nan`."""
    size = len(grammar.rules)
    keep = np.flatnonzero(Q > 0)
    absent = np.bincount(grammar.prod_rule, np.isnan(Q), minlength=size) > 0
    return np.array([not absent[graph.reachable(grammar.C_sparse[keep], grammar.prod_rule[keep], size, R)].any()
                     for R in range(size)]) if absent.any() else np.ones(size, dtype=bool)


def _topological_pieces(B: sp.csr_matrix) -> list[np.ndarray]:
    """The strongly connected pieces of the support of `B`, ordered so that every edge goes forward."""
    n = B.shape[0]
    count, labels = csgraph.connected_components(B, directed=True, connection="strong")
    coo = B.tocoo()
    cross = labels[coo.row] != labels[coo.col]
    succ: dict[int, set] = {k: set() for k in range(count)}
    indeg = np.zeros(count, dtype=np.int64)
    for a, b in set(zip(labels[coo.row[cross]].tolist(), labels[coo.col[cross]].tolist())):
        succ[a].add(b)
        indeg[b] += 1
    members = [[] for _ in range(count)]
    for i in range(n):
        members[labels[i]].append(i)
    order, ready = [], [k for k in range(count) if indeg[k] == 0]
    while ready:
        k = ready.pop()
        order.append(np.array(members[k], dtype=np.int64))
        for b in succ[k]:
            indeg[b] -= 1
            if indeg[b] == 0:
                ready.append(b)
    return order


def _exact_at_most_one(block: sp.csr_matrix) -> bool:
    """Whether `ρ(B) ≤ 1` is certified in EXACT rational arithmetic on the stored entries: a vector `u > 0` (the
    float Perron vector, or `𝟙`, read as rationals) with `B u ≤ u` exactly (Collatz–Wielandt)."""
    coo = block.tocoo()
    entries = [(int(i), int(j), Fraction(float(x))) for i, j, x in zip(coo.row, coo.col, coo.data)]
    _, v = perron(block.tocsr())
    for cand in (v, np.ones(block.shape[0])):
        if not np.all(cand > 0):
            continue
        u = [Fraction(float(c)) for c in cand]
        total = [Fraction(0)] * block.shape[0]
        for i, j, x in entries:
            total[i] += x * u[j]
        if all(t <= ui for t, ui in zip(total, u)):
            return True
    return False


def _visits_with_infinities(B: sp.csr_matrix, start: int, law: sp.csr_matrix | None = None) -> np.ndarray:
    """`v = 𝟙_s + Bᵀ v` read as the least solution in `[0, ∞]` for a nonnegative `B` of radius at most one on every
    piece the start reaches: top-down over the strongly connected pieces of the support; a piece with positive
    inflow is solved when its radius is certified below one, and is `∞` when its radius is certified at least one
    (`below_one`, or exactly on the rationals of the stored entries, `certify.exact_at_least_one`); `∞` flows down
    every edge. `law`: the mean matrix of the unconditioned law, read where `B` (the conditioned law, formed from
    float finishing probabilities) sits within rounding of one: a piece on which the law itself is EXACTLY
    critical (radius at least and at most one on the stored rows) finishes with probability one there, so the
    conditioned law is the law and the piece is `∞`. `Undecided` when nothing certifies."""
    n = B.shape[0]
    v = np.zeros(n)
    Bt = B.T.tocsr()
    for piece in _topological_pieces(B):
        inflow = np.zeros(len(piece))
        inflow[piece == start] = 1.0
        rows = Bt[piece]
        outside = np.ones(n, dtype=bool)
        outside[piece] = False
        sub_in = rows[:, np.flatnonzero(outside)]
        known = v[outside]
        with np.errstate(invalid="ignore"):
            for i in range(len(piece)):
                row = sub_in.getrow(i)
                vals = known[row.indices]
                if np.any(np.isinf(vals) & (row.data > 0)):
                    inflow[i] = math.inf
                else:
                    inflow[i] += float(np.dot(row.data, vals))
        if not np.any(inflow > 0):
            continue
        block = B[piece][:, piece].tocsr()
        block.eliminate_zeros()
        if block.nnz == 0:
            v[piece] = inflow
            continue
        if np.any(np.isinf(inflow)):
            v[piece] = math.inf
            continue
        try:
            finite = systems.below_one(block)
        except Undecided:
            finite = None
        if finite:
            v[piece] = resolvent_solve(block, inflow, transpose=True)
            continue
        coo = block.tocoo()
        if finite is False or exact_at_least_one(coo.row, coo.col, [Fraction(float(x)) for x in coo.data],
                                                 block.shape[0]):
            v[piece] = math.inf
            continue
        if law is not None:
            own = law[piece][:, piece].tocsr()
            own_coo = own.tocoo()
            if exact_at_least_one(own_coo.row, own_coo.col, [Fraction(float(x)) for x in own_coo.data],
                                  own.shape[0]) and _exact_at_most_one(own):
                v[piece] = math.inf
                continue
        raise Undecided("the visitation of the law conditioned on finishing meets a piece within rounding of "
                        "critical: no vector certifies its radius on either side of one")
    return v


def law_visits(source: Any, law: Any = None, start: str | None = None) -> LawVisits:
    """The one visitation at any proper law: `v^Q_s` and `t^Q_s` as true sums over the complete derivations from
    `start`, infinite included (II.42(a), (b), (c)).

    `source` is a grammar with `law` its rows (`{rule: [Q(p|R)…]}`, `{(rule, i): Q}` or an array over
    productions: a proper law, zeros allowed — a mask's output, an external law, a critical or supercritical law),
    or a priced grammar (its pricing output; `law` None). Computed from the finishing probabilities `q` (I.31)
    and the law conditioned on finishing `Q̂` (I.31(a)): `v^Q_s = q_s v^{Q̂}_s`, `t^Q_s(p) = q_s v^{Q̂}_s(R) Q̂(p|R)`
    (module doc). II.42(b): when `q_s = 1`, `t = v × row` in `[0, ∞]`; (c): at a subcritical law `v` is finite and
    is II.2's visitation; (d)'s witnesses: `∞` at a critical law, `t ≠ v × row` at a supercritical one and at a
    critical law with a zero row. Reads a law and installs nothing; hands back nothing (a measurement).
    """
    if law is None:
        if isinstance(source, Grammar) or not hasattr(source, "grammar"):
            raise WrongType("law_visits: give a grammar with a law, law_visits(grammar, law), or a priced grammar, "
                            f"law_visits(priced); got a {type(source).__name__} alone")
        g = source.grammar
        s = common.start_index(g, start)
        given = common.output(source)
    else:
        if not isinstance(source, Grammar):
            raise WrongType(f"law_visits(grammar, law): grammar is a Grammar, got a {type(source).__name__}")
        g = source
        s = common.start_index(g, start)
        given = _law_rows(g, law, s)
    whole = _reads_whole_law(g, given)
    Q = np.nan_to_num(given)  # a row not given is not reached from the start
    r = g.prod_rule
    e = failure_probabilities(g, Q)
    Q_hat, q = conditioned_law(g, Q, e), finishing_from(g, Q, e)
    if q[s] <= 0:
        v = np.zeros(len(g.rules))
    else:
        B = mean_matrix(g, Q_hat, sparse=True)
        v = q[s] * _visits_with_infinities(B, s, mean_matrix(g, Q, sparse=True))
    with np.errstate(invalid="ignore"):
        t = np.where(Q_hat > 0, v[r] * Q_hat, 0.0)
    return LawVisits(g, g.rules[s], given, g.rule_map(v), g.production_map(t), g.rule_map(np.where(whole, q, np.nan)))


def pointed_label_law(priced: Any, start: str | None = None) -> NamedArray:
    """The label of the marked node under the pointed law: `v_s(R)/Σ_S v_s(S)` (II.41(b)).

    The pointed law draws `τ` with probability `P(τ)|τ|/𝔼|τ|` and a node uniformly among its nodes; its marked
    node is labelled `R` with the visitation normalised. A drawn derivation's uniform node is NOT this
    (`uniform_node_label_law`, II.41(c)). Hands back nothing (a measurement).
    """
    g = priced.grammar
    v = systems.visitation(g, common.output(priced), common.start_index(g, start))
    return g.rule_map(v / np.sum(v))


def uniform_node_label_law(priced: Any, start: str | None = None) -> NamedArray:
    """`𝔼[N_R(τ)/|τ|]`: the label of a node drawn uniformly from a derivation drawn from the law (II.41(c)).

    With `1/n = ∫_0^1 x^{n−1} dx`, `𝔼[N_R/|τ|] = ∫_0^1 F_R(x)/x dx`, `F_R(x) = Σ_τ P(τ) x^{|τ|} N_R(τ)
    = Y_x(R) [(I − J_xᵀ)^{-1} 𝟙_s](R)`, `Y_x` the tree total at the weights `x P` and `J_x` its Jacobian (at each
    node a few steps of Newton's method from the total at a smaller `x`, and one transposed solve). `Y_x` is
    finite at every `x ≤ 1`: the total is one at `x = 1`. The integral is taken in `u ∈ [0, 1]`, `x = 1 − u²`: the
    integrand is analytic past `x = 1`, out to `e^r`, and near the critical wall it bends at a `u` of the order of the
    gap `1 − ρ(M)`. Gauss–Legendre on panels that shrink geometrically towards `u = 0`, down to that gap,
    `QUADRATURE_NODES` nodes each; the nodes are then doubled and one more panel is taken towards `0`,
    until two rounds agree within `QUADRATURE_TOLERANCE`; `SolveFailed` past `QUADRATURE_LIMIT` nodes a panel. It
    equals the pointed law
    (`pointed_label_law`) when `|τ|` takes one value on `Der(s)`, and not in general (`PricedGrammars.Book.ChapterII.witness_pointedNodeGrammar_uniform_node_label_ne`).
    Hands back nothing (a measurement).
    """
    g = priced.grammar
    s = common.start_index(g, start)
    total = _SizeTotal(priced)
    unit = np.zeros(len(g.rules))
    unit[s] = 1.0

    def rule(nodes: int, nearest: float) -> np.ndarray:
        t, wts = np.polynomial.legendre.leggauss(nodes)
        count = math.ceil(math.log(1.0 / nearest, PANEL_RATIO))
        edges = np.concatenate([[0.0], np.geomspace(nearest, 1.0, count + 1)])
        centre, half = (edges[1:] + edges[:-1]) / 2, (edges[1:] - edges[:-1]) / 2
        us, ws = (centre[:, None] + half[:, None] * t).ravel(), (half[:, None] * wts).ravel()
        out = np.zeros(len(g.rules))
        total.restart()
        for u, w in zip(us[::-1], ws[::-1]):  # `x = 1 − u²` increasing
            log_Y, J = total.at(float(u))
            weight = 2 * u * w * math.exp(log_Y[s]) / ((1 - u) * (1 + u))
            out += weight * resolvent_solve(J, unit, transpose=True, parts=total.parts)
        return out

    nodes = QUADRATURE_NODES
    nearest = min(1.0, max(1.0 - systems.spectral_radius(mean_matrix(g, common.output(priced), sparse=True), total.parts), 1e-12))
    previous = rule(nodes, nearest)
    while nodes < QUADRATURE_LIMIT:
        nodes, nearest = 2 * nodes, nearest / PANEL_RATIO
        current = rule(nodes, nearest)
        if np.max(np.abs(current - previous)) <= QUADRATURE_TOLERANCE:
            return g.rule_map(current)
        previous = current
    raise SolveFailed(f"the uniform-node law did not settle within {QUADRATURE_LIMIT} quadrature nodes a panel "
                      "(a law close to critical: the integrand's singularity is near x = 1)")


class _SizeTotal:
    """The tree total `Y_x` of the weights `x P`, followed along increasing `x = 1 − u²` from one node of a quadrature
    to the next: Newton's method, which rises to the least solution from the total at a smaller `x`.

    It is read as `ln Y_x`, in range however small it is, until `u²` is below `NEAR_ONE` and every total above a
    quarter. From there the unknown is `w = 1 − Y_x`, the greatest solution of `w = u² + x Σ_p P (1 − Π_S (1 −
    w_S)^{c_p(S)})`: at `x = 1` it vanishes, and a law close to critical needs its digits, which `ln Y_x` has lost."""

    def __init__(self, priced: Any) -> None:
        g = priced.grammar
        self.grammar, self.log_P, self.P = g, common.log_output(priced), common.output(priced)
        self.C, self.parts = g.C_sparse.astype(float).tocsr(), blocks(g)
        shape = (len(g.rules), len(g.productions))
        self.rows = sp.csr_matrix((np.ones(shape[1]), (g.prod_rule, np.arange(shape[1]))), shape=shape)
        self.restart()

    def restart(self) -> None:
        """Forget the node reached: the next one starts a new pass."""
        self.log_x: float | None = None
        self.log_Y = np.zeros(0)
        self.w: np.ndarray | None = None

    def at(self, u: float) -> tuple[np.ndarray, sp.csr_matrix]:
        """`(ln Y_x, J)` at `x = 1 − u²`, `J` the Jacobian `∂F(T)/∂Y(S) · Y(S)/Y(T)`; `u` no larger than the last."""
        log_x = math.log1p(-u * u)
        if self.w is None and self.log_x is not None and u * u < NEAR_ONE and np.min(self.log_Y) > math.log(0.25):
            self.w = -np.expm1(self.log_Y)
        if self.w is None:
            self._rise(log_x)
        else:
            self._shrink(u * u, log_x)
        return self.log_Y, self._jacobian(log_x)[1]

    def _jacobian(self, log_x: float) -> tuple[np.ndarray, sp.csr_matrix]:
        """`F(Y)/Y` and `∂F(T)/∂Y(S) · Y(S)/Y(T)` at `F` the tree system of the weights `x P`: both of the size
        of one however small the totals are."""
        term = np.exp(self.log_P + log_x + self.C @ self.log_Y - self.log_Y[self.grammar.prod_rule])
        return common.row_sum(self.grammar, term), (self.rows @ sp.diags(term) @ self.C).tocsr()

    def _rise(self, log_x: float) -> None:
        """`ln Y_x` in strides of `TOTAL_STRIDE`, each from the tangent of the convex `ln x ↦ ln Y_x` (its slope the
        mean size) or, for a short way, from the total before."""
        if self.log_x is None:
            self.log_x, self.log_Y = log_x, certified_least_solution(self.grammar, self.log_P + log_x).log
            return
        for step_x in np.linspace(self.log_x, log_x, 1 + math.ceil((log_x - self.log_x) / TOTAL_STRIDE))[1:]:
            if step_x - self.log_x > TOTAL_STRIDE / 10:
                slope = resolvent_solve(self._jacobian(self.log_x)[1], np.ones(len(self.log_Y)), parts=self.parts)
                self.log_Y = self.log_Y + (step_x - self.log_x) * slope
            self.log_x = float(step_x)
            for _ in range(TOTAL_STEPS):
                image, J = self._jacobian(self.log_x)
                step = resolvent_solve(J, image - 1.0, parts=self.parts)
                self.log_Y = self.log_Y + np.log1p(np.maximum(step, 0.0))
                if np.max(np.abs(step)) <= SETTLED_STEP:  # the convergence is quadratic: what is left is the rounding
                    break
            else:
                raise SolveFailed(f"the tree total at x = {math.exp(log_x)!r} did not settle", float(np.max(np.abs(step))))

    def _shrink(self, square: float, log_x: float) -> None:
        """`w = 1 − Y_x` at `u² = square`, from the larger `w` of the node before: the steps go down to the solution."""
        last = math.inf
        for _ in range(TOTAL_STEPS):
            self.log_Y = np.log1p(-self.w)
            _, J = self._jacobian(log_x)
            missing = common.row_sum(self.grammar, self.P * -np.expm1(self.C @ self.log_Y))
            Y = 1.0 - self.w
            step = Y * resolvent_solve(J, (self.w - square - (1.0 - square) * missing) / Y, parts=self.parts)
            self.w = np.maximum(self.w - step, square)
            size = float(np.max(np.abs(step) / self.w))
            if size <= SETTLED_STEP or (size <= 1e-3 and size >= last / 2):  # settled, or down to the rounding
                self.log_Y = np.log1p(-self.w)
                return
            last = size
        raise SolveFailed(f"the tree total at x = {math.exp(log_x)!r} did not settle", size)


def generation_counts(priced: Any, k: int) -> np.ndarray:
    """`M^k`: entry `[i, j]` is the expected number of nodes labelled `rules[j]` at depth `k` below a node labelled
    `rules[i]` (I.40(b); I.40(a) at `k = 1`; G99).

    The derivation law is the multitype Galton–Watson process with one type per rule and one support point per
    production, whose offspring of `p` is its multiset of references; its offspring mean matrix is the mean
    matrix `M(R, S) = Σ_p P(p|R) c_p(S)` read off the pricing output, and depth `k` is its `k`-th power (`k = 0`
    the identity). Summed over `k` the entries are `(I − M)^{-1}`, the visitation from each rule (II.2), finite
    since `ρ(M) < 1`. Rows and columns in `priced.grammar.rules` order. Hands back nothing (a measurement).
    """
    k_int = common.whole(k, "the depth k")
    g = priced.grammar
    M = systems.mean_matrix(g, common.output(priced))
    return np.linalg.matrix_power(np.asarray(M, dtype=float), k_int)
