"""THE PHASES: a caller's proper law read in every phase — its phase and finishing, its generations, and the
limit laws of its critical, supercritical and subcritical readings (I.42, I.45, I.47, I.49–I.55; G105, G99).

A proper law `Q` (one probability per production, every row summing to one) is READ here, never installed.
Its *phase* is read on its preconditioned support (the rules the start reaches through productions of
positive probability, I.42(f)): subcritical (`ρ(M_Q) < 1`), critical (`ρ(M_Q) = 1`), supercritical
(`ρ(M_Q) > 1`), with `ρ(M_Q)` the largest radius over the cyclic components of the condensation
(`phase`). At every cyclic component the verdict is first a Collatz–Wielandt certificate
(`linear.below_one`, under outward rounding); where the floats cannot place the component's radius
against one, it is settled in exact arithmetic on the doubles given, each row over its own sum, on a component of at
most `EXACT_RULES` rules (`_exact_side`). Past that size the radius is not settled: the phase is read by linear
feasibility (I.45(a), `criticality`: `ρ(M_Q|_C) ≤ 1` iff `{y ≥ 𝟙, M_Q|_C y ≤ y}` is feasible, `ρ(M_Q|_C) < 1` iff
`{y ≥ 0, y − M_Q|_C y ≥ 𝟙}` is feasible) with `certified` False, and every yes or no that hangs on it is None. With
I.42(b) the phase decides whether a derivation finishes almost surely (`PhaseReport.finishes_with_probability_one`).

The tree iteration in complement form (`finishing.complement_iterate`, `H(e) = 𝟙 − T_Q(𝟙 − e)`) carries the
height and the generations: from `e = 𝟙`, `n` steps give the probability that a derivation from each rule
has a node at depth `n` (`depth_tail`, I.47(a), I.49, I.54); from `𝟙 − s ⊙ q` they give the complement of
the generating function of the `n`-th generation over the finite derivations (`generation_function`,
I.52(a)). What is read GIVEN a node at depth `n` over the finite derivations — the conditional Laplace transform
of the generation (`yaglom_transform`, I.53), the law of the root production given a node at depth `n + 1`
(`deep_root_law`, I.52(e)) and of a generation (`deep_generation_law`, I.52(b), (d); unconditioned,
`generation_law`) — goes through the law conditioned on finishing (I.31(a)), whose tail tends to zero, and in
logarithms (`_log_step`): nothing cancels at a supercritical law, and nothing underflows at a great depth.

At an irreducible critical law `critical_reading` gives the Perron vectors `u`, `v` (`u·v = 1`), the half-variance `B`, and the limits
those readings approach: `v_R/B` (I.49(b)), `d v_R √(Σ_T u_T/(4πB)) n^{−3/2}` along the sizes that carry mass,
`d` their span (I.51(b), (d)), the size-biased production law (I.52(e)); at an irreducible supercritical law
`supercritical_reading` gives the finishing probabilities, the conditioned law `Q_fin` as rows (I.50), and the mean and variance of the limit `W` of
`⟨Z_n, v⟩/ρ^n` (I.55(a)).

## Implements
I.42 (the phase, read; (b)'s criterion, (c)'s kinds, (f)'s support); I.45(a) (`criticality`), I.45(b)
(`generation_means`); I.47(a), I.49(b), I.54 (`depth_tail`); I.50 (`supercritical_reading`); the constant of
I.51(b), (d) and I.49's (`critical_reading`); I.52(a)–(e) (`generation_function`, `generation_law`,
`deep_generation_law`, `deep_root_law`); I.53 (`yaglom_transform`); I.55(a)'s mean and variance.

## Scope
Every function READS a caller's law and returns numbers, arrays or a report; nothing is installed, no
probability row is edited, and no law beyond the safe set is priced. A safe result (the conditioned law
`Q_fin` of an irreducible supercritical law, I.50) is installed only through the package's import
(`chart.import_law`, `priced.import_probabilities`). Floating point, but for the exact verdict above, which is about
the doubles given: a critical law whose probabilities are no doubles may lie on either side of one once stored. The
bounded linear programs (`scipy.optimize.linprog`, HiGHS) have their vectors checked afterwards:
`{y ≥ 0, y − M_C y ≥ 𝟙}` is solved with `y ≤ LP_BOUND`, so a component whose resolvent `(I − M_C)^{-1}𝟙` exceeds the
bound, and one whose radius is above one by less than the programs' feasibility tolerance, reads as critical there. The
limits of I.49–I.55 are limits; the functions return the finite-`n` quantities that approach them and the
constants they approach, never a limit asserted from a finite run. No charge is read (the phase is a
property of the law).
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

from . import finishing, graph, linear
from .certify import U
from .dial import component_radii, component_radius, perron
from .errors import InvalidArgument, Refused, Undecided
from .grammar import Grammar
from .systems import log_row_sum

LP_BOUND = 1e9  # the box of the bounded linear programs of `criticality`
LP_CHECK = 1e-9  # relative slack of the after-check of a program's vector
PROPER_TOLERANCE = finishing.PROPER_TOLERANCE  # a row of a proper law sums to one within this
EXACT_RULES = 64  # the largest component whose radius is placed against one in exact arithmetic
MAX_STATES = 200_000  # count vectors `generation_law` keeps before it refuses
LOG_LINEAR = -36.0  # below this logarithm `−ln(1 − e^x)` and `1 − exp(−e^x)` are `e^x` to double precision


@dataclass(frozen=True)
class ComponentPhase:
    """One cyclic component of the support's condensation, read (I.42(c), I.45(a)).

    `rules`: its rule names; `kind`: "linear" or "branching" (I.42(c)); `spectral_radius`:
    `ρ(M_Q|_C)` in floats; `subinvariant`: `{y ≥ 𝟙, M_Q|_C y ≤ y}` is feasible (`ρ ≤ 1`); `gap`:
    `{y ≥ 0, y − M_Q|_C y ≥ 𝟙}` is feasible (`ρ < 1`); `phase`: "subcritical", "critical" or "supercritical";
    `certified`: the verdict is proved, by a Collatz–Wielandt certificate under outward rounding or in exact arithmetic
    on the doubles given (False: read by the linear programs, whose tolerance may take a radius just off one for one)."""

    rules: tuple[str, ...]
    kind: str
    spectral_radius: float
    subinvariant: bool
    gap: bool
    phase: str
    certified: bool


@dataclass(frozen=True, eq=False)
class PhaseReport:
    """The phase of a proper law on its preconditioned support (I.42, I.45(a)); where `certified` is False the phase is
    a float reading, and `finishes_with_probability_one` and `expected_size_finite` are None unless something certified
    settles them.

    `phase`: "subcritical", "critical" or "supercritical" — the largest over `components` (an acyclic support is
    subcritical, `ρ = 0`); `spectral_radius`: `ρ(M_Q)` on the reached rules, in floats; `whole_radius`: `ρ(M_Q)`
    on every rule of the grammar (it differs where a rule the start does not reach carries the radius,
    I.42(d)); `components`: the cyclic components the start reaches; `finishing`, `failure`: `q` and
    `e = 1 − q` per rule (`finishing.failure_probabilities`, floats); `productive`: every reached rule is
    productive on the support (I.42(a) needs it); `finishes_with_probability_one`: a derivation from the start finishes with
    probability one — by I.42(b), exactly when the support is productive and the phase is not supercritical;
    `expected_size_finite`: productive and subcritical (I.42(b), I.20(a)); each of the two is None where it hangs on a
    component whose radius is not settled; `certified`: every component verdict is proved (`ComponentPhase`);
    `unreached`: the rules the start does not reach on the support."""

    phase: str
    spectral_radius: float
    whole_radius: float
    components: tuple[ComponentPhase, ...]
    finishing: np.ndarray
    failure: np.ndarray
    productive: bool
    finishes_with_probability_one: bool | None
    expected_size_finite: bool | None
    certified: bool
    unreached: tuple[str, ...]


@dataclass(frozen=True, eq=False)
class CriticalReading:
    """The constants of an irreducible critical law (I.49, I.51(b), I.52(e), I.53).

    `u`, `v`: the strictly positive left and right Perron vectors of `M_Q` at one, `u·v = 1`; `B`: the
    half-variance `½ Σ_T u_T Σ_p Q(p|T)[(Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²]`; `depth_tail_limit`: `v_R/B`, the
    limit of `n·Q_R(a node at depth n)` (I.49(b)); `size_span`: the span `d` of the sizes, the greatest common
    divisor of the differences of the sizes that carry mass from a rule, the same at every rule; `size_residue`:
    per rule, the residue `r_R` modulo `d` of every such size (I.51(d)); `size_law_constant`:
    `c_R = d v_R √(Σ_T u_T/(4πB))`, with `Q_R(|τ| = n) ~ c_R n^{−3/2}` along the sizes `n ≡ r_R (mod d)`, every other
    size of mass zero (I.51(d)) — so along all sizes exactly when `size_span` is one, the aperiodic case (I.51(b));
    `deep_root_limit`: per production, the size-biased production law `Q(p|R) Σ_S c_p(S) v_S / v_R` (I.52(e),
    I.D25); `primitive`: the matrix `M_Q` is primitive (I.53(b)); `period`: the period of the matrix `M_Q`, which
    is not the span of the sizes (`S → S S | a` has period one and span two)."""

    u: np.ndarray
    v: np.ndarray
    B: float
    depth_tail_limit: np.ndarray
    size_law_constant: np.ndarray
    size_span: int
    size_residue: np.ndarray
    deep_root_limit: np.ndarray
    primitive: bool
    period: int


@dataclass(frozen=True, eq=False)
class SupercriticalReading:
    """An irreducible supercritical law read (I.50, I.55).

    `spectral_radius`: `ρ > 1`; `u`, `v`: the Perron vectors at `ρ`, `u·v = 1`; `finishing`, `failure`: `q`,
    `1 − q` (`0 < q < 𝟙` where a derivation can finish, I.50(a); `q = 0` throughout otherwise); `conditioned_law`: the rows of `Q_fin(p|R) = Q(p|R) Π_S q_S^{c_p(S)}/q_R`
    (I.31(a)) — a reading, never installed: the caller imports it (`chart.import_law`), safe by I.50(b); NaN where `q = 0`;
    `conditioned_radius`: `ρ(M_{Q_fin})` in floats; `offspring_variance`: `σ_T²`, the variance of the Perron
    projection `⟨ξ_T, v⟩` of a `T`-individual's offspring; `limit_mean`: `E W = v_R`; `limit_variance`:
    `Var W = Σ_k ρ^{−2(k+1)} (M_Q^k σ²)_R = ((ρ² I − M_Q)^{-1} σ²)_R` (I.55(a)); `primitive`: `M_Q` is
    primitive (I.55(c))."""

    spectral_radius: float
    u: np.ndarray
    v: np.ndarray
    finishing: np.ndarray
    failure: np.ndarray
    conditioned_law: np.ndarray
    conditioned_radius: float
    offspring_variance: np.ndarray
    limit_mean: np.ndarray
    limit_variance: np.ndarray
    primitive: bool


# ---- reading a law -------------------------------------------------------------------------------------------


def _law(grammar: Grammar, Q) -> np.ndarray:
    """`Q` as a proper law's array: an array over productions, `{rule: [q…]}`, `{(rule, i): q}` or one of the
    package's maps (`p.probabilities`, RECAST's rows), non-negative, finite, every row summing to one. A rule the
    law never visits from the start may have no row (not named, or zero throughout)."""
    from .chart import per_production  # same rank as this module (ARCHITECTURE §3): imported here

    Q = per_production(grammar, Q, "law")
    Q = np.where(np.isnan(Q), 0.0, Q)  # a rule a mapping does not name
    if not np.all(np.isfinite(Q) & (Q >= 0)):
        raise InvalidArgument("a law is one non-negative finite value per production")
    sums = np.bincount(grammar.prod_rule, Q, minlength=len(grammar.rules))
    wrong = np.abs(sums - 1.0) > PROPER_TOLERANCE
    if wrong.any():
        wrong &= (sums > 0) | _reach(grammar, Q)
        if wrong.any():
            k = int(np.flatnonzero(wrong)[0])
            raise InvalidArgument(f"the phases read a PROPER law: every rule's row sums to one, and the row of "
                                  f"{grammar.rules[k]!r} sums to {sums[k]:.12g}")
    return Q


def _supported(grammar: Grammar, Q: np.ndarray) -> sp.csr_matrix:
    return sp.csr_matrix(sp.diags((Q > 0).astype(float)) @ grammar.C_sparse)


def _reach(grammar: Grammar, Q: np.ndarray) -> np.ndarray:
    keep = np.flatnonzero(Q > 0)
    return graph.reachable(grammar.C_sparse[keep], grammar.prod_rule[keep], len(grammar.rules), grammar.start_index)


def _components(grammar: Grammar, Q: np.ndarray) -> tuple[graph.Component, ...]:
    return graph.condensation(_supported(grammar, Q), grammar.prod_rule, len(grammar.rules))


def _feasible(B: sp.csr_matrix, gap: bool) -> bool:
    """Whether `{y ≥ 𝟙, B y ≤ y}` (`gap` False) or `{y ≥ 0, y − B y ≥ 𝟙}` (`gap` True) is feasible within the
    box `y ≤ LP_BOUND`; a vector the solver returns is checked afterwards (`Undecided` if it fails)."""
    k = B.shape[0]
    A = sp.csr_matrix(B - sp.identity(k, format="csr"))
    b = -np.ones(k) if gap else np.zeros(k)
    lower = 0.0 if gap else 1.0
    res = linprog(np.ones(k), A_ub=A, b_ub=b, bounds=[(lower, LP_BOUND)] * k, method="highs")
    if res.status == 2:
        return False
    if res.status != 0:
        raise Undecided(f"the linear program of I.45(a) did not settle (status {res.status}: {res.message})")
    y = res.x
    excess = A @ y - b  # ≤ 0 when y is feasible
    if np.max(excess, initial=-np.inf) > LP_CHECK * max(1.0, float(np.max(y))):
        raise Undecided("the linear program of I.45(a) returned a vector that does not check")
    return True


def criticality(grammar: Grammar, Q) -> tuple[ComponentPhase, ...]:
    """I.45(a): the pair of linear programs of every cyclic component the start reaches on the support of `Q`.

    `ρ(M_Q|_C) ≤ 1` iff `{y ≥ 𝟙, M_Q|_C y ≤ y}` is feasible, `ρ(M_Q|_C) < 1` iff `{y ≥ 0, y − M_Q|_C y ≥ 𝟙}` is
    feasible, so `C` is critical iff the first is feasible and the second is not. Each verdict here is the
    programs' alone (`certified` False); `phase` prefers a certificate where one checks."""
    Q = _law(grammar, Q)
    reach = _reach(grammar, Q)
    return tuple(_component_phase(grammar, c, B, component_radius(B), None)
                 for c, B in _cyclic_blocks(grammar, Q) if reach[c.rules[0]])


def _cyclic_blocks(grammar: Grammar, Q: np.ndarray) -> list[tuple[graph.Component, sp.csr_matrix]]:
    """The cyclic components of the support, each with its diagonal block of `M_Q` (sparse)."""
    comps = [c for c in _components(grammar, Q) if c.cyclic]
    blocks = linear.diagonal_blocks(linear.mean_matrix(grammar, Q, sparse=True),
                                    [np.array(c.rules, dtype=np.int64) for c in comps])
    return list(zip(comps, blocks))


def _side_by_floats(B: sp.csr_matrix, error: float) -> int | None:
    """−1 or 1 as `ρ` is certified below or above one for every matrix within the relative `error` of `B`, entry by entry
    (`linear.below_one`); None where the floats cannot tell."""
    try:
        if linear.below_one(B * (1 + error)):
            return -1
    except Undecided:
        pass
    try:
        return None if linear.below_one(B * (1 - error)) else 1
    except Undecided:
        return None


def _irreducible_side(rows: Sequence[Sequence[Fraction]]) -> int:
    """−1, 0 or 1 as `ρ(B)` is below, at or above one, for an irreducible nonnegative `B` whose `A = I − B` is given with
    each row times a positive number. By fraction-free elimination on `A`, whose pivots are its leading principal minors:
    all positive is `ρ(B) < 1`, the last one alone zero is `ρ(B) = 1`, anything else `ρ(B) > 1` (`A` is a Z-matrix, and
    each proper diagonal block of `B` has a smaller radius)."""
    A = []
    for row in rows:
        scale = math.lcm(*(x.denominator for x in row))
        A.append([int(x * scale) for x in row])
    n, last = len(A), 1
    for k in range(n):
        pivot = A[k][k]
        if pivot <= 0:
            return 0 if pivot == 0 and k == n - 1 else 1
        for i in range(k + 1, n):
            head = A[i][k]
            A[i] = [0] * (k + 1) + [(pivot * a - head * b) // last for a, b in zip(A[i][k + 1:], A[k][k + 1:])]
        last = pivot
    return -1


def _exact_side(grammar: Grammar, Q: Sequence, comp: graph.Component) -> int:
    """`_irreducible_side` of `M_Q|_C` at the values of `Q` as they are (doubles or fractions), each row over its own sum."""
    at = {R: i for i, R in enumerate(comp.rules)}
    A = [[Fraction(0)] * len(at) for _ in at]
    C = grammar.C_sparse
    for p in np.flatnonzero(np.isin(grammar.prod_rule, comp.rules)):
        q, row = Fraction(Q[p]), A[at[int(grammar.prod_rule[p])]]
        row[at[int(grammar.prod_rule[p])]] += q
        for S, c in zip(C.indices[C.indptr[p]:C.indptr[p + 1]], C.data[C.indptr[p]:C.indptr[p + 1]]):
            if int(S) in at:
                row[at[int(S)]] -= q * int(c)
    return _irreducible_side(A)


def _component_phase(grammar: Grammar, comp: graph.Component, B: sp.csr_matrix, radius: float,
                     rows: tuple[Sequence, float] | None) -> ComponentPhase:
    """The phase of one component; `rows` is the law with a bound on the relative error of its rows in `B` (None: the
    linear programs alone)."""
    names = tuple(grammar.rules[r] for r in comp.rules)
    if rows is not None:
        side = _side_by_floats(B, rows[1])
        if side is None and len(names) <= EXACT_RULES:
            side = _exact_side(grammar, rows[0], comp)
        if side is not None:
            return ComponentPhase(names, comp.kind, radius, side <= 0, side < 0,
                                  ("subcritical", "critical", "supercritical")[side + 1], True)
    sub, gap = _feasible(B, gap=False), _feasible(B, gap=True)
    if gap and not sub:
        raise Undecided("the two linear programs of I.45(a) disagree (the gap feasible, the subinvariant not)")
    verdict = "subcritical" if gap else ("critical" if sub else "supercritical")
    return ComponentPhase(names, comp.kind, radius, sub, gap, verdict, False)


def _measured_side(grammar: Grammar, Q: np.ndarray) -> int | None:
    """−1 or 1 as the floats certify the law subcritical or supercritical; None within rounding of critical, where a law
    meant as critical lies once its probabilities are stored, whichever side its doubles fall on."""
    reach = _reach(grammar, Q)
    sides = [_side_by_floats(B, 0.0) for c, B in _cyclic_blocks(grammar, Q) if reach[c.rules[0]]]
    return 1 if 1 in sides else None if None in sides else -1


_ORDER = {"subcritical": 0, "critical": 1, "supercritical": 2}


def phase(grammar: Grammar, Q) -> PhaseReport:
    """The phase of a proper law `Q` on its preconditioned support (I.42; I.45(a); see `PhaseReport`).

    `Q` is an array over productions, `{rule: [q…]}`, `{(rule, i): q}` or one of the package's maps. Nothing is
    installed: a supercritical or critical law is read, never priced. A law within rounding of critical is settled in
    exact arithmetic on its doubles, each row over its own sum; on a component of more than `EXACT_RULES` rules it is
    not, and `certified` is False."""
    return _phase(grammar, Q, None)


def _phase(grammar: Grammar, Q, exact: Sequence | None) -> PhaseReport:
    """`phase`, at the values `exact` (one per production) where the law is known better than its doubles `Q`."""
    Q = _law(grammar, Q)
    reach = _reach(grammar, Q)
    sums = np.bincount(grammar.prod_rule, Q, minlength=len(grammar.rules))[reach]
    # each row over its own sum: the error of that sum, of an entry of M and of a double for the value it stands for
    error = 2 * float(np.max(np.abs(sums - 1.0), initial=0.0)) + (2 * int(grammar.n.max()) + 8) * U
    rows = (Q if exact is None else exact, error)
    read = [(c, B, component_radius(B), reach[c.rules[0]]) for c, B in _cyclic_blocks(grammar, Q)]
    comps = tuple(_component_phase(grammar, c, B, rho, rows) for c, B, rho, reached in read if reached)
    verdict = max((c.phase for c in comps), key=_ORDER.__getitem__, default="subcritical")
    e = finishing.failure_probabilities(grammar, Q)
    keep = np.flatnonzero(Q > 0)
    stuck = graph.productivity(grammar.C_sparse[keep], grammar.prod_rule[keep], len(grammar.rules))[0] < 0
    productive = not bool(np.any(stuck & reach))
    proved = {c.phase for c in comps if c.certified}
    settled = all(c.certified for c in comps)
    return PhaseReport(
        phase=verdict, spectral_radius=max((c.spectral_radius for c in comps), default=0.0),
        whole_radius=max((rho for _, _, rho, _ in read), default=0.0),
        components=comps, finishing=finishing.finishing_from(grammar, Q, e), failure=e, productive=productive,
        finishes_with_probability_one=(False if not productive or "supercritical" in proved else
                                       True if settled else None),
        expected_size_finite=(False if not productive or proved - {"subcritical"} else True if settled else None),
        certified=settled,
        unreached=tuple(grammar.rules[r] for r in np.flatnonzero(~reach)))


def generation_means(grammar: Grammar, Q, k: int) -> np.ndarray:
    """I.45(b): `M_Q^k`, whose `(R, S)` entry is the expected number of nodes labelled `S` at depth `k` below a
    node labelled `R` under the law on finite derivations — read when `ρ(M_Q) ≤ 1`; at a supercritical law a
    derivation fails to finish with positive probability and the reading is refused (`Refused`: its generations
    are the branching process's, I.D27, I.55)."""
    Q = _law(grammar, Q)
    k = _steps(k)
    if _measured_side(grammar, Q) == 1:
        raise Refused("I.45(b) has no reading at a supercritical law: a derivation may never finish",
                      float(component_radii(grammar, Q).max(initial=0.0)))
    return np.linalg.matrix_power(linear.mean_matrix(grammar, Q), k)


# ---- the tree iteration in complement form -------------------------------------------------------------------


def _iterate(grammar: Grammar, Q: np.ndarray, e: np.ndarray, steps: int, keep: bool = False):
    return finishing.complement_iterate(grammar, Q, e, steps, history=keep)


def _steps(n) -> int:
    if isinstance(n, (bool, np.bool_)) or not (isinstance(n, (int, np.integer)) and n >= 0):
        raise InvalidArgument("a depth is a non-negative integer")
    return int(n)


def _log_conditioned(grammar: Grammar, Q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """`(ln Q̂, ln q)`: the law conditioned on finishing (I.31(a)) and the finishing probabilities, in logs. Given a
    node at depth `n`, the finite derivations have the law `Q̂` gives them (`Q(τ) = q_R Q̂(τ)`), and `Q̂` finishes
    with probability one: its depth tail falls to zero, where that of `Q` falls to `1 − q`."""
    f = finishing.failure_probabilities(grammar, Q)
    return finishing.log_conditioned_law(grammar, Q, f), finishing.log_finishing(grammar, Q, f)


def _log_hazard(x: np.ndarray) -> np.ndarray:
    """`ln(−ln(1 − e^x))` for `x ≤ 0`: additive over the children of a node."""
    with np.errstate(divide="ignore", under="ignore"):
        return np.where(x < LOG_LINEAR, x, np.log(-np.log1p(-np.exp(x))))


def _log_some(h: np.ndarray) -> np.ndarray:
    """`ln(1 − exp(−e^h))`, the inverse of `_log_hazard`."""
    with np.errstate(divide="ignore", under="ignore", over="ignore"):
        return np.where(h < LOG_LINEAR, h, np.log(-np.expm1(-np.exp(h))))


def _log_through(grammar: Grammar, x: np.ndarray) -> np.ndarray:
    """Per production, `ln(1 − Π_S (1 − e^{x_S})^{c_p(S)})`: the chance, in logs, that some child has the event
    whose chance from each rule is `e^x`."""
    C = grammar.C_sparse
    rows = np.repeat(np.arange(C.shape[0]), np.diff(C.indptr))
    return _log_some(log_row_sum(np.log(C.data) + _log_hazard(x)[C.indices], rows, C.shape[0]))


def _log_step(grammar: Grammar, log_Q: np.ndarray, x: np.ndarray, steps: int) -> np.ndarray:
    """The tree iteration in complement form (`finishing.complement_iterate`) in logarithms: `x ↦ ln H(e^x)`,
    `steps` times. A tail far below the smallest double keeps its digits."""
    for _ in range(steps):
        x = np.minimum(log_row_sum(log_Q + _log_through(grammar, x), grammar.prod_rule, len(grammar.rules)), 0.0)
    return x


def depth_tail(grammar: Grammar, Q, depth: int) -> np.ndarray:
    """`out[n, R]`, for `0 ≤ n ≤ depth`: the probability that a derivation from `R` has a node at depth `n`
    (the root at depth `0`; I.D27), `1 − T_Q^n(0)_R`, computed in complement form (`finishing.complement_iterate`
    from `e = 𝟙`), so the digits of a small tail are kept. At a supercritical law it is the mass of the
    derivations that have such a node or never finish (`Q_R(height > n)` of the branching process)."""
    Q = _law(grammar, Q)
    return _iterate(grammar, Q, np.ones(len(grammar.rules)), _steps(depth), keep=True)


def generation_function(grammar: Grammar, Q, n: int, s) -> tuple[np.ndarray, np.ndarray]:
    """I.52(a): `(F, 1 − F)` with `F_R = Σ_{τ from R} Q(τ) Π_S s_S^{gen_n(τ)(S)} = (T_Q^n(s ⊙ q))_R`, the sum over
    the FINITE derivations, for `s ∈ [0, 1]^V`; the complement is computed directly (from `e = 𝟙 − s ⊙ q`)."""
    Q = _law(grammar, Q)
    s = np.asarray(s, dtype=float)
    if s.shape != (len(grammar.rules),) or not np.all((s >= 0) & (s <= 1)):
        raise InvalidArgument("s is one value in [0, 1] per rule")
    f = finishing.failure_probabilities(grammar, Q)
    e0 = np.clip((1.0 - s) + f - (1.0 - s) * f, 0.0, 1.0)  # 1 − s ⊙ q
    e = _iterate(grammar, Q, e0, _steps(n))
    return 1.0 - e, e


def yaglom_transform(grammar: Grammar, Q, n: int, t: float, weights) -> np.ndarray:
    """I.53: per rule `R`, `E[exp(−t ⟨gen_n, w⟩ / n) | a node at depth n]` over the finite derivations from `R`,
    `w = weights` (one non-negative value per rule), as `1 − ê_n(s_n)/ê_n(0)`, `ê_n(x) = 𝟙 − T^n(x)` at the law
    conditioned on finishing, `s_n = exp(−t w / n)` (I.31(a), I.52(a): a finite derivation has a node at depth `n`
    exactly when `gen_n ≠ 0`); NaN at a rule from which no finite derivation has a node at depth `n`."""
    Q = _law(grammar, Q)
    n = _steps(n)
    if n < 1 or not (t >= 0 and math.isfinite(t)):
        raise InvalidArgument("the Yaglom transform reads a depth n ≥ 1 and a finite t ≥ 0")
    w = np.asarray(weights, dtype=float)
    if w.shape != (len(grammar.rules),) or not np.all(np.isfinite(w) & (w >= 0)):
        raise InvalidArgument("the weights are one non-negative finite value per rule")
    log_law, _ = _log_conditioned(grammar, Q)
    with np.errstate(divide="ignore"):
        log_a = np.log(-np.expm1(-t * w / n))  # ln(1 − s_n)
    x_s = _log_step(grammar, log_law, log_a, n)
    x_0 = _log_step(grammar, log_law, np.zeros(len(grammar.rules)), n)
    with np.errstate(invalid="ignore"):
        return np.where(np.isfinite(x_0), np.maximum(-np.expm1(x_s - x_0), 0.0), np.nan)


def deep_root_law(grammar: Grammar, Q, n: int) -> np.ndarray:
    """I.52(e): per production `p` of `R`, the probability that a finite derivation from `R` applies `p` at its
    root given that it has a node at depth `n + 1`: `Q̂(p|R)(1 − Π_S (1 − ê_n(S))^{c_p(S)}) / ê_{n+1}(R)`, `Q̂` the
    law conditioned on finishing (I.31(a)) and `ê_m = 𝟙 − T_{Q̂}^m(0)` its depth tail (the root split); NaN at a
    rule from which no finite derivation has a node at depth `n + 1`."""
    Q = _law(grammar, Q)
    n = _steps(n)
    log_law, _ = _log_conditioned(grammar, Q)
    mass = log_law + _log_through(grammar, _log_step(grammar, log_law, np.zeros(len(grammar.rules)), n))
    total = log_row_sum(mass, grammar.prod_rule, len(grammar.rules))[grammar.prod_rule]  # ln ê_{n+1}
    with np.errstate(invalid="ignore", under="ignore"):
        return np.where(np.isfinite(total), np.exp(mass - total), np.nan)


# ---- the law of a generation ---------------------------------------------------------------------------------


def _offspring(grammar: Grammar, Q: np.ndarray) -> list[dict[tuple[int, ...], float]]:
    """Per rule, the law of a node's reference multiset: count vector → probability."""
    Cd = grammar.C_sparse.toarray().astype(int)
    out: list[dict[tuple[int, ...], float]] = [{} for _ in grammar.rules]
    for p, R in enumerate(grammar.prod_rule):
        if Q[p] > 0:
            key = tuple(int(c) for c in Cd[p])
            out[R][key] = out[R].get(key, 0.0) + float(Q[p])
    return out


def _convolve(a: dict, b: dict) -> dict:
    out: dict[tuple[int, ...], float] = {}
    for ka, pa in a.items():
        for kb, pb in b.items():
            key = tuple(x + y for x, y in zip(ka, kb))
            out[key] = out.get(key, 0.0) + pa * pb
    if len(out) > MAX_STATES:
        raise Refused(f"the law of the generation has more than {MAX_STATES} count vectors")
    return out


def _branching_law(grammar: Grammar, Q: np.ndarray, rule: int, k: int) -> dict[tuple[int, ...], float]:
    """`P(Z_k = j)` of the branching process of `Q` from one `rule`-individual (I.D27), exactly."""
    n = len(grammar.rules)
    off = _offspring(grammar, Q)
    zero = (0,) * n
    law: dict[tuple[int, ...], float] = {tuple(int(i == rule) for i in range(n)): 1.0}
    for _ in range(k):
        new: dict[tuple[int, ...], float] = {}
        for j, pj in law.items():
            child = {zero: pj}
            for S, count in enumerate(j):
                for _ in range(count):
                    child = _convolve(child, off[S])
            for key, pk in child.items():
                new[key] = new.get(key, 0.0) + pk
        law = new
        if len(law) > MAX_STATES:
            raise Refused(f"the law of the generation has more than {MAX_STATES} count vectors")
    return law


def _rule(grammar: Grammar, rule) -> int:
    """A rule given by its index or its name."""
    if isinstance(rule, str):
        return grammar.rule_index(rule)
    if isinstance(rule, (bool, np.bool_)) or not isinstance(rule, (int, np.integer)):
        raise InvalidArgument(f"a rule is given by its name or its index, not {rule!r}")
    if not 0 <= rule < len(grammar.rules):
        raise InvalidArgument(f"rule index {rule}: the grammar has the rules 0 to {len(grammar.rules) - 1}")
    return int(rule)


def generation_law(grammar: Grammar, Q, rule, k: int) -> dict[tuple[int, ...], float]:
    """I.52(b)–(c): `j ↦ Q_R(gen_k = j)`, the mass of the FINITE derivations from `rule` whose `k`-th generation
    is the count vector `j` (one count per rule, in grammar order): `P(Z_k = j) Π_S q_S^{j_S}` — the branching
    process's law of `Z_k`, enumerated exactly, times the chance that the `j` subtrees finish (I.52(b) at `s = 𝟙`).
    Finitely many `j` (a production references boundedly many rules); refused past `MAX_STATES` of them."""
    Q = _law(grammar, Q)
    R = _rule(grammar, rule)
    log_q = finishing.log_finishing(grammar, Q, finishing.failure_probabilities(grammar, Q))
    out = {}
    for j, pj in _branching_law(grammar, Q, R, _steps(k)).items():
        lq = float(np.dot(j, np.where(np.asarray(j) > 0, log_q, 0.0)))
        out[j] = pj * math.exp(lq) if lq > -math.inf else 0.0
    return out


def deep_generation_law(grammar: Grammar, Q, rule, k: int, n: int) -> dict[tuple[int, ...], float]:
    """I.52(b), (d): `j ↦ Q_R(gen_k = j | a node at depth n)` over the finite derivations from `rule`, for
    `k ≤ n`: `P(Z_k = j) (Π_S q_S^{j_S}/q_R) (1 − Π_S (1 − ê_{n−k}(S))^{j_S}) / ê_n(R)`, `ê_m = 𝟙 − T_{Q̂}^m(0)` the depth
    tail of the law `Q̂` conditioned on finishing (I.31(a); the `j` subtrees at depth `k` are independent derivations
    of their rules); refused when no finite derivation from `rule` has a node at depth `n`."""
    Q = _law(grammar, Q)
    R, k, n = _rule(grammar, rule), _steps(k), _steps(n)
    if k > n:
        raise InvalidArgument("the generation k is at most the depth n")
    log_law, log_q = _log_conditioned(grammar, Q)
    below = _log_step(grammar, log_law, np.zeros(len(grammar.rules)), n - k)
    log_tail = _log_step(grammar, log_law, below, k)[R]  # ln ê_n(R)
    if np.isneginf(log_tail) or np.isneginf(log_q[R]):
        raise Refused(f"no finite derivation from {grammar.rules[R]!r} has a node at depth {n}: nothing to condition on")
    out = {}
    hazard = _log_hazard(below)
    for j, pj in _branching_law(grammar, Q, R, k).items():
        jj = np.asarray(j, dtype=float)
        on = jj > 0
        lq = float(np.dot(jj[on], log_q[on]))
        some = float(_log_some(np.logaddexp.reduce(np.log(jj[on]) + hazard[on], initial=-np.inf)))
        out[j] = pj * math.exp(lq - log_q[R] + some - log_tail) if min(lq, some) > -math.inf else 0.0
    return out


# ---- the Perron readings -------------------------------------------------------------------------------------


def _irreducible(grammar: Grammar, Q: np.ndarray) -> bool:
    comps = _components(grammar, Q)
    return len(comps) == 1 and comps[0].cyclic


def _period(grammar: Grammar, Q: np.ndarray) -> int:
    """The period of an irreducible `M_Q`: the gcd of `d(R) + 1 − d(S)` over its edges `R → S`, `d` the BFS depth."""
    succ = graph.successors(_supported(grammar, Q), grammar.prod_rule, len(grammar.rules))
    depth = np.full(len(grammar.rules), -1)
    depth[0], frontier = 0, [0]
    while frontier:
        nxt = []
        for r in frontier:
            for s in succ[r]:
                if depth[s] < 0:
                    depth[s] = depth[r] + 1
                    nxt.append(s)
        frontier = nxt
    g = 0
    for r, row in enumerate(succ):
        for s in row:
            g = math.gcd(g, int(abs(depth[r] + 1 - depth[s])))
    return g


def _size_span(grammar: Grammar, Q: np.ndarray) -> tuple[int, np.ndarray]:
    """`(d, r)` of I.51(d) at an irreducible law: the sizes that carry mass from `R` are all `≡ r_R (mod d)`, and
    `d` is the gcd of their differences. With one size `n_R` in hand per rule, `d` is the gcd over the supported
    productions of `1 + Σ_S c_p(S) n_S − n_R`: each is a difference of two sizes from `R`, and modulo their gcd
    every derivation has the size `n_R` by induction. `0` when every rule has one size."""
    keep = np.flatnonzero(Q > 0)
    C, rule_of = grammar.C_sparse[keep], grammar.prod_rule[keep]
    depth, witness = graph.productivity(C, rule_of, len(grammar.rules))

    def through(p: int, size: list[int]) -> int:
        row = slice(C.indptr[p], C.indptr[p + 1])
        return 1 + sum(int(c) * size[S] for c, S in zip(C.data[row], C.indices[row]))

    size = [0] * len(grammar.rules)  # exact integers: a least derivation may be exponentially large
    for R in np.argsort(depth):
        size[R] = through(witness[R], size)
    d = math.gcd(*(through(p, size) - size[R] for p, R in enumerate(rule_of)))
    return d, np.array([n % d if d else n for n in size])


def _perron(M: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
    """`(ρ, u, v)` of an irreducible non-negative `M`: the strictly positive left and right Perron vectors,
    `Σ u = 1`, `u·v = 1` (`dial.perron`)."""
    rho, v = perron(M)
    u = perron(M.T)[1]
    u = u / u.sum()
    return rho, u, v / float(u @ v)


def _not_irreducible(what: str) -> Refused:
    return Refused(f"{what} reads a law whose mean matrix is irreducible (every rule reaches every rule through "
                   "productions of positive probability); a reducible law is not read here")


def critical_reading(grammar: Grammar, Q) -> CriticalReading:
    """The constants of an irreducible critical law with a production of positive probability referencing at
    least two rules (I.49, I.51(b), I.52(e), I.53); refused otherwise (`Refused`). A law counts as critical where the
    floats cannot tell its radius from one: most critical laws are no longer exactly critical once stored as doubles."""
    Q = _law(grammar, Q)
    if not _irreducible(grammar, Q):
        raise _not_irreducible("the critical reading")
    side = _measured_side(grammar, Q)
    if side is not None:
        raise Refused("the critical reading reads a critical law; this one is "
                      f"{'subcritical' if side < 0 else 'supercritical'}",
                      float(component_radii(grammar, Q).max(initial=0.0)))
    Cd = grammar.C_sparse.toarray()
    if not np.any((Q > 0) & (Cd.sum(axis=1) >= 2)):
        raise Refused("the critical reading needs a production of positive probability referencing at least two "
                      "rules (else every derivation is a chain and the law is not critical, I.42(c))")
    M = linear.mean_matrix(grammar, Q)
    _, u, v = _perron(M)
    r = grammar.prod_rule
    cv, cv2 = Cd @ v, Cd @ v**2
    B = 0.5 * float(np.sum(u[r] * Q * (cv**2 - cv2)))
    period = _period(grammar, Q)
    span, residue = _size_span(grammar, Q)
    return CriticalReading(u=u, v=v, B=B, depth_tail_limit=v / B,
                           size_law_constant=span * v * math.sqrt(float(u.sum()) / (4 * math.pi * B)),
                           size_span=span, size_residue=residue,
                           deep_root_limit=Q * cv / v[r], primitive=period == 1, period=period)


def supercritical_reading(grammar: Grammar, Q) -> SupercriticalReading:
    """An irreducible supercritical law read: its finishing, its conditioned law (I.50) and the mean and the
    variance of its growth (I.55(a)); refused unless `M_Q` is irreducible and the law supercritical, beyond rounding
    (`Undecided` where the floats cannot tell its radius from one: the readings would have no digits). Where nothing
    finishes (`q = 0`) no law is conditioned on finishing, and `conditioned_law` and `conditioned_radius` are NaN."""
    Q = _law(grammar, Q)
    if not _irreducible(grammar, Q):
        raise _not_irreducible("the supercritical reading")
    report = phase(grammar, Q)
    if report.phase != "supercritical":
        raise Refused(f"the supercritical reading reads a supercritical law; this one is {report.phase}",
                      report.spectral_radius)
    if _measured_side(grammar, Q) is None:
        raise Undecided("the supercritical reading: the law is supercritical by no more than rounding, where its "
                        "finishing and its growth have no digits left in floats", None, report.spectral_radius)
    M = linear.mean_matrix(grammar, Q)
    rho, u, v = _perron(M)
    Cd = grammar.C_sparse.toarray()
    r = grammar.prod_rule
    n = len(grammar.rules)
    cv = Cd @ v
    sigma2 = np.bincount(r, Q * cv**2, minlength=n) - np.bincount(r, Q * cv, minlength=n) ** 2
    e = report.failure
    finishes = report.productive  # an irreducible law finishes from every rule or from none
    fin = finishing.conditioned_law(grammar, Q, e) if finishes else np.full(len(Q), np.nan)
    return SupercriticalReading(
        spectral_radius=rho, u=u, v=v, finishing=report.finishing, failure=e, conditioned_law=fin,
        conditioned_radius=float(component_radii(grammar, fin).max(initial=0.0)) if finishes else math.nan,
        offspring_variance=sigma2, limit_mean=v.copy(),
        limit_variance=np.linalg.solve(rho**2 * np.eye(n) - M, sigma2), primitive=_period(grammar, Q) == 1)
