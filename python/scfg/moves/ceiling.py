"""The selection bound, the explicit ceiling and the ceiling constant `κ(G, m)` (I.D15, I.19, III.D11, III.15).

`witness_share` is the witness share `m^wit_m` of III.D11; `selection_bound` is `ρ_sel(G, m)` by policy iteration;
`ceiling_bound` the explicit ceiling of III.15; `charge_ceiling` brackets `κ(G, m)`. They are the margins the
share moves are measured against (G6); the moves and their margins are described in the docstring of
`moves.mixing`, which re-exports these names.

## Implements
I.D15, I.19, III.D11, III.15 (`selection_bound`, `ceiling_bound`); I.19(b), (d)'s `κ(G, m)` (`charge_ceiling`).

## Scope
As `moves.mixing`'s.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np
from scipy.linalg import eig
from scipy.optimize import minimize

from .. import graph, solve
from ..certify import gamma as rounding_gamma
from ..certify import up
from ..errors import InvalidArgument, ScfgError
from ..grammar import Grammar
from ..linear import diagonal_blocks, mean_matrix, resolvent_solve, spectral_radius
from ..measure.counting_sequence import component_radii
from ..priced import price
from ..sample import generator, whole_number
from ..systems import blocks
from .frame import _target_shares
from .inputs import read_grammar, real_number


def witness_share(grammar: Grammar, shares: Any) -> float:
    """`m^wit_m = max over depth-lowering choices of min_R m_{p^wit_R}/n_R` (III.D11).

    A depth-lowering (witness) production of a rule of productive depth `k` references only productive
    rules of depth below `k` (I.D1); a depth-lowering choice picks one at every rule, so the maximum is
    `min_R max_{p^wit_R} m_{p^wit_R}/n_R`. This is the Lean `Skeleton.witnessShare`
    (`PricedGrammars.Pricing.ChargeCeiling`), the share VI.26(b)'s margin `δ_ret(λ m^wit_{m⁰})` is proved
    for (`Skeleton.adaptMargin`, `PricedGrammars.Book.ChapterVI.shrinkToward_base_margins`) and III.15's ceiling reads
    (`ceiling_bound`). It is at most the best over every finishing selection of the same minimum, which
    is not the value VI.26(b) is proved for. `shares` is a share vector, a closed one, a pricing or an
    `Estimate` on `grammar`'s skeleton. A measurement.
    """
    grammar = read_grammar(grammar)
    m = _target_shares(grammar, shares)
    depth, _ = graph.productivity(grammar.C_sparse, grammar.prod_rule, len(grammar.rules))
    if np.any(depth < 1):
        raise InvalidArgument("the skeleton has a rule that is not productive: no depth-lowering choice")  # gate
    refs = graph.csr(grammar.C_sparse)
    best = np.full(len(grammar.rules), -np.inf)
    frac = m / grammar.n[grammar.prod_rule]
    for p in range(refs.shape[0]):
        r = grammar.prod_rule[p]
        dest = refs.indices[refs.indptr[p]:refs.indptr[p + 1]]
        if np.all(depth[dest] < depth[r]):  # a depth-lowering production of r (I.D1)
            best[r] = max(best[r], frac[p])
    return float(np.min(best))


def _shares_or_equal(grammar: Grammar, shares: Any) -> np.ndarray:
    """The share vector read from `shares` (any form `_target_shares` reads), equal shares when omitted."""
    return np.ones(len(grammar.productions)) if shares is None else _target_shares(grammar, shares)


# -- the selection bound and the explicit ceiling (I.D15, I.19, III.D11, III.15) -----------

SELECTION_PERTURBATION = 1e-12  # the uniform positive part that keeps policy iteration's Perron vectors positive
_MAX_POLICY_ROUNDS = 10_000


@dataclass(frozen=True)
class SelectionBound:
    """The selection bound `ρ_sel(G, m) = max_sel ρ(E_{sel,m})` (I.D15; I.19, III.15(a)).

    A selection chooses one referenced rule `S_p ∈ dest(p)` for each non-terminal production;
    `E_{sel,m}(R, S) = Σ_{p∈R: S_p = S} m_p/n_R`. `value` is `ρ(E_{sel,m})` at the selection found
    (`selection`: production key → the rule chosen), so a lower bound attained by a selection;
    `upper` is the Collatz–Wielandt bound `max_R T(v)(R)/v(R) ≥ ρ_sel` at the final Perron vector `v`
    of each component, `T(v)(R) = Σ_{p∈R} (m_p/n_R) max_{S∈dest(p)∩C} v(S)` (valid for every
    selection). Both are float readings; `upper − value` is the width of the bracket.
    """

    value: float
    upper: float
    selection: Mapping[tuple[str, int], str]


def selection_bound(grammar: Grammar, shares: Any = None) -> SelectionBound:
    """`ρ_sel(G, m)` by policy iteration, one cyclic component at a time (I.D15; I.19(a)–(d),
    III.15(a)).

    `E_{sel,m}` is block triangular in the condensation, so `ρ_sel` is the largest over the cyclic
    components of the best selection's diagonal block, where every production with a reference into
    the component selects one there. On a component: start from any selection, take the Perron vector
    `v` of its block (a uniform part `SELECTION_PERTURBATION` added so `v > 0`), let every production
    select a rule of largest `v(S)` (switching only on a strict gain), and repeat until no production
    switches (the spectral simplex step for a family with independent rows). `shares` is a share
    vector (an array, `{rule: [...]}`, a pricing or an `Estimate`; zeros allowed; omitted, equal
    shares). At every positive charge `ρ(M_{γ,m}) ≤ κ(G, m) ≤ ρ_sel(G, m) < 1` on a productive
    grammar (I.19(b)); `ceiling_bound` majorises it (III.15(a)). A measurement.
    """
    grammar = read_grammar(grammar)
    m = _shares_or_equal(grammar, shares)
    frac = m / grammar.n[grammar.prod_rule]
    refs = graph.csr(grammar.C_sparse)
    choice = np.array([refs.indices[refs.indptr[p]] if refs.indptr[p + 1] > refs.indptr[p] else -1
                       for p in range(refs.shape[0])], dtype=np.int64)
    value = upper = 0.0
    for comp in grammar.condensation:
        if not comp.cyclic:
            continue
        lo, hi = _component_selection(grammar, refs, frac, np.array(comp.rules, dtype=np.int64), choice)
        value, upper = max(value, lo), max(upper, hi)
    selection = {grammar.productions[p].key: grammar.rules[int(s)] for p, s in enumerate(choice) if s >= 0}
    return SelectionBound(value, max(upper, value), selection)


def _component_selection(grammar: Grammar, refs, frac: np.ndarray, rules: np.ndarray,
                         choice: np.ndarray) -> tuple[float, float]:
    """Policy iteration on one cyclic component; updates `choice` in place for its productions and
    returns `(ρ(E_sel|_C), the Collatz–Wielandt upper bound)`."""
    k = len(rules)
    local = np.full(len(grammar.rules), -1, dtype=np.int64)
    local[rules] = np.arange(k)
    prods = np.flatnonzero(np.isin(grammar.prod_rule, rules))
    options = []  # per production of C with a reference into C: its rules in C (local indices)
    for p in prods:
        dest = local[refs.indices[refs.indptr[p]:refs.indptr[p + 1]]]
        dest = dest[dest >= 0]
        if len(dest):
            options.append((p, dest))
            if local[choice[p]] < 0:
                choice[p] = rules[dest[0]]

    def block() -> np.ndarray:
        A = np.zeros((k, k))
        for p, _ in options:
            A[local[grammar.prod_rule[p]], local[choice[p]]] += frac[p]
        return A

    for _ in range(_MAX_POLICY_ROUNDS):
        v = _perron(block() + SELECTION_PERTURBATION)
        switched = False
        for p, dest in options:
            best = dest[np.argmax(v[dest])]
            if v[best] > v[local[choice[p]]] * (1.0 + 1e-12):
                choice[p] = rules[best]
                switched = True
        if not switched:
            break
    A = block()
    T = np.zeros(k)
    for p, dest in options:
        T[local[grammar.prod_rule[p]]] += frac[p] * float(np.max(v[dest]))
    return float(np.max(np.abs(np.linalg.eigvals(A)))), float(np.max(T / v))


def _perron(A: np.ndarray) -> np.ndarray:
    """The Perron vector of a positive matrix, normalised to maximum one."""
    w, V = np.linalg.eig(A)
    v = np.abs(np.real(V[:, int(np.argmax(np.real(w)))]))
    return v / np.max(v)


@dataclass(frozen=True)
class CeilingBound:
    """The explicit ceiling of III.15: `bound = (1 − (m^wit_m)^{|V|})^{1/|V|}` (III.15(a), (b)).

    `witness_share` is `m^wit_m = max over witness choices of min_R m_{p^wit_R}/n_R` (III.D11), a
    witness production of a rule of productive depth `k` referencing only rules of depth below `k`
    (I.D1); at equal shares it is at least `1/n_max` (III.15(b)). `rules` is `|V|`.
    """

    witness_share: float
    rules: int
    bound: float


def ceiling_bound(grammar: Grammar, shares: Any = None) -> CeilingBound:
    """`(1 − (m^wit_m)^{|V|})^{1/|V|}`, which bounds `ρ(M_{γ,m})` at every positive charge and
    `ρ_sel(G, m)` (III.15(a)); at equal shares (`shares` omitted) a constant of the skeleton alone,
    at most `(1 − n_max^{−|V|})^{1/|V|}` (III.15(b)). Computed before any solve, in `log1p`/`expm1`
    so a bound near one keeps its digits. A measurement."""
    grammar = read_grammar(grammar)
    m = _shares_or_equal(grammar, shares)
    t = witness_share(grammar, m)
    size = len(grammar.rules)
    x = t**size
    bound = float(np.exp(np.log1p(-x) / size)) if x < 1 else 0.0
    return CeilingBound(t, size, bound)


# -- the ceiling constant κ(G, m) as a certified bracket (I.D15, I.19(b), (d)) -------------------------

CEILING_LOG_SPAN = 30.0  # the search reads charges with |ln γ(p)| ≤ this (an implementation choice)
CEILING_ITERATIONS = 200  # the steps of one ascent, at most (an implementation choice)
CEILING_SOLVES = 1000  # the most solves one search makes, over its ascents
CEILING_STARTS = 4  # the random starting charges of the search, beyond the structured ones


@dataclass(frozen=True, eq=False)
class ChargeCeiling:
    """The ceiling constant `κ(G, m) = sup_{γ>0} ρ(M_{γ,m})` (I.D15) bracketed: `lower ≤ κ ≤ upper` (I.19(b)).

    - `lower`: a certified lower end of `ρ(M_{γ*,m})` at the charge `charge` the search found (the
      Collatz–Wielandt lower ratio of the mean matrix of the solve's row bounds, outward rounded; every charge's
      radius is at most `κ`, so `lower ≤ κ`); `value` the float `ρ(M_{γ*,m})` itself;
    - `upper`: the selection bound's Collatz–Wielandt upper end (`selection_bound(...).upper`) moved up by an
      a-priori rounding margin, which counts the productions of a rule: `κ ≤ ρ_sel ≤ upper` (I.19(b));
    - `selection`: `ρ_sel(G, m)` at the selection policy iteration found (attained);
    - `charge`: `γ*`, a fixed positive charge (a `ProductionMap`; `price(charge=...)` reads it), `starts` the
      number of starting charges searched. `upper − lower` is the bracket's width; the supremum need not be
      attained (on `S → ⟨S⟩ | a` it is approached as the stay's charge tends to zero).
    """

    lower: float
    upper: float
    value: float
    selection: float
    charge: Any
    starts: int

    @property
    def width(self) -> float:
        """The width of the bracket, `upper − lower`."""
        return self.upper - self.lower


def charge_ceiling(grammar: Grammar, shares: Any = None, *, seed: int = 0, starts: int = CEILING_STARTS,
                   span: float = CEILING_LOG_SPAN, max_solves: int = CEILING_SOLVES) -> ChargeCeiling:
    """`κ(G, m) = sup_{γ>0} ρ(M_{γ,m})` over every positive charge at the fixed share vector `m` (I.D15; I.19(a),
    (b), (d)), as a bracket `lower ≤ κ ≤ upper`.

    The lower end is a search over charges: `ρ(M_{γ,m})` is maximised over `ln γ ∈ [−span, span]^P` (L-BFGS-B on
    its exact derivative, `_radius_and_slope`; `ρ` is invariant under a common scale of `γ`) from the unit charge, the charge that makes every production with a
    reference into its own component nearly free (`ln γ = −span` there), the one that makes every production with
    a reference nearly free, and `starts` charges drawn with `seed`; at the best charge `γ*` the radius is read as
    a certified Collatz–Wielandt lower ratio of the mean matrix of the solve's row bounds (`measure.counting_sequence.
    component_radii`). The upper end is `ρ_sel(G, m)`'s Collatz–Wielandt upper bound (`selection_bound`; I.19(b):
    `κ ≤ ρ_sel < 1` on a productive grammar). `shares`: a share vector (default equal shares, `κ(G)`). I.19(d):
    `κ` reads the production counts, the shares and the multiplicities of the references (a bijection of the
    productions keeping them carries `γ*` to a charge of the same radius), `ρ_sel` only the sets of referenced
    rules. Nothing is installed.

    Cost: `3 + starts` ascents of at most `CEILING_ITERATIONS` steps, a step being one or two solves of the pricing, each
    with a transposed solve and the eigenvectors of every component (dense: the cube of its number of rules): 0.05 s a
    solve on a grammar of 276 rules, 3 s on one of 5,200. The search stops after `max_solves` of them, the structured
    ascents coming first; however short, it gives a valid bracket. `ChargeCeiling.starts` counts the ascents begun.
    """
    grammar = read_grammar(grammar)
    starts, left = whole_number(starts, "starts"), whole_number(max_solves, "max_solves", least=1)
    m = _shares_or_equal(grammar, shares)
    zero = np.flatnonzero(m == 0)
    if zero.size:
        raise InvalidArgument(f"the ceiling constant is read at a strictly positive share vector, and the share of "
                              f"production {grammar.productions[int(zero[0])].key} is 0: leave that production out "
                              "(mask it), or read selection_bound, which takes zeros")
    sel = selection_bound(grammar, m)
    n_p = len(grammar.productions)
    span = real_number(span, "span")
    if not span > 0:
        raise InvalidArgument(f"span bounds |ln γ(p)| over the charges searched and is positive, got {span}")
    parts = blocks(grammar)

    def charge_at(log_gamma: np.ndarray) -> np.ndarray:
        return np.exp(np.clip(log_gamma - np.max(log_gamma), -2 * span, 0.0))

    def descent(log_gamma: np.ndarray) -> tuple[float, np.ndarray]:
        try:
            radius, slope = _radius_and_slope(grammar, charge_at(log_gamma), m, parts)
        except (ScfgError, np.linalg.LinAlgError):  # a charge the floats cannot solve at is not a candidate
            return 0.0, np.zeros(n_p)
        return -radius, -slope

    refs = graph.csr(grammar.C_sparse)
    comp = np.asarray(grammar.component_of)
    inside = np.array([bool(np.any(comp[refs.indices[refs.indptr[p]:refs.indptr[p + 1]]] == comp[grammar.prod_rule[p]]))
                       for p in range(n_p)])
    referencing = np.diff(refs.indptr) > 0
    rng = _ceiling_rng(seed)
    initial = [np.zeros(n_p), np.where(inside, -span, 0.0), np.where(referencing, -span, 0.0)]
    initial += [rng.uniform(-span / 3, span / 3, n_p) for _ in range(starts)]
    best_x, best, begun = initial[0], 0.0, 0

    def search(log_gamma: np.ndarray) -> tuple[float, np.ndarray]:  # keeps the best charge read
        nonlocal best_x, best
        value, slope = descent(log_gamma)
        if -value > best:
            best_x, best = log_gamma.copy(), -value
        return value, slope

    for x0 in initial:
        if left <= 0:
            break
        begun += 1
        res = minimize(search, x0, jac=True, method="L-BFGS-B", bounds=[(-span, span)] * n_p,
                       options={"maxiter": CEILING_ITERATIONS, "maxfun": left, "ftol": 1e-13, "gtol": 1e-10})
        left -= res.nfev
    gamma = charge_at(best_x)
    priced = price(grammar, gamma, m)
    radii = component_radii(priced)
    lower = max((lo for lo, _ in radii.values()), default=0.0)
    # `max_R T(v)(R)/v(R)` read in floats: a quotient per share, a product and a sum over the productions of `R`, a quotient
    upper = float(up(sel.upper * up(1 + rounding_gamma(float(grammar.n.max()) + 4))))
    return ChargeCeiling(float(lower), max(upper, float(lower)), best, sel.value, priced.charge,
                         begun)


def _ceiling_rng(seed: Any) -> np.random.Generator:
    """The generator of the search's random starts: a function of an int seed, or the caller's generator."""
    if isinstance(seed, np.random.Generator):
        return seed
    return generator(None) if seed is None else np.random.default_rng([whole_number(seed, "seed"), 1901])


def _radius_and_slope(grammar: Grammar, gamma: np.ndarray, m: np.ndarray, parts: list) -> tuple[float, np.ndarray]:
    """`ρ(M_{γ,m})` and its derivative in `ln γ` (one of its one-sided derivatives where two components tie).

    With `u`, `v` the left and right Perron vectors of the component `C` of largest radius,
    `∂ρ = Σ_{p∈C} w_p ∂ ln P(p|R)`, `w_p = u(R) P(p|R) (C_C v)(p) / (u·v)` (`C_C` the references inside `C`), and
    `ln P(p|R) = ln Γ̄(R) − ln Γ̄(p) + const`, so the solved charges enter through ONE transposed solve in `I − J`
    (`∂Γ̄(R)/∂ ln γ_q = ((I − J)⁻¹)(R, R_q) Γ̄(R_q) P(q|R_q) γ_q/Γ̄(q)`, III.23)."""
    x = solve.solve(grammar, gamma, m).solved_charge
    r = grammar.prod_rule
    C = grammar.C_sparse
    through = gamma + C @ x
    P = m * x[r] / (grammar.n[r] * through)
    M = mean_matrix(grammar, P, sparse=True)
    value = float(spectral_radius(M, parts))
    slope = np.zeros(len(gamma))
    if not value > 0:
        return value, slope
    rho, u, v, rules = 0.0, None, None, None
    for block, B in zip(parts, diagonal_blocks(M, parts)):
        if B.nnz == 0:
            continue
        lam, left, right = eig(B.toarray(), left=True, right=True)
        k = int(np.argmax(lam.real))
        if lam[k].real > rho:
            rho, u, v, rules = float(lam[k].real), np.abs(left[:, k]), np.abs(right[:, k]), block
    if rules is None:
        return value, slope
    left, right = np.zeros(len(x)), np.zeros(len(x))
    left[rules], right[rules] = u, v
    w = left[r] * P * (C @ right) / float(u @ v)
    a = np.bincount(r, w, minlength=len(x)) / x - C.T @ (w / through)
    J = solve.tangent(solve.global_system(grammar, gamma, m), x)[0]
    adjoint = resolvent_solve(J, a, transpose=True, parts=parts)
    return value, adjoint[r] * x[r] * P * gamma / through - w * gamma / through
