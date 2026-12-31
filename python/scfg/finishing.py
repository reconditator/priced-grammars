"""Finishing probabilities of a proper law (I.31): the chance a derivation from each rule finishes,
the complement read directly, and the law conditioned on finishing.

`failure_probabilities` solves for `e = 1 − q` component by component, bottom-up through the
condensation of the law's support, by Newton's method on `e = H(e)` from `e = 1`; each component
reads only its own productions' references (sparse), and its derivative is assembled per entry
from a production's count of zero factors and the log of its nonzero ones. The complement form
keeps the digits of `e` near `q = 1` (`tests/test_systems.py`); the digits of a small `q` are lost in `1 − e`, so
where a derivation rarely finishes `ln q` is solved for itself (`log_finishing`). `chart` re-exports every name; RECAST's
reading at `x = 1` of a supercritical law (`size_tilted.recast`, I.38(d)) and the phases (`phases`) are the callers.

## Implements
I.31, I.31(a); I.33(b) in complement form (`complement_iterate`, read by `phases`); I.35 (the conditioned law as a named law: its rows through `named.log_named_rows`).

## Scope
Floating point; a failure probability below `TINY_FAILURE` is zero.
"""

from __future__ import annotations

import numpy as np
import scipy.sparse as sp

from . import graph
from .errors import InvalidArgument, Undecided
from .grammar import Grammar
from .systems import DENSE_BLOCK, log_row_sum, pieces, resolvent_solve, solve_component

TINY_FAILURE = 2.0**-54  # a failure probability below this is zero in double precision
MAX_FINISHING_STEPS = 2000
RARE = 0.5  # past this failure probability `1 − e` loses digits of `q`, and `q` is solved for itself
PROPER_TOLERANCE = 1e-9  # a row of a proper law sums to one within this


def finishing_probabilities(grammar: Grammar, Q: np.ndarray) -> np.ndarray:
    """`q`, the least solution in `[0, 1]` of `q_R = Σ_{p∈R} Q(p|R) Π_S q_S^{c_p(S)}` (I.31).

    `Q` is a proper law, one value per production (as `failure_probabilities` reads it: refused otherwise).
    """
    return finishing_from(grammar, Q, failure_probabilities(grammar, Q))


def finishing_from(grammar: Grammar, Q: np.ndarray, e: np.ndarray) -> np.ndarray:
    """`q` from the law's failure probabilities `e`: `1 − e`, and `exp` of `log_finishing` where that is small."""
    if not np.any(e > RARE):
        return 1.0 - e
    with np.errstate(under="ignore"):
        return np.where(e > RARE, np.exp(log_finishing(grammar, Q, e)), 1.0 - e)


def log_finishing(grammar: Grammar, Q: np.ndarray, e: np.ndarray) -> np.ndarray:
    """`ln q` per rule from a proper law `Q` and its failure probabilities `e = 1 − q`; `-inf` where the rule never
    finishes.

    `ln(1 − e)` where `e ≤ 1/2`. Where a derivation rarely finishes, `1 − e` keeps `q` only to an absolute `1e-16`
    (`e` itself may round to one): there `q = F(q)`, a sum of positive terms, is solved in logarithms on the rule's
    component, the rules below it held fixed, so a small `q` keeps its relative digits."""
    Q, e = np.asarray(Q, dtype=float), np.asarray(e, dtype=float)
    alive = _support_depth(grammar, Q > 0) >= 0
    with np.errstate(divide="ignore"):
        log_q = np.where(alive, np.log1p(-e), -np.inf)
        log_Q = np.log(Q)
    rare = alive & (e > RARE)
    if not rare.any():
        return log_q
    usable = (Q > 0) & (np.asarray(grammar.C_sparse @ (~alive).astype(float)).ravel() == 0)
    for piece in pieces(grammar):  # bottom-up: a rule reads the solved values below it
        here = alive[piece.rules]
        rules = piece.rules[here]
        if not rare[rules].any():
            continue
        keep = np.flatnonzero(usable[piece.prods])
        rule_of = (np.cumsum(here) - 1)[piece.rule_of[keep]]
        log_a = log_Q[piece.prods[keep]] + piece.outside[keep] @ np.where(alive, log_q, 0.0)
        inside = piece.inside[keep][:, np.flatnonzero(here)]
        if inside.nnz:
            solved = solve_component(log_a, inside, rule_of, len(rules), 0.0, certified=False)
        else:
            solved = log_row_sum(log_a, rule_of, len(rules))
        log_q[rules] = np.where(rare[rules] & np.isfinite(solved), solved, log_q[rules])
        lost = rules[np.isneginf(log_q[rules])]
        if lost.size:  # the floats settle on no solution, and `1 − e` rounds to zero
            raise Undecided(f"the finishing probability of rule {grammar.rules[lost[0]]!r} is positive and below 1e-16, "
                            "and the floats settle on no value for it: the law is within rounding of a boundary there")
    return log_q


def failure_probabilities(grammar: Grammar, Q: np.ndarray) -> np.ndarray:
    """`e = 1 − q`: the probability that a derivation from each rule never finishes under a PROPER law `Q`.

    Every row sums to one, or is zero throughout (a rule the law gives no row: nothing finishes from it).
    Any other row is refused (`InvalidArgument`): the form `H` below equals `1 − F(1 − e)` only at a proper row.

    `e_R = 1` where the rule is not productive on the support. The other rules are solved component by
    component, bottom-up through the condensation of the support, by Newton's method from `q = 0`
    (`e = 1`) on `e = H(e)`, `H(e)(R) = Σ_p Q(p|R) (1 − Π_S (1 − e_S)^{c_p(S)})`; on each component
    it rises monotonically in `q` to the least solution. Values below `TINY_FAILURE` are zero. Each
    component reads only its own productions' references (sparse).
    """
    Q = _proper_rows(grammar, Q)
    support = Q > 0
    C = _supported(grammar, Q)
    n_rules = len(grammar.rules)
    stuck = _support_depth(grammar, support) < 0
    e = np.ones(n_rules)
    components = graph.condensation(C, grammar.prod_rule, n_rules)
    comp_of = graph.component_of(components, n_rules)
    order = np.argsort(comp_of[grammar.prod_rule], kind="stable")
    bounds = np.searchsorted(comp_of[grammar.prod_rule][order], np.arange(len(components) + 1))
    for k, comp in enumerate(components):
        rules = np.array([r for r in comp.rules if not stuck[r]], dtype=int)
        if rules.size:
            prods = order[bounds[k]:bounds[k + 1]]
            prods = prods[~stuck[grammar.prod_rule[prods]]]  # a stuck rule on the cycle keeps e = 1: no equation
            e[rules] = _component_failure(grammar, Q[prods], C[prods], grammar.prod_rule[prods], e, rules)
    return e


def _component_failure(
    grammar: Grammar, Q: np.ndarray, C: sp.csr_matrix, rule_of: np.ndarray, e: np.ndarray, rules: np.ndarray
) -> np.ndarray:
    """Newton's method on one component's `e_K = H(e)_K`, the rules below held fixed.

    `Q`, `C` and `rule_of` are the component's own productions (their law, references, rules)."""
    e = e.copy()
    e[rules] = 1.0
    local = np.full(len(grammar.rules), -1)
    local[rules] = np.arange(len(rules))
    for _ in range(MAX_FINISHING_STEPS):
        gap = e[rules] - _H_rows(Q, C, rule_of, e, len(grammar.rules))[rules]
        try:
            delta = resolvent_solve(_H_derivative_block(Q, C, rule_of, e, local, len(rules)), gap)
        except np.linalg.LinAlgError:
            delta = gap  # one plain step q ← F(q), still rising from below
        new = np.clip(e[rules] - delta, 0.0, 1.0)
        settled = np.all(np.abs(new - e[rules]) <= 1e-14 * np.maximum(new, TINY_FAILURE))
        e[rules] = new
        if settled:
            break
    return np.where(e[rules] < TINY_FAILURE, 0.0, e[rules])


def _log_survival(C: sp.csr_matrix, e: np.ndarray) -> np.ndarray:
    """`Σ_S c_p(S) log(1 − e_S)` for every production (`-inf` when a child never finishes)."""
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.asarray(C @ np.log1p(-e)).ravel()


def _H_rows(Q: np.ndarray, C: sp.csr_matrix, rule_of: np.ndarray, e: np.ndarray, size: int) -> np.ndarray:
    """`H(e)(R) = Σ_p Q(p|R) (1 − Π_S (1 − e_S)^{c_p(S)})` over the productions given, by `expm1`."""
    return np.bincount(rule_of, Q * -np.expm1(_log_survival(C, e)), minlength=size)


def _H(grammar: Grammar, Q: np.ndarray, C: sp.csr_matrix, e: np.ndarray) -> np.ndarray:
    """`H(e)(R)` at every rule (`C`: the supported references)."""
    return _H_rows(Q, C, grammar.prod_rule, e, len(grammar.rules))


def complement_iterate(grammar: Grammar, Q: np.ndarray, e: np.ndarray, steps: int = 1,
                       history: bool = False) -> np.ndarray:
    """The tree iteration in complement form: `steps` applications of `H(e) = 𝟙 − T_Q(𝟙 − e)`, for a PROPER law
    `Q` (I.31, I.33(b)), `H(e)(R) = Σ_p Q(p|R) (1 − Π_S (1 − e_S)^{c_p(S)})` by `expm1`; with `history`, the
    array of every iterate (row `0` is `e`).

    The public name of the step `failure_probabilities` iterates (the private `_H` stays). From `e = 𝟙`,
    `n` steps give `𝟙 − T_Q^n(0)`: the probability that a derivation from each rule has a node at depth `n`
    (I.47(a), I.D27); from `e = 𝟙 − s ⊙ q` they give `𝟙 − T_Q^n(s ⊙ q)`, the complement of a generation's
    generating function (I.52(a)). The complement keeps the digits of `e` where `T_Q(·)` is near one.
    Each iterate is clipped to `[0, 1]` (rounding in a row's sum would carry it past one). For rows that are not proper
    `H(e)` is not `𝟙 − T_Q(𝟙 − e)` (the row sum enters); nothing is installed."""
    e, Q = np.array(e, dtype=float), np.asarray(Q, dtype=float)
    if Q.shape != (len(grammar.productions),) or not np.all(np.isfinite(Q) & (Q >= 0)):
        raise InvalidArgument("the complement iteration reads a law, one non-negative finite value per production")
    if e.shape != (len(grammar.rules),) or not np.all((e >= 0) & (e <= 1)) or not (isinstance(steps, (int, np.integer)) and steps >= 0):
        raise InvalidArgument("the complement iteration reads one value in [0, 1] per rule and a non-negative step count")
    C = _supported(grammar, Q)
    out = [e.copy()] if history else None
    for _ in range(int(steps)):
        e = np.clip(_H(grammar, Q, C, e), 0.0, 1.0)  # a row summing to one up to rounding must not push e past one
        if history:
            out.append(e.copy())
    return np.array(out) if history else e


def _H_derivative_block(Q: np.ndarray, C: sp.csr_matrix, rule_of: np.ndarray, e: np.ndarray,
                        local: np.ndarray, size: int):
    """`∂H(R)/∂e_S = Σ_p Q(p|R) c_p(S) (1 − e_S)^{c_p(S) − 1} Π_{T≠S} (1 − e_T)^{c_p(T)}` for `R, S` in
    one component (`local` numbers its rules, -1 elsewhere), from the productions given.

    The product leaving out one factor of `S` is read per entry from the production's count of zero
    factors and the log of its nonzero ones, so a child that never finishes (`1 − e = 0`) is exact.
    """
    q = 1.0 - e
    C = sp.csr_matrix(C)
    rows = np.repeat(np.arange(C.shape[0]), np.diff(C.indptr))
    cols, c = C.indices, C.data
    zero = q[cols] == 0
    with np.errstate(divide="ignore"):
        log_q = np.where(zero, 0.0, np.log(np.where(zero, 1.0, q[cols])))
    zeros = np.bincount(rows, np.where(zero, c, 0.0), minlength=C.shape[0])  # zero factors, with multiplicity
    log_nonzero = np.bincount(rows, np.where(zero, 0.0, c * log_q), minlength=C.shape[0])
    with np.errstate(over="ignore"):
        left = np.where(zero, np.where(zeros[rows] == 1, np.exp(log_nonzero[rows]), 0.0),
                        np.where(zeros[rows] == 0, np.exp(log_nonzero[rows] - log_q), 0.0))
    inside = local[cols] >= 0
    value = Q[rows] * c * left
    D = sp.csr_matrix((value[inside], (local[rule_of[rows[inside]]], local[cols[inside]])), shape=(size, size))
    return D.toarray() if size <= DENSE_BLOCK else D


def finishing_residual(grammar: Grammar, Q: np.ndarray, e: np.ndarray) -> float:
    """`max_R |e_R − H(e)_R|` over the rules that can finish: the residual of `q = F(q)`."""
    live = e < 1
    return float(np.max(np.abs(e - _H(grammar, Q, _supported(grammar, Q), e))[live], initial=0.0))


def log_conditioned_law(grammar: Grammar, Q: np.ndarray, e: np.ndarray) -> np.ndarray:
    """`ln Q̂(p|R) = ln Q(p|R) + Σ_S c_p(S) ln q_S − ln q_R` (I.31(a)); `-inf` where `q_R = 0`, `Q = 0` or a
    child has `q = 0`.

    `Q̂` is the named law (I.D21) of the weights `Q` — the law's own rows — whose normaliser is the
    finishing probability `q` (`PricedGrammars.NamedLaw.conditionedLaw_door`: on the
    preconditioned support of `Q̂` the tree total of `Q` is `q`, the named law's rows are `Q̂`, and a
    subcritical `Q̂` has finite size). The rows are the named-law step (`named.log_named_rows`); the
    normaliser is `ln q` as `log_finishing` reads it off the failure probabilities `e`, with its digits both near
    `q = 1` and where `q` is small. The size verdict, the subcriticality
    that lemma's last clause reads, is the caller's: RECAST's sign check of `Q̂` (`size_tilted.recast`)."""
    from . import named  # same rank as this module (ARCHITECTURE §3): imported here

    r = grammar.prod_rule
    log_q = log_finishing(grammar, Q, e)  # -inf where the rule never finishes
    alive = log_q > -np.inf
    with np.errstate(divide="ignore"):
        log_Q = np.log(np.asarray(Q, dtype=float))
    rows = named.log_named_rows(grammar, log_Q, log_q)
    return np.where(alive[r] & (np.asarray(Q) > 0) & ~np.isnan(rows), rows, -np.inf)


def conditioned_law(grammar: Grammar, Q: np.ndarray, e: np.ndarray) -> np.ndarray:
    """`Q̂(p|R) = Q(p|R) Π_S q_S^{c_p(S)} / q_R` (I.31(a)); zero where `q_R = 0` or a child has `q = 0`:
    `exp` of `log_conditioned_law`."""
    with np.errstate(under="ignore"):
        return np.exp(log_conditioned_law(grammar, Q, e))


def _proper_rows(grammar: Grammar, Q: np.ndarray) -> np.ndarray:
    """`Q` as an array of finite non-negative values, each rule's row summing to one or zero throughout."""
    Q = np.asarray(Q, dtype=float)
    if Q.shape != (len(grammar.productions),) or not np.all(np.isfinite(Q) & (Q >= 0)):
        raise InvalidArgument("a law is one non-negative finite value per production")
    sums = np.bincount(grammar.prod_rule, Q, minlength=len(grammar.rules))
    wrong = np.flatnonzero((sums > 0) & (np.abs(sums - 1.0) > PROPER_TOLERANCE))
    if wrong.size:
        raise InvalidArgument(f"the finishing probabilities are read at a proper law: the row of rule "
                              f"{grammar.rules[wrong[0]]!r} sums to {sums[wrong[0]]:.12g}, not one (a weight table is "
                              "read by scfg.recast)")
    return Q


def _support_depth(grammar: Grammar, support: np.ndarray) -> np.ndarray:
    """The gate (I.2) on the skeleton of the supported productions: productive depth per rule, -1 if stuck."""
    keep = np.flatnonzero(support)
    return graph.productivity(grammar.C_sparse[keep], grammar.prod_rule[keep], len(grammar.rules))[0]


def _supported(grammar: Grammar, Q: np.ndarray) -> sp.csr_matrix:
    """The references of the productions with `Q > 0` (the other rows empty), float CSR."""
    return sp.csr_matrix(sp.diags((np.asarray(Q) > 0).astype(float)) @ grammar.C_sparse)
