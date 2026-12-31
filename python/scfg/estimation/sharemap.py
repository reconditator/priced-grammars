"""The flow check, the count system and the share map at counts (VI.D3, VI.D4, VI.1).

Counts `N ≥ 0` on productions are *flow-conserving with root mass `a > 0`* when every visit to a rule
is the root or a reference from an applied production (VI.D3):

    N(R) = a·[R = s] + Σ_q N(q)·c_q(R)        at every rule,  N(R) := Σ_{p∈R} N(p),

and *anchored* when every rule with `N(R) > 0` is reached from the start through productions with a
positive count. A corpus's counts (root mass `Σ ω_i`), the expected counts of a law on complete
derivations (root mass its total), their sums, and a target's counts (root mass one) all are. The ONE
checker `flow_checked` refuses everything else with a reason: `InvalidArgument` for counts that are not
a count vector (negative, not finite, all zero), `Refused` for counts that do not conserve flow, have no
root mass, or circulate on a cyclic component no derivation enters.

For such counts the *count system* at a charge `γ` is

    N(R) x(R) = Σ_{p∈R} N(p) γ_x(p),        γ_x(p) = γ(p) + Σ_S c_p(S) x(S),

on the rules with `N(R) > 0`: `x = Γ̄_N` is the expected charge of the law whose rows are the count
ratios `N(p)/N(R)`, found by ONE linear solve (VI.1). `count_system` is that solve, used by the
estimators, EM and the targets alike. The *share map* at `x` is

    𝔪_x[N]_p = n_R N(p) γ_x(p) / Σ_{q∈R} N(q) γ_x(q)        (rules with N(R) > 0),
    𝔪_x[N]|_R = fallback|_R                                   (rules with N(R) = 0).

At `x = Γ̄_N` this is the chart's read-off of the count ratios (the plug-in estimate, the target's closed
form); at the pooled subtree charge it is the linear-algebra-free estimate. It is a closed share
vector: zero exactly on the productions with `N(p) = 0` at counted rules (those are masks).

`share_map(…, count_system(N), …)`, the count-system shares `𝔪_{Γ̄_N}[N]`, is unchanged when `N` is
scaled by a positive number (`PricedGrammars.Skeleton.countSystemShares_const_mul`),
and it is continuous at the expected uses `U_{m_true}` of every share vector `m_true`, where it takes the
value `m_true` (`PricedGrammars.Skeleton.countShareMap_uses`): together, the one
consistency statement at counts (VI.4′(e),
`PricedGrammars.Skeleton.tendsto_countSystemShares_of_tendsto_uses`), of which the
plug-in (unweighted and weighted), the prior read as counts and one EM round on complete counts are
instances. Continuity is claimed only at those points: at counts where a rule has no mass the map
switches to the fallback shares.

At a cut pricing (a component-supplied charge, the cut arm, IV.20(d)) the flow is checked on `G`
and the count system and the share map are read on `G_cut` (`cut=True`): `γ_x(p) = γ(p) +
Σ_{S∈C(R)} c_p(S) x(S)`, the references crossing a component boundary deleted.

## Implements
VI.D3, VI.D4, VI.1, VI.4′(e) (the map whose continuity at the expected uses is consistency), VI.24(a) (the flow
check of a target's counts); the cut arm, IV.20(d) (the cut readings).

## Scope
Floating point: flow is checked to a relative `FLOW_TOLERANCE`. A count vector that passes the check
has a unique positive solution of the count system when anchored (VI.1); a solve that still fails in
floats raises `SolveFailed`. The share map itself checks nothing: it is applied to counts that
`count_system` (or the pooled estimator's corpus) has already read.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

import numpy as np

from .. import chart, graph, systems
from ..errors import InvalidArgument, Refused, SolveFailed
from ..grammar import Grammar
from ..moves.inputs import number_array, read_grammar, real_number, require_skeleton

FLOW_TOLERANCE = 1e-9


def rule_totals(grammar: Grammar, N: np.ndarray) -> np.ndarray:
    """`N(R) = Σ_{p∈R} N(p)`."""
    return np.bincount(grammar.prod_rule, N, minlength=len(grammar.rules))


def given_counts(grammar: Grammar, counts: Any, what: str = "counts") -> np.ndarray:
    """The counts one per production: a `Counts`, `{(rule, i): N}`, `{rule: [N…]}` or an array. A production a
    mapping does not name counts 0; a count that is given is a finite number `≥ 0`, else it is refused by name (a
    NaN is never read as "not given"). A `Counts` taken on a grammar of another skeleton is refused. The one reader
    of counts: the share map, EM and the decisions use it."""
    grammar = read_grammar(grammar)
    if isinstance(getattr(counts, "grammar", None), Grammar):
        require_skeleton(grammar, counts.grammar, f"the count vector given as {what}")
    values = counts if isinstance(counts, Mapping) else getattr(counts, "array", counts)
    N = chart.per_production(grammar, values, what, whole_rows=False)
    if isinstance(values, Mapping):
        named = chart.per_production(grammar, {key: np.zeros(np.shape(v)) for key, v in values.items()}, what,
                                     whole_rows=False)
        N[np.isnan(named)] = 0.0
    bad = np.flatnonzero(~(np.isfinite(N) & (N >= 0)))
    if bad.size:
        k = int(bad[0])
        raise InvalidArgument(f"{what}: the count of production {grammar.productions[k].key} must be a finite number "
                              f">= 0, got {N[k]}")
    return N


def flow_checked(grammar: Grammar, counts: Any, root_mass: float | None = None) -> np.ndarray:
    """The counts as an array over productions, refused unless a flow-conserving, anchored count vector.

    `counts` is read by `given_counts`: `{(rule, i): N}`, `{rule: [N…]}` (productions not named count 0) or an array. With
    `root_mass` given the flow must have exactly that root mass (a target's is one); otherwise the
    root mass is read off the start and must be positive.
    """
    N = given_counts(grammar, counts)
    if not N.any():
        raise InvalidArgument("the counts are all zero: no derivation is counted, so there is nothing to read")
    s = grammar.start_index
    visits = rule_totals(grammar, N)
    inflow = grammar.C_sparse.T @ N
    root = visits[s] - inflow[s] if root_mass is None else real_number(root_mass, "the root mass")
    inflow[s] += root
    gap = np.abs(visits - inflow) / np.maximum(np.maximum(visits, inflow), np.finfo(float).tiny)
    worst = int(np.argmax(gap))
    if gap[worst] > FLOW_TOLERANCE:
        where = f"the root mass {root:.12g} plus references" if worst == s else "references"
        raise Refused(
            f"flow is not conserved at rule {grammar.rules[worst]!r}: its productions are used "
            f"{visits[worst]:.12g} times, but it is entered {inflow[worst]:.12g} times ({where} from used productions)"
        )
    if not root > 0:
        raise Refused(
            f"the counts have no root mass at the start {grammar.start!r}: every visit is a reference "
            "from a counted production, so no derivation begins (VI.D3)"
        )
    used = np.flatnonzero(N > 0)
    reach = graph.reachable(grammar.C_sparse[used], grammar.prod_rule[used], len(grammar.rules), s)
    loose = [grammar.rules[k] for k in np.flatnonzero((visits > 0) & ~reach)]
    if loose:
        raise Refused(
            f"the counts circulate on rule(s) {', '.join(loose)}, which no derivation from the "
            "start enters through productions with a positive count (not anchored, VI.D3)"
        )
    return N


def count_system(grammar: Grammar, gamma: np.ndarray, counts: Any, root_mass: float | None = None,
                 cut: bool = False) -> np.ndarray:
    """`Γ̄_N`: the solution of the count system, per rule (0 at rules with `N(R) = 0`).

    The counts are checked by `flow_checked` first (`root_mass` as there), on `G`. With `cut` the
    system is read on `G_cut` (the cut arm, IV.20(d)): only the references inside a component, the
    references crossing a boundary entering as root mass `a_cut(R) = a(R) + Σ_q N(q) c_q(R)` — which
    the count ratios carry without being named, since the system divides each rule's row by `N(R)`.
    """
    N = flow_checked(grammar, counts, root_mass)
    gamma = number_array(gamma, "the charge")
    if gamma.shape != N.shape or not (np.all(gamma > 0) and np.all(np.isfinite(gamma))):
        raise InvalidArgument("the charge is an array with one positive finite value per production")
    total = rule_totals(grammar, N)
    seen = total > 0
    r = grammar.prod_rule
    ratio = np.where(seen[r], N / np.where(seen[r], total[r], 1.0), 0.0)
    M = systems.mean_matrix(grammar, ratio, cut=cut, sparse=True)
    d = np.bincount(r, ratio * gamma, minlength=len(total))
    Mv = M[np.flatnonzero(seen)][:, np.flatnonzero(seen)]
    parts = systems.blocks(grammar, seen)
    if systems.expected_size(Mv, parts) is None:
        raise SolveFailed(
            f"the count ratios are not a subcritical law in floating point (spectral radius "
            f"{systems.spectral_radius(Mv, parts):.6g}) although the flow checks out"
        )
    expected_charge = np.zeros(len(total))
    expected_charge[seen] = systems.resolvent_solve(Mv, d[seen], parts=parts)
    if not np.all(np.isfinite(expected_charge[seen]) & (expected_charge[seen] > 0)):
        raise SolveFailed("the count system has no positive solution in floating point")
    return expected_charge


def share_map(
    grammar: Grammar, gamma: np.ndarray, N: np.ndarray, x: np.ndarray, fallback: np.ndarray,
    cut: bool = False,
) -> np.ndarray:
    """`𝔪_x[N]`: shares `n_R N(p) γ_x(p)/Σ_q N(q) γ_x(q)` at counted rules, `fallback` at the others;
    with `cut`, `γ_x(p) = γ(p) + Σ_{S∈C(R)} c_p(S) x(S)` on `G_cut` (IV.20(d))."""
    r = read_grammar(grammar).prod_rule
    gamma, N, x = number_array(gamma, "the charge"), number_array(N, "the counts"), number_array(x, "the expected charges")
    if gamma.shape != r.shape or N.shape != r.shape or x.shape != (len(grammar.rules),):
        raise InvalidArgument("the share map reads a charge and counts, one per production, and expected charges, one per rule")
    if not (np.all(np.isfinite(gamma)) and np.all(np.isfinite(N)) and np.all(np.isfinite(x))):
        raise InvalidArgument("the share map reads finite numbers")
    num = N * (gamma + grammar.references(cut) @ x)
    total = np.bincount(r, num, minlength=len(grammar.rules))
    seen = rule_totals(grammar, N) > 0
    return np.where(seen[r], grammar.n[r] * num / np.where(total[r] > 0, total[r], 1.0), number_array(fallback, "the fallback shares"))
