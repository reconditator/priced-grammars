"""The sums of a table over every size, as least fixed points; the largest derivation sizes.

The sum over every size of a table `T^R_n` with coefficient `a_p` is the least solution of its
generating system `y_R = Σ_{p∈R} a_p Π_S y_S^{c_p(S)}` (I.D18, II.11(a)), read from the one engine
(`systems.log_least_solution`, in logs, component by component); a solution whose Jacobian has
spectral radius within `CRITICAL_SLACK` of one is read as infinite (critical). When the reach of a
rule is acyclic its derivations are finitely many, all within `longest_per_rule`.

## Implements
I.D18 and II.11(a) (the sums as least fixed points).

## Scope
The engine's verdicts are certified under outward rounding (`systems.py`): "finite" is a checked supersolution with
the Jacobian's radius checked below `1 − CRITICAL_SLACK`, "infinite or critical" a checked growth
vector or a radius at least that at a point below the solution; `Undecided` is raised in between. A
value past the float range reads `inf` in `least_fixed_point` (the log form keeps it).
"""

from __future__ import annotations

import numpy as np

from ..grammar import Grammar
from ..systems import log_least_solution

# A least solution whose Jacobian has ρ ≥ 1 − this is read as infinite (critical). Reading a critical
# system as infinite is an implementation choice; Lean backs only ρ(𝒥(μ)) ≥ 1 − ε (Jacobian monotonicity).
CRITICAL_SLACK = 1e-7


def log_least_fixed_point(grammar: Grammar, log_a: np.ndarray) -> np.ndarray | None:
    """`ln y_R` for the least solution of `y_R = Σ_{p∈R} a_p Π_S y_S^{c_p(S)}` (`ln a_p = log_a(p)`),
    from the one engine; None when the system is infinite or critical on some rule."""
    L = log_least_solution(grammar, np.asarray(log_a, dtype=float), critical=CRITICAL_SLACK)
    return None if np.any(np.isposinf(L)) else L


def least_fixed_point(grammar: Grammar, a: np.ndarray) -> np.ndarray | None:
    """The least solution itself, `exp(log_least_fixed_point)` (`a ≥ 0`); None when infinite or critical.

    Read from the one engine, `systems.least_solution` (Newton from below, component by component).
    A value past the float range reads `inf`; callers that need the digits use the log form.
    """
    with np.errstate(divide="ignore"):
        L = log_least_fixed_point(grammar, np.log(np.asarray(a, dtype=float)))
    if L is None:
        return None
    with np.errstate(over="ignore"):
        return np.exp(L)


def largest_sizes(grammar: Grammar) -> np.ndarray | None:
    """The largest derivation size from every rule when `Der(s)` is finite (no cyclic component),
    else None: bottom-up, `longest(R) = max_p (1 + Σ_S c_p(S) longest(S))`, exact."""
    if any(comp.cyclic for comp in grammar.condensation):
        return None
    longest = [0] * len(grammar.rules)
    at = grammar.rule_positions
    for comp in grammar.condensation:  # bottom-up, every component a single acyclic rule
        r = comp.rules[0]
        longest[r] = 1 + max(sum(longest[at[s]] for s in p.refs) for p in grammar.rule(grammar.rules[r]))
    # a size may be exponential in the number of rules: Python's integers where 64 bits do not hold it
    return np.array(longest, dtype=np.int64 if max(longest) < 2**63 else object)


def longest_per_rule(grammar: Grammar) -> np.ndarray:
    """The largest derivation size from every rule, `inf` where the rule reaches a cyclic component:
    bottom-up, `longest(R) = max_p (1 + Σ_S c_p(S) longest(S))` (a rule whose reach is acyclic has
    finitely many derivations, all within this size)."""
    longest = np.zeros(len(grammar.rules))
    refs = grammar.references()
    for comp in grammar.condensation:  # bottom-up
        if comp.cyclic:
            longest[list(comp.rules)] = np.inf
            continue
        r = comp.rules[0]
        prods = np.flatnonzero(grammar.prod_rule == r)
        through = np.asarray(refs[prods] @ longest).ravel()
        longest[r] = 1 + float(through.max())
    return longest

