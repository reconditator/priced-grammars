"""Yield-neutral cycles: where a word can be pumped without changing it (VII.57(e)).

A production of `R` takes a *yield-neutral step* to `S` when its body has a reference to `S` and every other
position of the body is a reference whose rule derives the empty word: the subtree at that reference can be wrapped in one more application of the production, its side
branches spelling nothing, and the word does not move. A rule lies on a *yield-neutral cycle* when a nonempty
chain of such steps leads from it back to itself. A word has finitely many parses
exactly when no rule of a parse of it lies on such a cycle (VII.57(e), the cycle form; the forest form is
`parse_by_theorem.parse_count`, infinite exactly when the span grammar of the word is cyclic).

`nullable_rules(grammar, bodies=None)` is the least fixed point "some production of `R` has no token and only
nullable references"; `yield_neutral_cycles(grammar, bodies=None)` the rules on a yield-neutral cycle. Both read
the skeleton and the bodies only: a static test, no pricing, no word.

## Implements
VII.57(e) (the yield-neutral cycle of the cycle form; the static half of VII.57(e)); G104.

## Scope
The bodies are the grammar's own (`bodies=None`) or a mapping from production key to a body, as the span form
and the yield automaton read them. Which words are affected is the parse count's question, per word.
"""

from __future__ import annotations

from typing import Any

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

from ..errors import WrongType
from ..grammar import Grammar, Production
from ..priced import priced_of
from .yield_automaton import _body, body_plan

__all__ = ["nullable_rules", "yield_neutral_cycles"]


def _grammar(grammar: Any) -> Grammar:
    g = grammar if isinstance(grammar, Grammar) else getattr(priced_of(grammar), "grammar", None)
    if not isinstance(g, Grammar):
        raise WrongType(f"a yield-neutral test reads a Grammar or a pricing, not {type(grammar).__name__}")
    return g


def _plan(p: Production, bodies: Any):
    lead, pieces = body_plan(p, _body(bodies, p))
    token_free = not lead and not any(after for _, after in pieces)
    return token_free, [p.refs[ref] for ref, _ in pieces]


def nullable_rules(grammar: Any, bodies: Any = None) -> tuple[str, ...]:
    """The rules that derive the empty word, in the grammar's order: the least fixed point
    of "some production of `R` spells no token and references only nullable rules"."""
    g = _grammar(grammar)
    plans = [_plan(p, bodies) for p in g.productions]
    nullable = np.zeros(len(g.rules), dtype=bool)
    pos = g.rule_positions
    changed = True
    while changed:
        changed = False
        for p, (token_free, refs) in zip(g.productions, plans):
            R = pos[p.rule]
            if not nullable[R] and token_free and all(nullable[pos[S]] for S in refs):
                nullable[R] = changed = True
    return tuple(R for R, k in zip(g.rules, nullable) if k)


def yield_neutral_cycles(grammar: Any, bodies: Any = None) -> tuple[str, ...]:
    """The rules on a yield-neutral cycle (VII.57(e)), in the grammar's order: `R`
    returns to itself along a nonempty chain of yield-neutral steps, a step `R → S` being a production of `R`
    with no token, a reference to `S`, and every other reference to a rule that derives the empty word. A
    word with a parse visiting one of these rules has infinitely many parses; a word whose parses visit none
    has finitely many (the cycle form of VII.57(e)). A static test of the skeleton and the bodies."""
    g = _grammar(grammar)
    pos = g.rule_positions
    nullable = {pos[R] for R in nullable_rules(g, bodies)}
    rows, cols = [], []
    for p in g.productions:
        token_free, refs = _plan(p, bodies)
        if not token_free:
            continue
        R = pos[p.rule]
        idx = [pos[S] for S in refs]
        for k, S in enumerate(idx):
            if all(T in nullable for j, T in enumerate(idx) if j != k):
                rows.append(R)
                cols.append(S)
    n = len(g.rules)
    if not rows:
        return ()
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(n, n))
    _, label = connected_components(A, directed=True, connection="strong")
    size = np.bincount(label, minlength=n)
    loop = np.zeros(n, dtype=bool)
    loop[[r for r, c in zip(rows, cols) if r == c]] = True
    return tuple(R for k, R in enumerate(g.rules) if size[label[k]] > 1 or loop[k])
