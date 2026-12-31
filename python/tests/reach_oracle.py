"""An independent oracle for the drawing layer's new laws (VII.D27): every derivation up to a size, enumerated.

`trees(grammar, rule, n)` lists every derivation of exactly `n` nodes from `rule` as a nested tuple
`(production key, (child, …))`; `preorder(tree)` its key sequence (the drawn derivations' key). Over them:
- `base(priced, tree)`: the caller's law `P(τ) = Π_u P(p_u | R_u)`;
- `reach(priced, target, budget, tree)`: the reach-label law `P^{R₀,K}(τ)` written straight from VII.D27's
  rule — at a node labelled `pending k` whose rule is not the target, the caller's row restricted to the
  productions with a child from which the target is reachable, renormalised, times the average over the
  eligible children of the product of the children's masses with that child `pending (k − 1)` (`done` at
  `k = 1`) and the others `done`; at the target and at `done`, `P`. The reachability is its own fixed
  point over the dependency graph (I.D2), not the drawer's search.
It reads the pricing output only (`priced.probabilities`), never a drawer's tables.
"""

from __future__ import annotations

from functools import cache

import numpy as np


def trees(grammar, rule, n):
    """Every derivation of exactly `n` nodes from `rule`, as `(key, children)` nested tuples."""

    @cache
    def of(R, size):
        out = []
        for p in grammar.rule(R):
            out.extend((p.key, kids) for kids in seqs(p.refs, size - 1))
        return tuple(out)

    @cache
    def seqs(refs, size):
        if not refs:
            return ((),) if size == 0 else ()
        out = []
        for first in range(1, size - len(refs) + 2):
            for t in of(refs[0], first):
                out.extend((t,) + rest for rest in seqs(refs[1:], size - first))
        return tuple(out)

    return of(rule, n)


def preorder(tree):
    out, stack = [], [tree]
    while stack:
        key, kids = stack.pop()
        out.append(key)
        stack.extend(reversed(kids))
    return tuple(out)


def size(tree):
    return len(preorder(tree))


def height(tree):
    key, kids = tree
    return 1 + max((height(k) for k in kids), default=0)


def _P(priced):
    g = priced.grammar
    array = np.asarray(priced.probabilities.array, dtype=float)
    return {p.key: float(array[i]) for i, p in enumerate(g.productions)}


def base(priced, tree):
    P = _P(priced)

    def go(t):
        key, kids = t
        out = P[key]
        for k in kids:
            out *= go(k)
        return out

    return go(tree)


def reaches_target(grammar, target):
    """`{R: target ∈ Reach(R)}` by a fixed point: R reaches the target if it is the target or one of its
    productions references a rule that does."""
    reach = {R: target == R for R in grammar.rules}
    changed = True
    while changed:
        changed = False
        for p in grammar.productions:
            if not reach[p.rule] and any(reach[s] for s in p.refs):
                reach[p.rule] = changed = True
    return reach


def reach(priced, target, budget, tree):
    """`P^{R₀,K}(τ)` from VII.D27's rule (see the module)."""
    g = priced.grammar
    P = _P(priced)
    ok = reaches_target(g, target)

    def go(t, k):
        key, kids = t
        R = key[0]
        if k == 0 or target == R:
            out = P[key]
            for c in kids:
                out *= go(c, 0)
            return out
        prod = g.rule(R)[key[1]]
        E = [j for j, s in enumerate(prod.refs) if ok[s]]
        if not E:
            return 0.0
        row = sum(P[q.key] for q in g.rule(R) if any(ok[s] for s in q.refs))
        total = 0.0
        for j in E:
            m = 1.0
            for i, c in enumerate(kids):
                m *= go(c, k - 1 if i == j else 0)
            total += m / len(E)
        return P[key] / row * total

    s = g.start
    return go(tree, budget if s != target else 0)
