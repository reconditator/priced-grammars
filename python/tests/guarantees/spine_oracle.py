"""An independent brute-force oracle for the measurements of the spine, coverage and images.

Every derivation from a rule with at most `cap` nodes is listed by my own recursion over exact sizes
(no library enumeration), as a nested tuple `(production position, (child, ...))`, with its
probability under given rows `P`. The readings below sum over that list; the mass of the derivations
past the cap is reported so a test can bound what the list misses.
"""

from __future__ import annotations

from functools import cache

import numpy as np


def derivations(g, cap):
    """`by_size[R][n]`: every derivation from rule `R` with exactly `n` nodes, `n ≤ cap`."""
    kids = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
    prods = [list(np.flatnonzero(g.prod_rule == R)) for R in range(len(g.rules))]

    @cache
    def exact(R, n):
        out = []
        for p in prods[R]:
            for children in splits(tuple(kids[p]), n - 1):
                out.append((int(p), children))
        return tuple(out)

    @cache
    def splits(rules, n):
        if not rules:
            return ((),) if n == 0 else ()
        out = []
        rest = len(rules) - 1
        for k in range(1, n - rest + 1):
            for first in exact(rules[0], k):
                for tail in splits(rules[1:], n - k):
                    out.append((first,) + tail)
        return tuple(out)

    return {R: {n: exact(R, n) for n in range(1, cap + 1)} for R in range(len(g.rules))}


def listing(g, P, R, cap):
    """`[(derivation, probability, size)]` for every derivation from `R` with at most `cap` nodes."""
    out = []
    table = derivations(g, cap)[R]
    for n in range(1, cap + 1):
        for d in table[n]:
            out.append((d, prob(P, d), n))
    return out


def prob(P, d):
    value, stack = 1.0, [d]
    while stack:
        p, children = stack.pop()
        value *= P[p]
        stack.extend(children)
    return value


def nodes(g, d):
    """`(production position, depth, rules along the path from the root, the node's rule last, path)`
    for every node of `d`."""
    out, stack = [], [(d, 0, (), ())]
    while stack:
        (p, children), depth, above, path = stack.pop()
        rules = above + (int(g.prod_rule[p]),)
        out.append((p, depth, rules, path))
        for j, c in enumerate(children):
            stack.append((c, depth + 1, rules, path + (j,)))
    return out


def uses(d):
    found, stack = set(), [d]
    while stack:
        p, children = stack.pop()
        found.add(p)
        stack.extend(children)
    return found


def to_library(g, d):
    """My tuple derivation as the library's `Derivation` (for maps written on library derivations)."""
    from scfg.derivation import Derivation

    p, children = d
    return Derivation(g.productions[p], tuple(to_library(g, c) for c in children))
