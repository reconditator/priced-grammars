"""The span `ϖ_C` of a cyclic component and its occupied residues (II.D12; II.22(b)), in exact integer arithmetic.

`component_spans` reads the gcd of the sizes of the completed in-component returns by potentials on the
in-component edges; `occupied_residues` the residues mod `ϖ_C` of the sizes of the derivations through a rule,
by a fixed point on residue sets. Both read the skeleton only. A piece of `measure.counting_sequence`, which
re-exports every name here: the mathematics and the scope are in that module's docstring.
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np

from ..errors import Refused
from ..grammar import Grammar
from ..systems import cheapest
from . import common


def _size_lattice(g: Grammar) -> tuple[np.ndarray, np.ndarray]:
    """`(x0, d)` per rule: the least size of a derivation from the rule and the gcd of the differences of its
    derivation sizes (`0` when it has one size), exact integers by a fixed point (every size set is
    `x0 + d ℕ`-generated: its gcd is `gcd(x0, d)`). Unproductive rules read `x0 = −1`."""
    least = cheapest(g, np.ones(len(g.productions)))
    x0 = np.where(np.isfinite(least), np.round(least), -1).astype(np.int64)
    C = g.C_sparse.tocsr()
    d = np.zeros(len(g.rules), dtype=np.int64)
    live = x0 >= 0
    while True:
        changed = False
        for p in range(len(g.productions)):
            R = int(g.prod_rule[p])
            row = slice(C.indptr[p], C.indptr[p + 1])
            kids, counts = C.indices[row], C.data[row].astype(np.int64)
            if not live[R] or not np.all(live[kids]):
                continue
            size = 1 + int(np.sum(counts * x0[kids]))
            new = math.gcd(int(d[R]), abs(size - int(x0[R])), *[int(v) for v in d[kids]])
            if new != d[R]:
                d[R], changed = new, True
        if not changed:
            return x0, d


def _component_span(g: Grammar, comp, x0: np.ndarray, d: np.ndarray) -> int:
    """`ϖ_C`: the gcd of the sizes of the completed in-component returns (II.D12), by potentials on the in-component
    edges `X → Y` (a production of `X` and one reference labelled `Y`, the other references complete subtrees): an edge's
    sizes are `w0 + d_e ℕ`-generated, and the gcd over closed walks is `gcd(d_e, w0 + π(X) − π(Y))` over all edges."""
    C = g.C_sparse.tocsr()
    inside = {int(r) for r in comp}
    edges = []
    for p in np.flatnonzero(np.isin(g.prod_rule, list(inside))):
        X = int(g.prod_rule[p])
        row = slice(C.indptr[p], C.indptr[p + 1])
        kids, counts = C.indices[row], C.data[row].astype(np.int64)
        total = 1 + int(np.sum(counts * x0[kids]))
        for Y, c in zip(kids, counts):
            if int(Y) not in inside:
                continue
            gaps = [int(d[k]) for k, n in zip(kids, counts) for _ in range(int(n) - (1 if k == Y else 0))]
            edges.append((X, int(Y), total - int(x0[Y]), math.gcd(0, *gaps) if gaps else 0))
    potential = {int(comp[0]): 0}
    frontier = [int(comp[0])]
    while frontier:
        X = frontier.pop()
        for a, b, w, _ in edges:
            if a == X and b not in potential:
                potential[b] = potential[X] + w
                frontier.append(b)
    span = 0
    for a, b, w, gap in edges:
        span = math.gcd(span, gap, w + potential[a] - potential[b])
    return abs(span)


def component_spans(source: Any, start: str | None = None) -> dict[tuple[str, ...], int]:
    """`ϖ_C`, the span of each cyclic component reachable from `start` (II.D12; II.22(b)).

    The gcd of the sizes of the completed in-component returns at a rule of `C` — a derivation fragment from `R`
    to one `R`-labelled hole whose path stays in `C`, every other subtree complete, its size counting every
    production application — the same at every rule of `C`. It is not the period of the in-component graph,
    which ignores the hanging subtrees (W-II.22: `B → b⟨B⟩⟨T⟩` has span `2`). Exact integer arithmetic on the
    skeleton; takes a grammar or a priced grammar. Hands back nothing (a measurement).
    """
    g = source if isinstance(source, Grammar) else source.grammar
    s = common.start_index(g, start)
    x0, d = _size_lattice(g)
    return {common.component_key(g, comp): _component_span(g, comp, x0, d) for comp in common.cyclic_components(g, common.reach(g, s))}


def occupied_residues(source: Any, rule: str, start: str | None = None) -> tuple[int, frozenset[int]]:
    """`(ϖ_C, residues)`: the span of the cyclic component `C` of `rule` and the residues mod `ϖ_C` of the sizes
    of the complete derivations from `start` that have a node labelled `rule` (II.D12's occupied residues;
    II.22(b)).

    Above some size those classes form a set with bounded gaps along which II.22(b) reads the size strata of a
    lowest dominant component. Exact: residue sets mod `ϖ_C` per rule, by a fixed point over the productions
    (a size is one plus its children's), the marked set requiring one child to hold the node. Refused when
    `rule` is in no cyclic component or is not reachable from `start`. Hands back nothing (a measurement).
    """
    g = source if isinstance(source, Grammar) else source.grammar
    s = common.start_index(g, start)
    R = g.rule_index(rule)
    comp = next((c for c in common.cyclic_components(g, common.reach(g, s)) if R in c), None)
    if comp is None:
        raise Refused(f"rule {rule!r} is in no cyclic component reachable from {g.rules[s]!r}")
    x0, d = _size_lattice(g)
    w = _component_span(g, comp, x0, d)
    full = (1 << w) - 1

    def shift(mask: int, k: int) -> int:
        k %= w
        return ((mask << k) | (mask >> (w - k))) & full

    def add(a: int, b: int) -> int:
        out = 0
        for k in range(w):
            if a >> k & 1:
                out |= shift(b, k)
        return out

    C = g.C_sparse.tocsr()
    sizes = [0] * len(g.rules)
    marked = [0] * len(g.rules)
    while True:
        changed = False
        for p in range(len(g.productions)):
            X = int(g.prod_rule[p])
            row = slice(C.indptr[p], C.indptr[p + 1])
            kids = [int(k) for k, n in zip(C.indices[row], C.data[row]) for _ in range(int(n))]
            plain = shift(1, 1)
            for k in kids:
                plain = add(plain, sizes[k])
            mark = plain if X == R else 0
            for i in range(len(kids)):
                m = shift(1, 1)
                for j, k in enumerate(kids):
                    m = add(m, marked[k] if i == j else sizes[k])
                mark |= m
            new_sizes, new_marked = sizes[X] | plain, marked[X] | mark
            if (new_sizes, new_marked) != (sizes[X], marked[X]):
                sizes[X], marked[X], changed = new_sizes, new_marked, True
        if not changed:
            break
    return w, frozenset(k for k in range(w) if marked[s] >> k & 1)
