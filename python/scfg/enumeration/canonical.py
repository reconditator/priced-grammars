"""ENUMERATE: the canonical order by size, rank and unrank, the global index, the uniform of a size.

The canonical order on `Der_n(R)` (II.D24): by the root production (grammar order), then by the
tuple of the children's sizes `(n_1, …, n_k)` (summing to `n − 1`) lexicographically, then by the
tuple of the children's ranks lexicographically, the first child most significant. With the counting sequence
`|Der_n(R)|` and, per production `p`, the series `suffix_j(p)[m]` counting the derivations of the children
`j, j+1, …` of `p` with `m` nodes in all (`counting.SizeStrata.suffix`):

    rank(τ) = Σ_{p' before p in R} suffix_0(p')[n−1]
            + Σ_i (Π_{i'<i} d^{S_{i'}}_{n_{i'}}) Σ_{v<n_i} d^{S_i}_v suffix_{i+1}(p)[rem_i − v]
            + mixed radix of (r_1, …, r_k) with radices d^{S_i}_{n_i},

`rem_i = n − 1 − Σ_{i'<i} n_{i'}`; `unrank` inverts it digit by digit (II.48(a)). The global index is
`idx(τ) = Σ_{m<|τ|} d_m + rank_{s,|τ|}(τ)` (II.D24): by size, then canonically (II.48(b)). The
uniform law on `Der_n(s)` is the unrank of a uniform index, the flat law given the size (II.48(c)).
The probability order lives in `kbest.py`; `scfg.enumerate(..., order="probability")` dispatches to it.

## Implements
II.D24, II.48 (G69: unranking, the index, the exact-size uniform sampler).

## Scope
Exact integer arithmetic throughout; a rank is a Python `int` of any size. Every traversal is
iterative. Listing `count` derivations from index `first` is `count` unranks (no incremental walk).
When `Der(s)` is finite the largest size is computed exactly (`flat.largest_size`), so the
index runs out at exactly `|Der(s)|`.
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np

from .. import flat
from ..counting import SizeStrata
from ..derivation import Derivation, assemble, positions_in
from ..errors import GrammarError, InvalidArgument, OutOfRange, Refused
from ..grammar import Grammar
from ..priced import pricing_of
from ..sample import generator, whole_number


class Canonical:
    """The canonical order of a grammar's derivations, with its tables grown on demand."""

    def __init__(self, grammar: Grammar, horizon: int = 8):
        horizon = whole_number(horizon, "the horizon")
        if not isinstance(grammar, Grammar):  # a pricing, or a record that carries one: its skeleton
            grammar = pricing_of(grammar, "the canonical order (of a Grammar)").grammar
        self.grammar = grammar
        self.counts = SizeStrata(grammar, [1] * len(grammar.productions), exact=True, horizon=horizon)
        self._kids = [[grammar.rule_positions[s] for s in p.refs] for p in grammar.productions]
        self.largest_size = flat.largest_size(grammar)  # None along a cyclic reach

    def _reach(self, n: int) -> None:
        if n > self.counts.horizon:
            self.counts.extend(max(n, 2 * self.counts.horizon))

    def count(self, n: int, rule: str | None = None) -> int:
        """`|Der_n(R)|`: the number of derivations of size `n ≥ 0` from `rule` (default the start); none has size 0."""
        n = whole_number(n, "a size")
        self._reach(n)
        g = self.grammar
        return int(self.counts.table(g.start if rule is None else g.rules[g.rule_index(rule)])[n])

    # -- unrank ---------------------------------------------------------------------------------

    def unrank(self, n: int, r: int, rule: str | None = None) -> Derivation:
        """`unrank_{R,n}(r)`: the derivation at position `r` of `Der_n(R)` (II.48(a))."""
        g = self.grammar
        root = g.start_index if rule is None else g.rule_index(rule)
        n, r = whole_number(n, "a size"), _position(r, "a rank")
        if r >= self.count(n, g.rules[root]):
            raise OutOfRange(f"rank {r} is out of range for size {n} from {g.rules[root]!r}")
        sequence: list[int] = []
        pending = [(root, n, r)]
        while pending:
            R, n_R, r_R = pending.pop()
            p, sizes, ranks = self._decode(R, n_R, r_R)
            sequence.append(p)
            pending.extend(reversed(list(zip(self._kids[p], sizes, ranks))))
        return assemble(g.productions, sequence)

    def _decode(self, R: int, n: int, r: int) -> tuple[int, tuple[int, ...], tuple[int, ...]]:
        """The root production, the children's sizes and ranks at position `r` of `Der_n(R)`."""
        g = self.grammar
        tables = self.counts
        for p in np.flatnonzero(g.prod_rule == R):
            block = int(tables.suffix(int(p), 0)[n - 1])
            if r < block:
                break
            r -= block
        else:
            raise OutOfRange("rank beyond the derivations of this size")
        p = int(p)
        kids = self._kids[p]
        sizes: list[int] = []
        rem, prefix = n - 1, 1  # nodes left for the children; Π d of the children fixed so far
        for i in range(len(kids)):
            child = tables.table(g.rules[kids[i]])
            rest = tables.suffix(p, i + 1)
            for v in range(1, rem - (len(kids) - 1 - i) + 1):
                block = prefix * int(child[v]) * int(rest[rem - v])
                if r < block:
                    break
                r -= block
            sizes.append(v)
            rem -= v
            prefix *= int(child[v])
        radices = [int(tables.table(g.rules[k])[v]) for k, v in zip(kids, sizes)]
        ranks = [0] * len(kids)
        for i in range(len(kids) - 1, -1, -1):
            r, ranks[i] = divmod(r, radices[i])
        return p, tuple(sizes), tuple(ranks)

    # -- rank -----------------------------------------------------------------------------------

    def rank(self, derivation: Derivation) -> int:
        """`rank_{R,|τ|}(τ)`: the position of `τ` in the canonical order of its size, among the derivations of its
        own root `R`. Refused (`InvalidArgument`) for a derivation of another grammar."""
        order = list(derivation.nodes())
        applied = positions_in(self.grammar, derivation)
        size: dict[int, int] = {}
        rank: dict[int, int] = {}
        for node, p in zip(reversed(order), reversed(applied)):  # children before parents
            n = 1 + sum(size[id(c)] for c in node.children)
            size[id(node)] = n
            self._reach(n)
            sizes = tuple(size[id(c)] for c in node.children)
            ranks = tuple(rank[id(c)] for c in node.children)
            rank[id(node)] = self._encode(p, n, sizes, ranks)
        return rank[id(derivation)]

    def _encode(self, p: int, n: int, sizes: tuple[int, ...], ranks: tuple[int, ...]) -> int:
        g, tables = self.grammar, self.counts
        R = g.prod_rule[p]
        offset = sum(int(tables.suffix(int(q), 0)[n - 1]) for q in np.flatnonzero(g.prod_rule == R) if q < p)
        kids = self._kids[p]
        rem, prefix = n - 1, 1
        for i in range(len(sizes)):
            v = sizes[i]
            child = tables.table(g.rules[kids[i]])
            rest = tables.suffix(p, i + 1)
            offset += prefix * sum(int(child[w]) * int(rest[rem - w]) for w in range(1, v))
            rem -= v
            prefix *= int(child[v])
        mixed = 0
        for k, v, r in zip(kids, sizes, ranks):
            mixed = mixed * int(tables.table(g.rules[k])[v]) + r
        return offset + mixed

    # -- the global index -----------------------------------------------------------------------

    def index(self, derivation: Derivation) -> int:
        """`idx(τ) = Σ_{m<|τ|} d_m + rank(τ)` (II.D24), for a derivation from the start (refused otherwise: the
        index counts those alone; `rank` reads a derivation from any rule)."""
        if derivation.rule != self.grammar.start:
            raise InvalidArgument(f"the index counts the derivations from the start {self.grammar.start!r}; this one is "
                                  f"from {derivation.rule!r} (its place among those of its rule and size is rank)")
        n = derivation.size
        self._reach(n)
        return int(self.counts.table(self.grammar.start)[:n].sum()) + self.rank(derivation)

    def at(self, i: int, max_size: int | None = None) -> Derivation:
        """The derivation at global index `i` (II.48(b)); `OutOfRange` past `|Der(s)|` when finite. The sizes are
        counted from one up, work that grows as the square of the size reached: with `max_size`, a derivation of more
        nodes is `Refused`."""
        from ..sweep.finite import shown  # inside the function: the package `sweep` reads this module

        i = _position(i, "an index")
        limit = math.inf if max_size is None else whole_number(max_size, "max_size", 1)
        n, before = 1, 0
        while self.largest_size is None or n <= self.largest_size:
            if n > limit:
                raise Refused(f"index {shown(i)} is a derivation of more than max_size={max_size} nodes ({shown(before)} "
                              "derivations have at most that many): raise max_size")
            d = self.count(n)
            if i < before + d:
                return self.unrank(n, i - before)
            before += d
            n += 1
        raise OutOfRange(f"index {shown(i)}: the grammar has {shown(before)} derivations")

    def uniform(self, n: int, size: int | None = None, seed: Any = None):
        """The uniform law on `Der_n(s)`: the unrank of a uniform index (II.48(c)); one or `size`."""
        d = self.count(n)
        draws = None if size is None else whole_number(size, "size")
        if d == 0:
            raise GrammarError(f"no derivation has size {n}")
        rng = generator(seed)

        def one() -> Derivation:
            return self.unrank(n, _below(rng, d))

        return one() if draws is None else tuple(one() for _ in range(draws))


def _position(value: Any, what: str) -> int:
    """A position as an int: a negative one is out of range, a value that is no integer of the wrong type."""
    if isinstance(value, (int, np.integer)) and value < 0:
        raise OutOfRange(f"{what} starts at 0, got {value}")
    return whole_number(value, what)


def _below(rng: np.random.Generator, d: int) -> int:
    """A uniform integer in `[0, d)` for a `d` of any size, by rejection on random bytes."""
    bits = d.bit_length()
    nbytes = (bits + 7) // 8
    while True:
        x = int.from_bytes(rng.bytes(nbytes), "big") >> (8 * nbytes - bits)
        if x < d:
            return x
