"""The lazy sorted lists of the probability order: candidates produced on demand from a best-first product.

A `Lazy` list is the sorted list of one `(R, n)` (or of one suffix of a production's children),
produced on demand: a heap of `Entry`s, a sentinel standing for the splits not yet evaluated, and the
cursors (`LeafAt`, `NodeAt`, `SuffixAt`, `SplitAt`) naming where each candidate sits in its product.
`LastChild` reads the last child's list as a suffix list. The search that owns the lists, its keys
and its stopping test are in `kbest.py`.

## Implements
The lazy best-first product of II.49 (the order within one size).

## Scope
The lists hold what they produce (no eviction); the owner counts their memory through `charge`.
"""

from __future__ import annotations

import heapq
from dataclasses import dataclass, field
from typing import NamedTuple

import numpy as np

from ..derivation import Derivation


@dataclass(order=True)
class Item:
    """One derivation of `(R, n)` with its key `(−ln P rounded, rank tuple)`; or one suffix choice
    with its key `(−ln P rounded, sizes, the children's rank tuples concatenated)`."""

    key: tuple
    derivations: tuple[Derivation, ...] = field(compare=False)


# The cursors: where a list's candidate sits in its lazy product. Each kind lives in lists of its own
# (a leaf only at size 1, a node product above it), so two cursors compared or hashed together are
# always of one kind.


class SplitAt(NamedTuple):
    """The sentinel's cursor: the `i`-th split of the list, not yet evaluated."""

    i: int


class LeafAt(NamedTuple):
    """A terminal production `p` (size 1)."""

    p: int


class NodeAt(NamedTuple):
    """Production `p` at size `n`, its first child of size `n_1`: the `a`-th item of the first
    child's list with the `b`-th of the remaining children's."""

    p: int
    n: int
    n_1: int
    a: int
    b: int


class SuffixAt(NamedTuple):
    """The children `j, j+1, …` of `p` with `m` nodes, child `j` of size `n_j`: the `a`-th item of
    child `j`'s list with the `b`-th of the children after it."""

    p: int
    j: int
    m: int
    n_j: int
    a: int
    b: int


class Entry(NamedTuple):
    """A heap entry: its `order` (`(cost, 1, …)` for a candidate, `(bound, 0)` for the sentinel), its
    unique `cursor` (which breaks exact ties) and the candidate `item` (None for the sentinel)."""

    order: tuple
    cursor: tuple
    item: Item | None


class Lazy:
    """A sorted list produced on demand: `get(i)` is the `i`-th smallest item, or None when exhausted.

    The heap holds `Entry`s: `order` is `(cost, 1, …)` for an item and `(bound, 0)` for the
    sentinel, the one entry standing for the splits not yet evaluated (their corners' lower bounds
    ascending in `bounds`, `cursors(i)` the `i`-th corner); the cursor is unique and breaks exact ties; `evaluate(cursor)` is the entry at a
    corner or None, `step(cursor)` the entries at its successors in the product. `charge()` is
    called once per corner evaluated and per entry pushed: the owner's accounting.
    """

    def __init__(self, bounds: np.ndarray, cursors, evaluate, step, charge):
        self.items: list[Item] = []
        self.heap: list[Entry] = []
        self.seen: set = set()
        self.bounds, self.cursors, self.evaluate, self.step, self.charge = bounds, cursors, evaluate, step, charge
        self.next_split = 0
        self._sentinel()

    def _sentinel(self) -> None:
        if self.next_split < len(self.bounds):
            heapq.heappush(self.heap, Entry((float(self.bounds[self.next_split]), 0), SplitAt(self.next_split), None))

    def get(self, i: int) -> Item | None:
        """The `i`-th smallest item (from 0), or None past the last."""
        while len(self.items) <= i and self.heap:
            top = heapq.heappop(self.heap)
            if top.item is None:  # the sentinel: evaluate the next split's corner, then stand for the rest
                corner = self.cursors(top.cursor.i)
                self.next_split += 1
                self._sentinel()
                self.seen.add(corner)
                self.charge()
                entry = self.evaluate(corner)
                if entry is not None:
                    heapq.heappush(self.heap, entry)
                continue
            self.items.append(top.item)
            for nxt in self.step(top.cursor):
                if nxt.cursor not in self.seen:
                    self.seen.add(nxt.cursor)
                    heapq.heappush(self.heap, nxt)
                    self.charge()
        return self.items[i] if i < len(self.items) else None


class LastChild:
    """The last child's sorted list read as a suffix list: key `(−ln P, (m,), (rank,))`, on demand."""

    def __init__(self, node: Lazy, m: int):
        self.node, self.m = node, m

    def get(self, i: int) -> Item | None:
        """The `i`-th entry of the child's list as a suffix item, or None past the last."""
        it = self.node.get(i)
        return None if it is None else Item((it.key[0], (self.m,), it.key[1]), it.derivations)
