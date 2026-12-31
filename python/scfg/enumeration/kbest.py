"""The probability order of a base's law: the `k` most probable derivations, by II.49(b)'s stopping test.

The probability order puts `τ` before `τ′` iff `P(τ) > P(τ′)`, or `P(τ) = P(τ′)` and
`idx(τ) < idx(τ′)` (II.D24). Within one size the order is by `(−ln P, rank)`, and it is found by a
lazy best-first product over the derivation's structure: the best derivations of `(R, n)` come from
a production `p`, a first child of size `n_1` and the remaining children with `n − 1 − n_1` nodes
in all, each side a sorted list of its own; the composite key — `−ln P` summed, the rank assembled
from the sizes and ranks — is monotone in each side's order, so the products are enumerated
lazily from their corners (one heap per `(R, n)`, items produced on demand and kept).

Two devices keep the lists cheap. The rank is never computed as an integer: the canonical order
within a size is by the root production, then the tuple of the children's sizes, then the tuple
of the children's ranks (II.D24), so a derivation's rank is represented by the flat tuple
`(p, sizes…, children's rank tuples concatenated)`, whose lexicographic order is the canonical
order among derivations of one `(R, n)` (two such tuples differ, when they do, at a position both
hold: the root production fixes the number of references and the sizes fix each child's `(R_i, n_i)`, so by
induction neither is a proper prefix of the other); across sizes `idx` orders by the size
first, so the merge key is `(−ln P, |τ|, rank tuple)`. A flat tuple compares in C in a few steps
where nested tuples would walk a long chain of unary nodes element by element. And the
splits of a list (its production and first-child size) are not all evaluated when the list is
created: the least cost of a derivation of every `(R, n)` and of every suffix of children is
tabulated once by a min-plus recursion over the sizes (`counting.SizeStrata(minplus=True)`), the
splits are sorted by that lower bound, and a single sentinel entry in the heap stands for the
unevaluated splits; a split's corner is evaluated — and the lists it reads created — only when the
sentinel reaches the top. Since the bound is the corner's exact cost (up to the rounding of the
sums, absorbed by a slack of `1e-9` a node), the lists' order is unchanged.

Across sizes the stopping test of II.49(b) decides: when the `k` most probable derivations among
those of size at most `L` all have probability strictly greater than `P(|τ| > L)`, they are the
first `k` of the probability order; since the tail mass vanishes as `L` grows, the search over
sizes terminates. II.49(b) (`PricedGrammars.Book.ChapterII.setOf_probRank_lt_eq_of_tail_lt`) holds at any `T ≥ P(|τ| > L)`.
The `k` probabilities are read from below (`least_probability`: each `−ln P` raised by the nine-decimal
roundings it carries, `KEY_ERROR` a node) and checked against the floats' tail with a `1e-13` margin:
`T` is `counting.Tail.log_beyond` (the tabulated sum plus the remainder beyond the horizon, raised by
`1e-13` of the total, `counting.tail.ROUNDING`). That margin is not an a-priori bound
on the floats' error (the tabulated masses come out of an `L`-deep convolution), so the test is the
floats' reading of II.49(b), not a certificate under outward rounding. An a-priori tail bound (from the
bracket's row bounds, as `measure.stage_certificate` does) is not implemented.

## Implements
II.D24 (the probability order), II.49 (G69: existence, the stopping test of (b) read in floats, pricing output only).

## Scope
Probabilities are compared after rounding `−ln P` to nine decimals, so derivations whose
probabilities agree to that precision are ordered by the canonical index; a genuine gap smaller
than `1e-9` in `−ln P` is read as a tie: the order is II.D24's up to that resolution (the
stopping test's comparison with the tail is not affected: it reads the probabilities from below). The search doubles `L` up to `max_size` (default 2^14),
and the memory the lists hold — every candidate created (a corner evaluated or a heap entry: a
derivation with its key, about 600 bytes plus 8 a rank entry) and the split tables (16 bytes a
split) — is counted
against `max_memory` (default 4 GiB); past either the search is refused with the numbers (the
candidates held, the search size, the tail mass beyond the last size). Termination is tied to
that budget: every step of a list's iteration either evaluates a split (charged; each list has finitely
many) or produces an item and at most two successor candidates (charged), so the evaluations
number at most three times the charged candidates, each in time proportional to the production's
number of references; `max_seconds` (optional) adds a wall-clock refusal on top. On a base whose size law has a
heavy tail the test closes only at a size the lists cannot afford. Each size's list is
built only as far as the request needs.
"""

from __future__ import annotations

import heapq
import math
import sys
import time
from collections.abc import Callable
from functools import partial
from typing import Any

import numpy as np

from .. import flat
from ..bases import as_priced
from ..counting import SizeStrata, Tail
from ..derivation import Derivation
from ..draw import pricing_rows
from ..errors import InvalidArgument, Refused
from ..priced import PricedGrammar
from ..sample import whole_number
from .lazy import Entry, Item, LastChild, Lazy, LeafAt, NodeAt, SuffixAt

ROUNDING = 9
SLACK = 10.0 ** (-ROUNDING)  # a split's lower bound is lowered by this much per node: the sums' rounding
KEY_ERROR = 1.5 * SLACK + 1e-15  # a key's error a node: three nine-decimal roundings and the float costs (II.49(b))
RECURSION_LIMIT = 200_000
MAX_SIZE = 1 << 14
MAX_MEMORY = 4 * 2**30  # bytes the sorted lists may hold before the search is refused with the numbers
BYTES_PER_ITEM = 600  # a candidate: a derivation node, its children tuple, its key and the heap or list slot
BYTES_PER_SPLIT = 16  # a split's lower bound and its index in a list's split table
BYTES_PER_RANK_ENTRY = 8  # one position of a flat rank tuple
CLOCK_EVERY = 256  # candidates between two readings of the wall clock


def _node_at(n: int, p: int, n_1: int) -> LeafAt | NodeAt:
    return LeafAt(p) if n_1 == 0 else NodeAt(p, n, n_1, 0, 0)


def _suffix_at(j: int, m: int, p: int, n_j: int) -> SuffixAt:
    return SuffixAt(p, j, m, n_j, 0, 0)


def _split_at(cursor: Callable[[int, int], Any], p: np.ndarray, first: np.ndarray, i: int) -> Any:
    """The first cursor of the `i`-th split."""
    return cursor(int(p[i]), int(first[i]))


class ProbabilityOrder:
    """The probability order of a priced grammar's law from its start, with II.49(b)'s stopping test."""

    def __init__(
        self,
        priced: PricedGrammar,
        max_size: int = MAX_SIZE,
        max_memory: float = MAX_MEMORY,
        max_seconds: float | None = None,
    ):
        priced = as_priced(priced)  # a record is read as its pricing, a Grammar at its unit base
        max_size = whole_number(max_size, "max_size", 1)
        if not max_memory > 0:
            raise InvalidArgument(f"max_memory must be a positive number of bytes, got {max_memory!r}")
        if max_seconds is not None and not max_seconds > 0:
            raise InvalidArgument(f"max_seconds must be positive or None, got {max_seconds!r}")
        self.priced = priced
        self.max_size = max_size
        self.max_memory = max_memory
        self.max_seconds = max_seconds
        self.items = 0  # the candidates created so far, over every list
        self.bytes = 0  # the memory the lists hold: candidates and split tables
        self.grammar = priced.grammar
        rows = pricing_rows(priced)  # the drawing layer's one read: `.log` keeps the digits below the smallest double
        log_P = rows.log
        # the size law `ln p^R_n` and its remainder beyond the horizon (an upper bound when outward):
        # the stopping test's tail; a proper law has total 1 on every rule
        self.masses = SizeStrata(self.grammar, rows.array, exact=False, horizon=8, log_coefficient=log_P)
        self.remainder = Tail(self.masses, np.zeros(len(self.grammar.rules)))
        self.cost = [round(float(c), ROUNDING) for c in -log_P]  # −ln P(p|R)
        # the least cost of a derivation of (R, n), and of the children j, j+1, … of p with m nodes
        self.least = SizeStrata(self.grammar, self.cost, exact=False, horizon=8,
                            log_coefficient=np.asarray(self.cost), minplus=True)
        self._kids = [[self.grammar.rule_positions[s] for s in p.refs] for p in self.grammar.productions]
        self._prods = [[] for _ in self.grammar.rules]  # the productions of each rule, in production order
        for p, R in enumerate(self.grammar.prod_rule):
            self._prods[int(R)].append(p)
        self._lists: dict[tuple, Lazy | LastChild] = {}
        self._L = 0  # the search size
        self._closed, self._tail = 0, 1.0  # the last size searched whole, and the mass beyond it
        self._deadline: float | None = None
        self._largest = flat.largest_size(self.grammar)  # None along a cyclic reach

    @classmethod
    def of(cls, source: Any) -> "ProbabilityOrder":
        """The probability order of a priced grammar, or of anything that carries one (`as_priced`)."""
        return cls(source)

    def _reach(self, n: int) -> None:
        if n > self.least.horizon:
            self.least.extend(max(n, 2 * self.least.horizon))

    # -- per (rule, size) and per suffix --------------------------------------------------------

    def _node(self, R: int, n: int) -> Lazy:
        """The derivations of `(R, n)` sorted by `(−ln P, rank)`."""
        key = ("node", R, n)
        if key not in self._lists:
            self._reach(n)
            T = self.least.tables
            prods, firsts, bounds = [], [], []
            for p in self._prods[R]:
                kids = self._kids[p]
                if not kids:
                    if n == 1:
                        prods.append([p])
                        firsts.append([0])
                        bounds.append([self.cost[p]])
                elif len(kids) == 1:
                    if n > 1:
                        prods.append([p])
                        firsts.append([n - 1])
                        bounds.append([self.cost[p] + T[kids[0], n - 1]])
                elif n > len(kids):  # the first child takes n_1 nodes, the other k − 1 at least one each
                    n_1 = np.arange(1, n - len(kids) + 1)
                    rest = self.least.suffix(p, 1)[n - 1 - n_1]
                    prods.append(np.full(len(n_1), p))
                    firsts.append(n_1)
                    bounds.append(self.cost[p] + T[kids[0], n_1] + rest)
            self._lists[key] = self._lazy(
                prods, firsts, bounds, n,
                partial(_node_at, n),
                self._node_item, self._node_step)
        return self._lists[key]

    def _lazy(self, prods, firsts, bounds, n: int, cursor, evaluate, step) -> Lazy:
        """A list over the splits `(production, first size)` with finite lower bounds, ascending."""
        if prods:
            p = np.concatenate([np.asarray(a, dtype=np.int64) for a in prods])
            f = np.concatenate([np.asarray(a, dtype=np.int64) for a in firsts])
            b = np.concatenate([np.asarray(a, dtype=float) for a in bounds])
            keep = np.isfinite(b)
            order = np.argsort(b[keep], kind="stable")
            p, f, b = p[keep][order].astype(np.int32), f[keep][order].astype(np.int32), b[keep][order] - n * SLACK
        else:
            p = f = np.zeros(0, dtype=np.int32)
            b = np.zeros(0)
        self._charge(BYTES_PER_SPLIT * len(b) + 200)
        return Lazy(b, partial(_split_at, cursor, p, f), evaluate, step, self._charge)

    def _node_item(self, cursor: LeafAt | NodeAt) -> Entry | None:
        """The entry at `cursor`: a leaf, or a node of the product."""
        if isinstance(cursor, LeafAt):
            p = cursor.p
            key = (self.cost[p], (p,))
            return Entry((key[0], 1, key[1]), cursor, Item(key, (Derivation(self.grammar.productions[p]),)))
        p, n, n_1, a, b = cursor
        kids = self._kids[p]
        first = self._node(kids[0], n_1).get(a)
        if first is None:
            return None
        if len(kids) == 1:
            if b > 0:
                return None
            rest_key, rest_der = (0.0, (), ()), ()
        else:
            rest = self._suffix(p, 1, n - 1 - n_1).get(b)
            if rest is None:
                return None
            rest_key, rest_der = rest.key, rest.derivations
        rank = (p, n_1) + rest_key[1] + first.key[1] + rest_key[2]
        self._charge(BYTES_PER_RANK_ENTRY * len(rank))
        d = Derivation(self.grammar.productions[p], first.derivations + rest_der)
        cost = round(self.cost[p] + first.key[0] + rest_key[0], ROUNDING)
        return Entry((cost, 1, rank), cursor, Item((cost, rank), (d,)))

    def _node_step(self, cursor: LeafAt | NodeAt) -> list[Entry]:
        if isinstance(cursor, LeafAt):
            return []
        out = []
        for nxt in (cursor._replace(a=cursor.a + 1), cursor._replace(b=cursor.b + 1)):
            entry = self._node_item(nxt)
            if entry is not None:
                out.append(entry)
        return out

    def _suffix(self, p: int, j: int, m: int):
        """The choices of the children `j, j+1, …` of `p` with `m` nodes, sorted by `(−ln P, sizes, ranks)`."""
        key = ("suffix", p, j, m)
        if key not in self._lists:
            kids = self._kids[p]
            if j == len(kids) - 1:
                self._lists[key] = LastChild(self._node(kids[j], m), m)
            else:
                self._reach(m)
                prods, firsts, bounds = [], [], []
                if m > len(kids) - 1 - j:
                    n_j = np.arange(1, m - (len(kids) - 1 - j) + 1)
                    prods.append(np.full(len(n_j), p))
                    firsts.append(n_j)
                    bounds.append(self.least.tables[kids[j], n_j] + self.least.suffix(p, j + 1)[m - n_j])
                self._lists[key] = self._lazy(
                    prods, firsts, bounds, m,
                    partial(_suffix_at, j, m),
                    self._suffix_item, self._suffix_step)
        return self._lists[key]

    def _suffix_item(self, cursor: SuffixAt) -> Entry | None:
        p, j, m, n_j, a, b = cursor
        kids = self._kids[p]
        first = self._node(kids[j], n_j).get(a)
        if first is None:
            return None
        rest = self._suffix(p, j + 1, m - n_j).get(b)
        if rest is None:
            return None
        cost = round(first.key[0] + rest.key[0], ROUNDING)
        key = (cost, (n_j,) + rest.key[1], first.key[1] + rest.key[2])
        self._charge(BYTES_PER_RANK_ENTRY * (len(key[1]) + len(key[2])))
        return Entry((cost, 1, key[1], key[2]), cursor, Item(key, first.derivations + rest.derivations))

    def _suffix_step(self, cursor: SuffixAt) -> list[Entry]:
        out = []
        for nxt in (cursor._replace(a=cursor.a + 1), cursor._replace(b=cursor.b + 1)):
            entry = self._suffix_item(nxt)
            if entry is not None:
                out.append(entry)
        return out

    def _charge(self, nbytes: int | None = None) -> None:
        """More memory lives (a candidate when `nbytes` is None): refused with the numbers once the
        lists exceed `max_memory`, or the wall clock passes `max_seconds`."""
        if nbytes is None:
            self.items += 1
            nbytes = BYTES_PER_ITEM
        self.bytes += nbytes
        if self.bytes > self.max_memory:
            raise Refused(
                f"the probability order's lists hold {self.items} candidates and their split tables (about "
                f"{self.bytes / 2**20:.0f} MiB, the limit max_memory={self.max_memory / 2**20:.0f} MiB) "
                f"at search size {self._L}: the stopping test did not close within memory (the mass beyond "
                f"size {self._closed} was {self._tail:.3g}); the search closes only where the base's size "
                f"law has a thin tail (II.49(b))"
            )
        if self._deadline is not None and self.items % CLOCK_EVERY == 0 and time.monotonic() > self._deadline:
            raise Refused(
                f"the probability order's search passed max_seconds={self.max_seconds:g} at search size "
                f"{self._L} with {self.items} candidates (about {self.bytes / 2**20:.0f} MiB): "
                f"the stopping test did not close in time (the mass beyond size {self._closed} was "
                f"{self._tail:.3g})"
            )

    # -- across sizes: the first k by II.49(b) -----------------------------------------------------

    def first(self, k: int) -> tuple[Derivation, ...]:
        """The first `k` derivations of the probability order, by II.49(b)'s test: the `k`-th probability, read
        from below, exceeds the floats' tail beyond the search size (with the `1e-13` margin; module doc). A grammar
        with fewer derivations gives them all. A search that is refused or interrupted keeps no list: the next call
        starts afresh, so raise `max_memory` or `max_seconds` and call again."""
        k = whole_number(k, "the number of derivations")
        if k == 0:
            return ()
        # lists are created on demand through nested calls (a list at size n reads lists at
        # smaller sizes); Python-to-Python calls cost no C stack, so the limit is only a guard,
        # raised for the search and put back after it
        limit = sys.getrecursionlimit()
        sys.setrecursionlimit(max(limit, RECURSION_LIMIT))
        try:
            return self._search(k)
        except BaseException:
            # a list left in the middle of a step has lost the successors of its last item
            self._lists, self.items, self.bytes = {}, 0, 0
            raise
        finally:
            sys.setrecursionlimit(limit)

    def _search(self, k: int) -> tuple[Derivation, ...]:
        """The search over sizes of `first`: the size bound doubles until the test closes."""
        s = self.grammar.start_index
        self._deadline = None if self.max_seconds is None else time.monotonic() + self.max_seconds
        L = min(4, self.max_size)
        self._closed, self._tail = 0, 1.0
        while True:
            self._L = L
            self.masses.extend(L)
            best = self._merge(s, L, k)
            self._closed, self._tail = L, self.mass_tail(L + 1)
            if len(best) == k:
                if self.least_probability(best) > self._tail:
                    return tuple(d for it in best for d in it.derivations)
            elif self._exhausted(L):
                return tuple(d for it in best for d in it.derivations)
            if self.max_size == L:
                raise Refused(
                    f"the probability order's stopping test did not close within max_size={self.max_size}: "
                    f"the mass beyond that size is {self._tail:.3g}"
                )
            L = min(2 * L, self.max_size)

    @staticmethod
    def least_probability(items: list[Item]) -> float:
        """A lower bound on the least probability among `items`, rounded outward: a key `−ln P` is a
        sum rounded to nine decimals once per production cost, once per node's sum and once per
        suffix of children — at most three roundings of `SLACK/2` a node — over costs read in floats,
        so `P ≥ exp(−key − nodes · KEY_ERROR)`, read one `nextafter` down (II.49(b))."""
        least = math.inf
        for it in items:
            nodes = sum(d.size for d in it.derivations)
            least = min(least, math.exp(-it.key[0] - nodes * KEY_ERROR))
        return float(np.nextafter(least, 0.0))

    def mass_tail(self, n: int) -> float:
        """`P(|τ| ≥ n)` from the start, the floats' tail (the tabulated sum plus the remainder beyond the
        horizon, with the `1e-13` margin of `counting.Tail`): the tail II.49(b)'s test reads."""
        return math.exp(self.remainder.log_beyond(self.grammar.start, whole_number(n, "a size"), True))

    def positions(self, index: int, count: int) -> tuple[Derivation, ...]:
        """The derivations at positions `index, …, index + count − 1`, by II.49(b)'s test at `k′ = index + count`."""
        index, count = whole_number(index, "index"), whole_number(count, "count")
        return self.first(index + count)[index:]

    def _merge(self, s: int, L: int, k: int) -> list[Item]:
        """The `k` best over sizes `≤ L`, merging each size's sorted list by `(−ln P, idx)`;
        `idx` orders by the size first and the rank within it (II.D24)."""
        heap = []
        for n in range(1, L + 1):
            it = self._node(s, n).get(0)
            if it is not None:
                heap.append(((it.key[0], n, it.key[1]), n, 0))
        heapq.heapify(heap)
        out: list[Item] = []
        while heap and len(out) < k:
            _, n, i = heapq.heappop(heap)
            out.append(self._node(s, n).get(i))
            nxt = self._node(s, n).get(i + 1)
            if nxt is not None:
                heapq.heappush(heap, ((nxt.key[0], n, nxt.key[1]), n, i + 1))
        return out

    def _exhausted(self, L: int) -> bool:
        """Whether every derivation has size `≤ L`: exactly, from the largest size when finite."""
        return self._largest is not None and self._largest <= L
