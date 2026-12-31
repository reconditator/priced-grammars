"""ENUMERATION SWEEP: the derivations in order, by position, with the surface of the sweeps.

The deterministic sibling of `Sweep` and `Laps`: its "draws" are the derivations of the grammar at
positions `start, start + 1, …` of an order (II.D24, II.49), not random ones, so nothing repeats and nothing
is estimated. `order="canonical"` is the order of II.D24 (by size, then canonically within a size; the
skeleton alone is read); `order="probability"` is the law's most-probable-first order of II.49 (ties by the
canonical index; the first `k` pass II.49(b)'s stopping test, checked against the floats' tail with a `1e-13`
margin, not a certificate), read from a `PricedGrammar`, or a `Grammar` priced at `base` (default
the unit base). `draw(count, offset)` reads positions `start + offset …` (random access); the cursor advances
only when no offset is given. A sweep at `start = k` yields what another's `draw(…, offset=k)` yields.

A grammar with finitely many derivations (no cyclic component reachable from the start) has `total()` of them,
counted rule by rule without listing a size; a position past the last is refused with that count. This is the sweep to
use on an acyclic grammar, where the repeat budget cannot be met by sampling (the lap sweep's floor, V.D25).

## Implements
II.D24, II.48, II.49 (the orders), through `scfg.enumerate`, `Canonical`, `ProbabilityOrder`.

## Scope
The probability order is a best-first search (its stopping test checked against the floats' tail with a `1e-13`
margin; an a-priori bound on the tail is not implemented) whose memory and time are bounded by `max_memory`
and `max_seconds` (refused with the numbers past them); the first `k` derivations are searched afresh when a
read reaches beyond those held. The canonical order reads the counts of every size up to that of the derivation
asked for, exact integers whose work grows as the square of the size: seconds at some thousands of nodes, a
minute or two at the default limit `max_size` of 2^14, past which a position is refused with the numbers. No
pricing is edited: the law is read, never changed.
"""

from __future__ import annotations

from bisect import bisect_right
from collections.abc import Iterator
from typing import Any

from ..bases import Base
from ..derivation import Derivation
from ..enumeration import Canonical, ProbabilityOrder
from ..enumeration.kbest import MAX_SIZE
from ..errors import InvalidArgument, Refused
from ..moves.inputs import read_grammar
from ..priced import PricedGrammar, priced_of
from ..sample import whole_number
from .finite import Total, is_finite, least_size, shown
from .inputs import base_pricing

__all__ = ["EnumerationSweep"]


class EnumerationSweep:
    """`EnumerationSweep(source, order="canonical", start=0, base=None, **limits)`.

    `source` is a `Grammar` or a `PricedGrammar` (or a record carrying a pricing). `order` is `"canonical"`
    (the skeleton alone) or `"probability"` (the law of `source`, priced at `base` when `source` is a bare
    grammar). `start` is the position of the first derivation yielded. `limits` (`max_memory`, `max_seconds`,
    `max_size`) pass through to `ProbabilityOrder`; the canonical order takes `max_size` alone, the most nodes of a
    derivation it lists (default 2^14).
    """

    def __init__(self, source: Any, order: str = "canonical", start: int = 0, base: Base | None = None,
                 **limits: Any):
        if order not in ("canonical", "probability"):
            raise InvalidArgument(f"EnumerationSweep: order is 'canonical' or 'probability', got {order!r}")
        self.start = whole_number(start, "start")
        self.order = order
        if order == "canonical":
            self.max_size = whole_number(limits.pop("max_size", MAX_SIZE), "max_size", least=1)
            if limits or base is not None:
                raise InvalidArgument("EnumerationSweep: the canonical order reads the skeleton alone; "
                                      "base and limits belong to order='probability' (max_size to both)")
            src = priced_of(source)
            grammar = src.grammar if isinstance(src, PricedGrammar) else read_grammar(src)
            self._canonical = Canonical(grammar)
            self._up_to = [0]  # the number of derivations of at most n nodes, for the sizes n read so far
            self._search: ProbabilityOrder | None = None
            self.grammar = grammar
        else:
            priced = base_pricing(source, base)
            self._search = ProbabilityOrder(priced, **limits)
            self.grammar = priced.grammar
        self._held: tuple[Derivation, ...] = ()  # the probability order's prefix found so far
        self._cursor = 0
        self._total = Total(self.grammar) if is_finite(self.grammar) else None

    # -- the order ------------------------------------------------------------------------------

    def total(self) -> int | None:
        """The number of derivations from the start: an int when finite, `None` when infinite. A number of more than
        100,000 digits is refused (`Refused`, with its power of ten)."""
        return None if self._total is None else self._total.exact()

    def _canonical_at(self, position: int) -> Derivation:
        """The derivation at `position` of the canonical order: its size from the counts, then its place there."""
        up_to = self._up_to
        if len(up_to) == 1 and (least := least_size(self.grammar)) > self.max_size:
            draw = "Laps, which reads no size" if self._total is None else "PricedGrammar.sample, which may repeat"
            raise Refused(f"EnumerationSweep: the smallest derivation has {shown(least)} nodes, more than "
                          f"max_size={self.max_size}: raise max_size (the work grows as the square of the size), or "
                          f"draw with {draw}")
        while up_to[-1] <= position:
            n = len(up_to)
            if n > self.max_size:
                raise Refused(f"EnumerationSweep: position {shown(position)} is a derivation of more than "
                              f"max_size={self.max_size} nodes ({shown(up_to[-1])} derivations have at most that "
                              "many): raise max_size (the work grows as the square of the size)")
            up_to.append(up_to[-1] + self._canonical.count(n))
        n = bisect_right(up_to, position)
        return self._canonical.unrank(n, position - up_to[n - 1])

    @property
    def position(self) -> int:
        """The cursor: the offset (from `start`) of the next derivation `draw(count)` yields."""
        return self._cursor

    # -- the caller's surface -------------------------------------------------------------------

    def draw(self, count: int, offset: int | None = None) -> tuple[Derivation, ...]:
        """The derivations at positions `start + offset … start + offset + count − 1` (offset default: the
        cursor, which then advances by `count`; with `offset` given the cursor is untouched)."""
        count = whole_number(count, "count")
        moves = offset is None
        offset = self._cursor if moves else whole_number(offset, "offset")
        first = self.start + offset
        last = first + count
        if count == 0:
            return ()
        if self._total is not None and not self._total.reaches(last):
            raise InvalidArgument(f"EnumerationSweep: positions {shown(first)}..{shown(last - 1)} are past the end: the "
                                  f"grammar has {self._total} derivations, and positions start at 0")
        if self._search is None:
            got = tuple(self._canonical_at(i) for i in range(first, last))
        else:
            if len(self._held) < last:
                self._held = self._search.first(max(last, 2 * len(self._held)))
            if len(self._held) < last:
                raise InvalidArgument(f"EnumerationSweep: the probability order is exhausted at "
                                      f"{len(self._held)} derivations; positions {first}..{last - 1} were asked")
            got = self._held[first:last]
        if moves:
            self._cursor += count
        return got

    def draws(self) -> Iterator[tuple[int, Derivation]]:
        """`(position, derivation)` pairs from the cursor on (each advances the cursor), endless when the
        grammar is infinite, else up to the last derivation."""
        while self._total is None or self._total.reaches(self.start + self._cursor + 1):
            position = self.start + self._cursor
            (d,) = self.draw(1)
            yield position, d

    def __repr__(self) -> str:
        total = "infinitely many derivations" if self._total is None else f"{self._total} derivations"
        return (f"<EnumerationSweep {self.order} order, start {shown(self.start)}, cursor {shown(self._cursor)}, "
                f"{total}>")
