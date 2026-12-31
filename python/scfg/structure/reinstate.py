"""REINSTATE: undo a lossy change from a record holding the priced grammar it started from.

A product keeps only its first factor's shape in name, a constraint and a depth limit remove
derivations; each is undone from a record holding exactly what it set aside (VII.D2, VII.D22,
VII.38(e)). Here that record is the source priced grammar itself — its skeleton, shares and charge —
with, for each production of the changed grammar, the source production it was read from (None for a
fresh start or a pair production). `Reinstate(record)` returns the source skeleton; the
correspondence pairs each source production with the changed productions read from it (forgetting
the states or depths); at KEEP every row takes its recorded value (VII.D20: "the reinstated factor
takes its recorded shares", "the recorded rows of `G`"), so the round trip at KEEP returns the
original priced grammar exactly.

## Implements
The inverse rows of VII.D20 for a product (re-root at the first factor's start), a depth limit
(forget the depths) and a constraint (forget the states, unmask, delete the fresh start); VII.13(a),
VII.38(a),(e).

## Scope
At KEEP the recorded rows are handed back whatever shares the changed grammar carried since: the
record is read, not the changed rows (for a constraint VII.D20's forget row — the replicas' shares
summed — returns the same rows at the round trip). A reinstatement is undone by the change it undid,
applied again with the inputs the record holds.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any

import numpy as np

from ..errors import Refused
from ..grammar import Grammar
from ..priced import PricedGrammar
from .change import Skeleton, StructureChange, check_result_of


@dataclass(frozen=True, eq=False)
class SourceRecord:
    """The source priced grammar, the changed grammar's rules, and each changed production's origin.

    VII.D2's data is what the change removed or set aside with its rows (VII.D22). This record
    holds the whole source priced grammar instead: the removed productions and rows are read from it,
    and holding it whole is the plainest exact form (the source's own rows are the recorded rows a
    product's and a depth limit's inverse hand back at KEEP)."""

    source: PricedGrammar | None
    rules: tuple[str, ...]
    origin: tuple[int | None, ...]
    produced: Grammar = field(repr=False)  # the changed grammar, the one the inverse applies to
    change: StructureChange | None = field(default=None, repr=False)  # the change itself, which undoes its own undo


@dataclass(frozen=True, eq=False)
class Reinstate(StructureChange):
    """Return to the recorded source priced grammar (see the module doc)."""

    # VII.D23: the inverse of a product and of the grow and full depth limits
    recorded = (
        "PricedGrammars.Skeleton.productRecorded",
        "PricedGrammars.Skeleton.depthRecorded",
        "PricedGrammars.Skeleton.fullRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    record: SourceRecord

    def skeleton(self, grammar: Grammar) -> Skeleton:
        rec = self.record
        check_result_of(self, grammar, rec.produced)
        g = rec.source.grammar
        replicas: list[list[int]] = [[] for _ in g.productions]
        for k, o in enumerate(rec.origin):
            if o is not None:
                replicas[o].append(k)
        return Skeleton(g, None, tuple(tuple(r) for r in replicas))

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        return self.record.source.shares.array

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        return self.record.source.charge.array

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The logarithms of the source's charge."""
        return self.record.source.resolved_charge.absolute_logs

    def inverse(self, record: Any) -> StructureChange:
        """The change that was undone, applied again."""
        if self.record.change is None:
            raise Refused("Reinstate: the record does not hold the change it undid: apply that change again")
        return self.record.change
