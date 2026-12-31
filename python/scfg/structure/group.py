"""GROUP (VII.D17): gather some productions of a rule under a fresh rule.

`Group(rule, members)` takes a rule `R` and a set `K` of at least two of its production indices. A
fresh rule `X` (named `R_g`, primed if taken) receives copies of the members of `K` (bodies,
references and data unchanged; a member referencing `R` still references `R`); at `R` the members are
replaced by one production `R → ⟨X⟩`, standing where the first member stood, with one reference, no
tokens, zero cost and no label (one step under the step charge). Never refused (VII.32(a)): every
node applying a member becomes a node applying `R → ⟨X⟩` over a node applying its copy.

Shares (VII.D20). KEEP: the members move to `X` with their shares, rescaled to `|K|`; `R → ⟨X⟩` takes
their total; `R`'s row rescaled. LAW: the law of `G` carried along the bijection — `P(K|R)` on
`R → ⟨X⟩`, `P(x|R)/P(K|R)` at `X`, the rows of `G` elsewhere (VII.32(b)) — read through the inverse
chart. At equal shares the law moves (VII.32(b)'s witness: `R → a | b | c` at the unit charge,
grouping `{a, b}`, gives `(1/6, 1/6, 2/3)`; the share vector `(8/5, 2/5)` at `R` carries it).

The record is the key of `R → ⟨X⟩` and the members' charges: the inverse inlines `X` there (VII.32(d), `Inline`);
at KEEP the round trip returns the priced grammar (VII.37(a)), and `G` itself when the members are consecutive.

The tree map (VII.32(a)): `Change.forward` sends each node applying a member to a node applying
`R → ⟨X⟩` over the member's copy, `Change.back` is its inverse. The altered rules are `R` and `X`
(VII.35(d), locality: group).

## Implements
VII.D17, VII.32 (G75: (a) never refused, one node added per use of a grouped production; (b) the
carried law and its witness; (d) the inverse), the group row of VII.D20, VII.37(a),(b).

## Scope
Under a fixed positive charge `R → ⟨X⟩` is new and takes its value from `new_charge` (else
refused); the members carry theirs. Left factoring (moving shared references to `R → ⟨X⟩`) is a further word, not this change.
Under a component-supplied family a new base is solved (VII.D3(b), `change.py`); VII.32(c)'s reference
instance is tested in `tests/test_diversity.py`.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, replace
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..derivation import Derivation
from ..errors import InvalidArgument
from ..grammar import Grammar, ProductionKey, Ref
from ..priced import PricedGrammar
from .change import (
    Change,
    Skeleton,
    StructureChange,
    fresh_name,
    node_of,
    positions,
    production_entry,
    relabel_back,
    relabel_forward,
)
from .inline import Inline


@dataclass(frozen=True)
class GroupRecord:
    """The key of `R → ⟨X⟩` and the fresh rule's name: what the inlining back needs (VII.D2's data); beyond it the
    members' own charges, which a fixed charge has no family to recompute from."""

    entry: ProductionKey
    fresh: str
    charges: tuple[float, ...] | None = None
    log_charges: tuple[float, ...] | None = None


@dataclass(frozen=True)
class Group(StructureChange):
    """Group the productions `members` (indices) of `rule` under a fresh rule (VII.D17)."""

    # VII.D23: the grouping
    recorded = (
        "PricedGrammars.Skeleton.Grouping.groupRecorded",
    )

    rule: str
    members: tuple[int, ...]

    def __init__(self, rule: str, members: Iterable[int]):
        set_frozen(self, rule=rule, members=tuple(sorted(set(positions(members, "Group: the members")))))

    def skeleton(self, grammar: Grammar) -> Skeleton:
        R, K = self.rule, self.members
        out = grammar.rule(R)
        if len(K) < 2 or not all(i < len(out) for i in K):
            raise InvalidArgument(f"{self.describe()}: {list(K)} is not a set of at least two of "
                                  f"{R!r}'s {len(out)} productions")
        X = fresh_name(f"{R}_g", lambda n: n in grammar.rule_positions)
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for S in grammar.rules:
            rules[S] = []
            for q in grammar.rule(S):
                if S == R and q.index in K:
                    if q.index == K[0]:
                        rules[S].append(([Ref(X)], {"cost": 0.0, "label": None}))
                        correspondence.append(())
                    continue
                rules[S].append(production_entry(q.body, q))
                correspondence.append((grammar.production_positions[q.key],))
        rules[X] = [production_entry(out[i].body, out[i]) for i in K]
        correspondence += [(grammar.production_positions[(R, i)],) for i in K]
        record = GroupRecord((R, K[0]), X)  # R → ⟨X⟩ stands where the first member stood
        return Skeleton(Grammar(rules, start=grammar.start), record, tuple(correspondence))

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Members at `X` with their shares (the framework rescales `X`'s row to `|K|`); `R → ⟨X⟩`
        takes their total."""
        m = old.shares.array
        total = float(sum(m[old.grammar.production_positions[(self.rule, i)]] for i in self.members))
        return np.array([m[o[0]] if o else total for o in skeleton.correspondence])

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`P(K|R)` on `R → ⟨X⟩`, `P(x|R)/P(K|R)` at `X`, the rows of `G` elsewhere (VII.32(b))."""
        g, log_P, X = old.grammar, old.probabilities.log, skeleton.record.fresh
        total = np.logaddexp.reduce([log_P[g.production_positions[(self.rule, i)]] for i in self.members])
        return np.array([total if not o else log_P[o[0]] - total * (q.rule == X)
                         for q, o in zip(skeleton.grammar.productions, skeleton.correspondence)])

    def priced_record(self, record: GroupRecord, old: PricedGrammar) -> GroupRecord:
        at = [old.grammar.production_positions[(self.rule, i)] for i in self.members]
        return replace(record, charges=tuple(old.charge.array[at].tolist()),
                       log_charges=tuple(old.resolved_charge.absolute_logs[at].tolist()))

    def inverse(self, record: GroupRecord) -> Inline:
        return Inline(record.entry, 0, record.charges, record.log_charges)

    def altered(self, record: GroupRecord) -> frozenset[str]:
        """The grouped rule `R` (VII.35(d), locality: group)."""
        return frozenset({self.rule})

    def forward_map(self, result: Change, derivation: Derivation, **options: Any) -> Derivation:
        """The tree map of VII.32(a): a node applying a member `x ∈ K` becomes a node applying
        `R → ⟨X⟩` whose one child applies the copy of `x`; one node added per use of a grouped production."""
        rec, new = result.record, result.priced.grammar
        entry = new.production(*rec.entry)
        copy = {self.members[j]: new.production(rec.fresh, j) for j in range(len(self.members))}
        what = f"{self.describe()}: forward"

        def special(node: Derivation, rule: str, go: Any) -> Derivation | None:
            key = node.production.key
            if key[0] != self.rule or key[1] not in copy or rule != self.rule:
                return None
            x = copy[key[1]]
            return node_of(entry, [node_of(x, [go(c, r) for c, r in zip(node.children, x.refs)], what)], what)

        return relabel_forward(result, derivation, special=special)

    def back_map(self, result: Change, derivation: Derivation) -> Derivation:
        """The inverse tree map: `R → ⟨X⟩` over a copy becomes one node applying the member."""
        rec, old = result.record, result.applied_to().grammar
        what = f"{self.describe()}: back"

        def special(node: Derivation, go: Any) -> Derivation | None:
            if node.production.key != rec.entry:
                return None
            (x,) = node.children
            member = result.correspondence[x.production.key][0]
            return node_of(old.production(*member), [go(c) for c in x.children], what)

        return relabel_back(result, derivation, special=special)
