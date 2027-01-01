"""The primitive skeleton operations ADD, GRAFT and RE-ROOT, and a word of primitives (VII.D2).

A structure change is a finite word in six primitive skeleton operations followed by preconditioning
once and the gate once, on the result (VII.D2): ADD (one production at an existing rule, body and data
supplied), MASK (a kept set of productions; inside a word it may empty a rule, which preconditioning then
prunes), GRAFT (fresh rules with their productions, referencing each other and the old rules, referenced
by nothing old), DUPLICATE, MERGE and RE-ROOT (another rule becomes the start). The intermediates of a
word are ungated; renaming is not an operation; redirecting a reference is ADD then MASK; deleting a rule
is MASK then preconditioning. DUPLICATE and MERGE are the named changes `Duplicate` and `Merge`.

`Word(steps)` applies `Add`, `Graft`, `Reroot` and `Mask` steps to an ungated copy of the skeleton, then
preconditions and gates once. `Add(...)`, `Graft(...)` and `Reroot(...)` applied on their own are the
one-step words. A step reads the rules as they stand at that point of the word: a `Mask` step's keys
name the productions there.

*Production correspondence* (VII.D16): under ADD every old production with itself, an added copy of a
production's body (same rule, same body, same data) with that production, any other added production
with nothing; under GRAFT every old production with itself, the grafted ones with nothing; under MASK a
kept production with itself; under RE-ROOT every surviving production with itself; a word composes its
steps'. So the emphasis of a word (`Change.emphasis`) is zero at every pair under a data charge
(VII.28(a)).

*The record and the undo.* The record holds each step's own (the added keys; the masked productions with
their places, bodies and data; the grafted rule names; the old start), the rules the final
preconditioning pruned with their productions, and the rule order of `G`. The inverse is the word of
the steps' inverses in reverse order — a mask for an ADD, the ADDs back at their places for a MASK, the
mask of the grafted rules' productions for a GRAFT (preconditioning then prunes them), RE-ROOT back —
after a GRAFT of the pruned rules, the rules then put back in `G`'s order: it returns `G` itself
(VII.D2's undo principle; VII.38). At KEEP the inverse hands every production of `G` its recorded
share, so the round trip returns the priced grammar.

*Shares* (VII.D20). KEEP: a production keeps the share of the production it corresponds to; a new
production enters at one; every row rescaled to its count. LAW: none (an ADD or a GRAFT adds derivations
the old law gives probability zero; VII.35(c)). *Charge*: by the family on the result (VII.D3); under a
fixed positive charge a new production takes its value from `new_charge`.

The altered rules (VII.D23) are the rules of `G` at which an ADD or a MASK acted.

## Implements
VII.D2 (the primitives, the word, preconditioning and the gate once), VII.D16 (the primitives'
correspondences), VII.D23 (record, inverse, altered rules), VII.28(a) (the data-charge emphasis of a
word vanishes).

## Scope
A word's steps are ADD, MASK, GRAFT and RE-ROOT; DUPLICATE and MERGE are applied as their named changes
(`Duplicate`, `Merge`), which are words of their own. RE-ROOT at the result's own start is the identity.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field, replace
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..errors import InvalidArgument, WrongType
from ..grammar import Grammar, ProductionKey, Ref
from ..priced import PricedGrammar
from ..sample import whole_number
from .change import Skeleton, StructureChange, along, check_result_of
from .mask import Mask, Restrict

# -- the ungated skeleton a word acts on ----------------------------------------------------------------


@dataclass
class Entry:
    """One production of the ungated skeleton: its body, data, the old positions it comes from (VII.D16)
    and, for a production an inverse puts back, the key it had in the grammar the word undoes."""

    body: list[Any]
    cost: float = 0.0
    label: str | None = None
    origins: tuple[int, ...] = ()
    tag: ProductionKey | None = None

    def same_content(self, other: "Entry") -> bool:
        """Whether two entries agree in body, cost and label."""
        return self.body == other.body and self.cost == other.cost and self.label == other.label


@dataclass
class Raw:
    """The ungated skeleton: rules in order, each a list of entries, and the start."""

    rules: dict[str, list[Entry]]
    start: str

    @classmethod
    def of(cls, grammar: Grammar) -> "Raw":
        """The ungated skeleton of a grammar, every entry with its position there."""
        return cls({R: [Entry(list(p.body), p.cost, p.label, (grammar.production_positions[p.key],))
                        for p in grammar.rule(R)] for R in grammar.rules}, grammar.start)

    def rule(self, name: str, who: str) -> list[Entry]:
        """The entries of a rule; refused, in the name of `who`, when there is no such rule at this point."""
        if name not in self.rules:
            raise InvalidArgument(f"{who}: no rule {name!r} at this point of the word")
        return self.rules[name]


def _body(body: Iterable[Any]) -> list[Any]:
    """A body: a list of tokens (strings) and references (`Ref`); a bare `Ref` or `("ref", name)` is not guessed."""
    if isinstance(body, (str, bytes, Ref)) or not isinstance(body, Iterable):
        raise WrongType(f"a body is a list of tokens (str) and references (Ref), e.g. [Ref('expr'), '+'], got {body!r}")
    out = list(body)
    for s in out:
        if not isinstance(s, (str, Ref)):
            raise InvalidArgument(f"a body holds tokens (str) and references (Ref), got {s!r}")
    return out


# -- the primitives ------------------------------------------------------------------------------------


class Primitive:
    """A primitive step (VII.D2), mixed into `StructureChange`; applied alone it is the one-step `Word`. A step
    implements `act(raw)` (apply it to the ungated skeleton, return its own record) and `undo(piece)` (the
    steps that undo it, read from that record)."""

    def skeleton(self, grammar: Grammar) -> Skeleton:
        """The skeleton of the one-step word."""
        return Word((self,)).skeleton(grammar)

    def inverse(self, record: Any) -> "Word":
        """The word that undoes the step, read from its record."""
        return Word((self,)).inverse(record)

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The KEEP shares of the one-step word."""
        return Word((self,)).keep(old, skeleton)

    def priced_record(self, record: Any, old: PricedGrammar) -> Any:
        """The one-step word's record with the old pricing's data."""
        return Word((self,)).priced_record(record, old)

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """A fixed charge carried along the one-step word."""
        return Word((self,)).fixed_charge(old, skeleton)

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Its logarithms, carried along the one-step word."""
        return Word((self,)).fixed_log_charge(old, skeleton)

    def altered(self, record: Any) -> frozenset[str]:
        """The rules the one-step word altered."""
        return Word((self,)).altered(record)


@dataclass(frozen=True, eq=False)
class Add(Primitive, StructureChange):
    """ADD (VII.D2): one production at the existing rule `rule`, its body and data supplied; at index `at`
    of the rule's list (default: last). Undone by the mask of the added production."""

    # VII.D23: ADD is the unmask's step (ChangeRecord.unmask with ProdCorrespondence.add)
    recorded = (
        "PricedGrammars.ChangeRecord.unmaskRecorded",
        "PricedGrammars.ProdCorrespondence.add",
    )
    no_law = "an ADD adds derivations the old law gives probability zero (VII.35(c))"

    rule: str
    body: tuple[Any, ...]
    cost: float = 0.0
    label: str | None = None
    at: int | None = None
    tag: ProductionKey | None = None

    def __init__(self, rule: str, body: Iterable[Any], cost: float = 0.0, label: str | None = None,
                 at: int | None = None, tag: ProductionKey | None = None):
        set_frozen(self,
                   rule=str(rule),
                   body=tuple(_body(body)),
                   cost=float(cost),
                   label=label,
                   at=None if at is None else whole_number(at, "Add: the index"),
                   tag=tag)
        if not self.cost >= 0:
            raise InvalidArgument("Add: the cost is at least zero")

    def act(self, raw: Raw) -> ProductionKey:
        """Insert the production; its key in the ungated skeleton is the record."""
        row = raw.rule(self.rule, self.describe())
        entry = Entry(list(self.body), self.cost, self.label, (), self.tag)
        twin = next((e for e in row if e.same_content(entry) and len(e.origins) == 1), None)
        if twin is not None and self.tag is None:  # an added copy of a production's body (VII.D16)
            entry.origins = twin.origins
        index = len(row) if self.at is None else self.at
        if not 0 <= index <= len(row):
            raise InvalidArgument(f"{self.describe()}: index {index} is outside {self.rule!r}'s {len(row)} productions")
        row.insert(index, entry)
        return (self.rule, index)

    def undo(self, piece: ProductionKey) -> list[StructureChange]:
        """The mask of the added production."""
        return [Mask([piece])]

    def describe(self) -> str:
        """The step's name for messages, with the rule."""
        return f"Add({self.rule})"


@dataclass(frozen=True, eq=False)
class Graft(Primitive, StructureChange):
    """GRAFT (VII.D2): fresh rules with their productions (`{name: [body or (body, {"cost", "label"}), ...]}`),
    referencing each other and the old rules, referenced by nothing old. Applied alone, the fresh rules
    are unreached and preconditioning prunes them: a graft is a step of a word (with an ADD or a RE-ROOT
    that reaches it). Undone by masking the grafted rules' productions."""

    # VII.D23: GRAFT is the unmask-with-orphans' step (ChangeRecord.reinstateRules, ProdCorrespondence.graft)
    recorded = (
        "PricedGrammars.MaskOrphanRecord.unmaskOrphansRecorded",
        "PricedGrammars.ProdCorrespondence.graft",
    )
    no_law = "a GRAFT adds derivations the old law gives probability zero (VII.35(c))"

    rules: tuple[tuple[str, tuple[Entry, ...]], ...]

    def __init__(self, rules: Mapping[str, Iterable[Any]]):
        out = []
        for name, alts in rules.items():
            entries = []
            for alt in alts:
                if isinstance(alt, Entry):
                    entries.append(alt)
                    continue
                if isinstance(alt, tuple) and len(alt) == 2 and isinstance(alt[1], Mapping):
                    body, data = alt
                else:
                    body, data = alt, {}
                entries.append(Entry(_body(body), float(data.get("cost", 0.0)), data.get("label")))
            out.append((str(name), tuple(entries)))
        set_frozen(self, rules=tuple(out))

    def act(self, raw: Raw) -> tuple[str, ...]:
        """Append the fresh rules; their names are the record."""
        for name, entries in self.rules:
            if name in raw.rules:
                raise InvalidArgument(f"{self.describe()}: {name!r} is not fresh")
            raw.rules[name] = [Entry(list(e.body), e.cost, e.label, (), e.tag) for e in entries]
        return tuple(name for name, _ in self.rules)

    def undo(self, piece: tuple[str, ...]) -> list[StructureChange]:
        """The removal of the grafted rules."""
        return [_Ungraft(piece)]

    def describe(self) -> str:
        """The step's name for messages, with the fresh rules."""
        return f"Graft({', '.join(name for name, _ in self.rules)})"


@dataclass(frozen=True, eq=False)
class _Ungraft:
    """The inverse of a GRAFT inside a word: the grafted rules deleted with their productions (VII.D2:
    deleting a rule is MASK then preconditioning; at this point of the inverse nothing references them)."""

    names: tuple[str, ...]

    def act(self, raw: Raw) -> tuple[tuple[str, tuple[Entry, ...]], ...]:
        removed = []
        for name in self.names:
            removed.append((name, tuple(raw.rule(name, "Graft's inverse"))))
            del raw.rules[name]
        return tuple(removed)

    def describe(self) -> str:
        return f"Ungraft({', '.join(self.names)})"


@dataclass(frozen=True, eq=False)
class Reroot(Primitive, StructureChange):
    """RE-ROOT (VII.D2): the rule `rule` becomes the start; preconditioning then prunes what it does not
    reach (recorded, so the inverse puts it back). Undone by re-rooting at the old start."""

    # VII.D23: RE-ROOT is a step of the union's word and of the product's inverse; its correspondence is
    # the identity and the preconditioning it entails is ProdCorrespondence.precondition
    recorded = (
        "PricedGrammars.Skeleton.unionRecorded",
        "PricedGrammars.Skeleton.productRecorded",
        "PricedGrammars.ProdCorrespondence.precondition",
    )

    rule: str

    def act(self, raw: Raw) -> str:
        """Move the start to `rule`; the old start is the record."""
        raw.rule(self.rule, self.describe())
        old, raw.start = raw.start, self.rule
        return old

    def undo(self, piece: str) -> list[StructureChange]:
        """The re-root at the old start."""
        return [Reroot(piece)]

    def describe(self) -> str:
        """The step's name for messages, with the new start."""
        return f"Reroot({self.rule})"


def _mask_act(step: Mask, raw: Raw) -> tuple[tuple[str, int, Entry], ...]:
    """MASK inside a word: the named productions removed (a rule may be emptied); the removed entries with
    their places, in increasing order per rule."""
    removed = []
    for rule, i in sorted(set(step.productions), key=lambda k: (k[0], -k[1])):
        row = raw.rule(rule, "Mask")
        if not 0 <= i < len(row):
            raise InvalidArgument(f"Mask: {rule!r} has no production {i} at this point of the word")
        removed.append((rule, i, row.pop(i)))
    return tuple(sorted(removed, key=lambda r: (r[0], r[1])))


# -- the word -------------------------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class WordRecord:
    """Each step's own record; the rules the final preconditioning pruned, with their entries; the rule
    order and start of `G`; the keys of `G`'s productions by position and the result's correspondence
    (so an inverse reads every production back to its key in `G`); and, from the priced grammar, the
    shares and fixed charges of `G` by key (what KEEP and a fixed charge read back on the inverse)."""

    pieces: tuple[Any, ...]
    pruned: tuple[tuple[str, tuple[Entry, ...]], ...]
    rules: tuple[str, ...]
    start: str
    keys: tuple[ProductionKey, ...]
    correspondence: tuple[tuple[int, ...], ...]
    produced: Grammar = field(repr=False)  # the grammar the word made, the one its inverse applies to
    shares: Mapping[ProductionKey, float] = field(default_factory=dict)
    charges: Mapping[ProductionKey, float] = field(default_factory=dict)
    log_charges: Mapping[ProductionKey, float] = field(default_factory=dict)

    def __repr__(self) -> str:
        return (f"<WordRecord of {len(self.pieces)} step{'s' * (len(self.pieces) != 1)}: a grammar of {len(self.rules)} rules "
                f"and {len(self.keys)} productions changed, {len(self.pruned)} rules pruned>")

    def tag(self, entry: Entry) -> ProductionKey | None:
        """The key in `G` of an entry the word removed or pruned (None for one the word added)."""
        return self.keys[entry.origins[0]] if len(entry.origins) == 1 else None


def _tagged(entry: Entry, record: WordRecord) -> Entry:
    return Entry(list(entry.body), entry.cost, entry.label, (), record.tag(entry))


@dataclass(frozen=True, eq=False)
class Word(StructureChange):
    """A word of primitive steps (`Add`, `Graft`, `Reroot`, `Mask`), preconditioned and gated once on the
    result (VII.D2). `order` puts the result's rules in a given order (the inverse's: `G`'s). `restores`
    is the record of the word an inverse undoes: KEEP and a fixed charge then read its recorded shares
    and charges."""

    # VII.D23: a word that one gate guards is one recorded change; its correspondence composes the steps'
    recorded = (
        "PricedGrammars.ProdCorrespondence.comp",
    )
    no_law = "a word of ADD and GRAFT steps adds derivations the old law gives probability zero (VII.35(c))"

    steps: tuple[Any, ...]
    order: tuple[str, ...] | None = None
    restores: WordRecord | None = None

    def __init__(self, steps: Iterable[Any], order: Iterable[str] | None = None, restores: WordRecord | None = None):
        steps = tuple(steps)
        for s in steps:
            if not isinstance(s, (Primitive, Mask, _Ungraft)) or isinstance(s, (Word, Restrict)):
                hint = ("; a restriction deletes the rules it leaves unproductive, which no one step does: apply it on "
                        "its own" if isinstance(s, Restrict) else "")
                raise InvalidArgument(f"Word: a step is Add, Graft, Reroot or Mask, got {type(s).__name__}{hint}")
        set_frozen(self, steps=steps, order=None if order is None else tuple(order), restores=restores)

    def skeleton(self, grammar: Grammar) -> Skeleton:
        if self.restores is not None:
            check_result_of(self, grammar, self.restores.produced)
        raw = Raw.of(grammar)
        pieces = tuple(_mask_act(step, raw) if isinstance(step, Mask) else step.act(raw) for step in self.steps)
        names = list(raw.rules)
        if self.order is not None:
            names = [R for R in self.order if R in raw.rules] + [R for R in names if R not in self.order]
        rules = {R: [(e.body, {"cost": e.cost, "label": e.label}) for e in raw.rules[R]] for R in names}
        new = Grammar(rules, start=raw.start)
        pruned = tuple((R, tuple(raw.rules[R])) for R in names if R not in new.rule_positions)
        entries = [e for R in new.rules for e in raw.rules[R]]
        correspondence = tuple(e.origins for e in entries)
        record = WordRecord(pieces, pruned, grammar.rules, grammar.start,
                            tuple(q.key for q in grammar.productions), correspondence, new)
        return Skeleton(new, (record, tuple(e.tag for e in entries)), correspondence)

    def priced_record(self, record: Any, old: PricedGrammar) -> WordRecord:
        rec, _ = record
        keys = [q.key for q in old.grammar.productions]
        return replace(rec, shares=dict(zip(keys, old.shares.array.tolist())),
                       charges=dict(zip(keys, old.charge.array.tolist())),
                       log_charges=dict(zip(keys, old.resolved_charge.absolute_logs.tolist())))

    def _restored(self, skeleton: Skeleton, values: Mapping[ProductionKey, float]) -> np.ndarray:
        """Each production's value in `values` (the undone grammar's, by key): an entry put back by its
        tag, a survivor through its origin in the input and that one's origin in the undone grammar."""
        rec = self.restores
        _, tags = skeleton.record
        out = np.full(len(skeleton.grammar.productions), np.nan)
        for k, origins in enumerate(skeleton.correspondence):
            key = tags[k]
            if key is None and len(origins) == 1 and len(rec.correspondence[origins[0]]) == 1:
                key = rec.keys[rec.correspondence[origins[0]][0]]
            if key is not None and key in values:
                out[k] = values[key]
        return out

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Carried along the correspondence, a new production at one (VII.D20's default); on an inverse,
        every production of the grammar undone at its recorded share."""
        m = along(skeleton, old.shares.array, new_value=1.0)
        m[np.isnan(m)] = 1.0
        if self.restores is not None and self.restores.shares:
            recorded = self._restored(skeleton, self.restores.shares)
            m = np.where(np.isnan(recorded), m, recorded)
        return m

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        gamma = along(skeleton, old.charge.array, new_value=np.nan)
        if self.restores is not None and self.restores.charges:
            recorded = self._restored(skeleton, self.restores.charges)
            gamma = np.where(np.isnan(recorded), gamma, recorded)
        return gamma

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The logarithms of `fixed_charge`, carried and restored alike."""
        logs = super().fixed_log_charge(old, skeleton)
        if self.restores is not None and self.restores.log_charges:
            recorded = self._restored(skeleton, self.restores.log_charges)
            logs = np.where(np.isnan(recorded), logs, recorded)
        return logs

    def inverse(self, record: WordRecord) -> "Word":
        """The steps' inverses in reverse order, after a GRAFT of the pruned rules, in `G`'s rule order;
        every entry put back tagged with its key in `G`."""
        steps: list[Any] = []
        if record.pruned:
            steps.append(Graft({R: [_tagged(e, record) for e in entries] for R, entries in record.pruned}))
        for step, piece in reversed(list(zip(self.steps, record.pieces))):
            if isinstance(step, Mask):
                steps += [Add(rule, e.body, e.cost, e.label, at=i, tag=record.tag(e)) for rule, i, e in piece]
            elif isinstance(step, _Ungraft):
                steps.append(Graft({R: [_tagged(e, record) for e in entries] for R, entries in piece}))
            else:
                steps += step.undo(piece)
        return Word(tuple(steps), record.rules, record)

    def altered(self, record: WordRecord) -> frozenset[str]:
        """The rules of `G` at which an ADD or a MASK acted."""
        out: set[str] = set()
        for step, piece in zip(self.steps, record.pieces):
            if isinstance(step, Add):
                out.add(step.rule)
            elif isinstance(step, Mask):
                out |= {rule for rule, _, _ in piece}
        return frozenset(R for R in out if R in record.rules)

    def describe(self) -> str:
        """The names of the word's steps, in order."""
        return "Word(" + ", ".join(getattr(s, "describe", lambda: type(s).__name__)() for s in self.steps) + ")"
