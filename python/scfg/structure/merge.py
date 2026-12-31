"""MERGE (VII.D6, VII.D21): fuse rules that are the same up to the relabelling; the coarsest merge;
and the duplication from a merge's record, which undoes it.

`Merge(classes)` fuses each class of rules into one rule (named by `names`, else by its first member
in rule order). It is the program's merge, a *bisimulation merge*: the members of a class must be
*twins* under the partition (a counting bisimulation) — a bijection between their productions
pairing productions of the same cost and label whose bodies agree in order, each reference read as its
class — else the merge is refused (merges that identify more extend the language and are not in the
program). The production map `π` and the reference bijections `σ` are supplied by the program: the k-th
production of a member with a given signature goes to the k-th of the representative with that
signature, references matched class by class in order. `ordered=False` compares less, as VII.D6 does: how
often a body references each class, beside its tokens. The merged rule carries its representative's
productions, so the family charges an image as each preimage (a data charge: same content). The tree
map (`tree_map`) relabels every node by `π` and reorders children by `σ_p`: a bijection of
derivations, node for node (VII.12(b)).

`coarsest(grammar, respect_components=False)` is the coarsest merge `E*` (VII.D21) by splitting:
start from `{s}` and every other rule as one class (or, component-respecting, one class per
component), split every class whose members are not twins under the current partition, repeat.

Share policies (VII.D20). KEEP: a fused class takes the members' rows where they agree along `π`,
equal shares where they differ. LAW: the old rows carried along `π` where the old pricing's rows agree
across each class; else refused (VII.35(c)). The record (VII.D22) holds the old rule order, the
classes, the old productions of every member and of every rule referencing one, `π`, `σ`, and the
members' rows: `Unmerge` (the duplication from the record) puts every member back at once with its
own productions and, at KEEP, its recorded row, so a merge and its undo return the original priced
grammar at every share vector (VII.38(b),(d)).

## Implements
VII.D6, VII.D21, VII.D22; VII.12(a),(b) (G33, G37: the derivation set node for node; the pricing
transported at share-consistent shares under the carried charge), VII.36 (G80: the coarsest merge and its
component-respecting form), VII.6(b) (never refused for twins), VII.13(c), VII.38(b),(d) (G59).

## Scope
Implementation choice beyond VII.D21, which models neither tokens nor the order of the references: bodies are
compared in order, tokens included, so a merge spells the words the grammar spells, and with the same
probabilities under a carried law. `coarsest()` is therefore the coarsest merge of that finer data: it may keep
more rules than VII.D21's `E*`, and VII.36(c)'s "fewest rules" holds for that data. `ordered=False` compares the
references by class and count, as VII.D21 does, and the tokens beside them; the merged rule's order is then its
representative's, so the merge may reorder the words of other members. Under a fixed positive charge the members' charges
must agree along `π`, else the merge is refused (the charge does not pull back, VII.12).
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..derivation import Derivation
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Production, ProductionKey, Ref
from ..priced import PricedGrammar
from .change import (
    Change,
    Skeleton,
    StructureChange,
    along,
    check_result_of,
    log_law_along,
    mapped,
    node_of,
    own_derivation,
    production_entry,
)


def signature(p: Production, class_of: Mapping[str, Any], ordered: bool = True) -> tuple:
    """What twins agree on, production by production: cost, label and the body read in order, each reference as its
    class; with `ordered=False`, the tokens and how often the body references each class (VII.D21)."""
    if ordered:
        body = tuple((True, class_of[s.name]) if isinstance(s, Ref) else (False, s) for s in p.body)
        return (body, p.cost, p.label)
    profile = sorted(Counter(class_of[r] for r in p.refs).items(), key=repr)
    return (p.content.tokens, p.cost, p.label, tuple(profile))


@dataclass(frozen=True)
class MergeRecord:
    """What the duplication from the record needs (VII.D22): the member assignment and the members'
    rows. Beyond VII.D2's data: the old productions of every member and of every rule
    referencing one (they fix each production's order of references, so the undo returns `G` itself rather
    than a copy up to the order of references), the old rule order and start, and `π`, `σ` (read by `tree_map`)."""

    rules: tuple[str, ...]
    start: str
    classes: Mapping[str, tuple[str, ...]]
    originals: Mapping[str, tuple[Production, ...]]
    image: Mapping[ProductionKey, ProductionKey]
    ref_order: Mapping[ProductionKey, tuple[int, ...]]
    produced: Grammar = field(repr=False)  # the merged grammar, the one `Unmerge` applies to
    rows: Mapping[str, tuple[float, ...]] = field(default_factory=dict)
    ordered: bool = True


@dataclass(frozen=True)
class Merge(StructureChange):
    """Fuse each class of twin rules into one rule (VII.D6); `names` names the fused rules, one per class. Twins
    have the same bodies in order, up to the merge; with `ordered=False`, the same number of references into each
    class (VII.D6's count) and the same tokens, the order of the representative's body kept."""

    # VII.D23: a bisimulation merge; also the duplication's inverse
    recorded = (
        "PricedGrammars.Merge.mergeRecorded",
        "PricedGrammars.Skeleton.duplicationRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    classes: tuple[tuple[str, ...], ...]
    names: tuple[str, ...] | None = None
    ordered: bool = True
    no_law = ("the members' rows differ, and the carried law reads which member a node came from, "
              "which no row of the merged rule can (VII.35(c))")

    def __init__(self, classes: Iterable[Sequence[str]], names: Sequence[str] | None = None, ordered: bool = True):
        if isinstance(classes, str) or isinstance(names, str):
            raise WrongType("Merge: classes is a list of lists of rule names, names a list of names (one per class)")
        classes = tuple(classes)
        if any(isinstance(c, str) for c in classes):
            raise WrongType("Merge: a class is a list of rule names; for one class write [[...]]")
        classes = tuple(tuple(c) for c in classes)
        if names is not None:
            names = tuple(names)
            if len(names) != len(classes):
                raise InvalidArgument(f"Merge: {len(names)} names for {len(classes)} classes; give one name per class")
            names = tuple(n for n, c in zip(names, classes) if c)
            if len(set(names)) < len(names):
                raise InvalidArgument(f"Merge: two classes have one name in {list(names)}")
        set_frozen(self, classes=tuple(c for c in classes if c), names=names, ordered=bool(ordered))

    def class_map(self, grammar: Grammar) -> dict[str, str]:
        """`π` as a name per rule: a member's class name, every other rule its own."""
        class_of = {R: R for R in grammar.rules}
        seen: set[str] = set()
        for k, members in enumerate(self.classes):
            for R in members:
                grammar.rule_index(R)
                if R in seen:
                    raise InvalidArgument(f"{self.describe()}: rule {R!r} is in two classes")
                seen.add(R)
            if grammar.start in members and len(members) > 1:
                raise Refused(f"{self.describe()}: the start is a class alone (VII.D6)")
            name = self.names[k] if self.names is not None else _first(grammar, members)
            if name in grammar.rule_positions and name not in members:
                raise InvalidArgument(f"{self.describe()}: name {name!r} is a rule outside its class")
            for R in members:
                class_of[R] = name
        return class_of

    def skeleton(self, grammar: Grammar) -> Skeleton:
        class_of = self.class_map(grammar)
        members_of: dict[str, list[str]] = {}
        for R in grammar.rules:
            members_of.setdefault(class_of[R], []).append(R)
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        image: dict[ProductionKey, ProductionKey] = {}
        ref_order: dict[ProductionKey, tuple[int, ...]] = {}
        for R in grammar.rules:
            name = class_of[R]
            if name in rules:
                continue
            rep = grammar.rule(R)
            rules[name] = [production_entry([Ref(class_of[s.name]) if isinstance(s, Ref) else s for s in r.body], r)
                           for r in rep]
            rows: list[list[int]] = [[] for _ in rep]
            for M in members_of[name]:
                for p, k in _matched(grammar.rule(M), rep, class_of, self.describe(), self.ordered):
                    rows[k].append(grammar.production_positions[p.key])
                    image[p.key] = (name, k)
                    ref_order[p.key] = _ref_order(p, rep[k], class_of)
            correspondence.extend(tuple(r) for r in rows)
        new = Grammar(rules, start=class_of[grammar.start])
        merged = {name: tuple(ms) for name, ms in members_of.items() if ms != [name]}
        members = {M for ms in merged.values() for M in ms}
        touched = [R for R in grammar.rules  # a member, or a rule referencing one
                   if R in members or any(S in members for p in grammar.rule(R) for S in p.refs)]
        record = MergeRecord(
            rules=grammar.rules, start=grammar.start, classes=merged,
            originals={R: grammar.rule(R) for R in touched}, image=image, ref_order=ref_order, produced=new,
            ordered=self.ordered,
        )
        return Skeleton(new, record, tuple(correspondence))

    def priced_record(self, record: MergeRecord, old: PricedGrammar) -> MergeRecord:
        rows = {M: tuple(old.shares.row(M)) for ms in record.classes.values() for M in ms}
        return replace(record, rows=rows)

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray | None:
        return log_law_along(old, skeleton)

    def inverse(self, record: MergeRecord) -> "Unmerge":
        return Unmerge(record)

    def altered(self, record: MergeRecord) -> frozenset[str]:
        """The members of the fused classes (VII.35(d), locality: merge)."""
        return frozenset(M for ms in record.classes.values() for M in ms)

    def forward_map(self, result: Change, derivation: Derivation, **options: Any) -> Derivation:
        """The tree map `π` (VII.12(b)): a bijection of derivations, node for node."""
        own_derivation(derivation, result.applied_to().grammar, f"{self.describe()}: forward")
        return _merge_down(result.record, result.priced.grammar, derivation)

    def back_map(self, result: Change, derivation: Derivation) -> Derivation:
        """The inverse of the tree map, each node to its member's production (VII.12(b))."""
        own_derivation(derivation, result.priced.grammar, f"{self.describe()}: back")
        return _merge_up(result.record, result.applied_to().grammar, derivation)


def _first(grammar: Grammar, members: Sequence[str]) -> str:
    return min(members, key=grammar.rule_index)


def _matched(member: Sequence[Production], rep: Sequence[Production], class_of: Mapping[str, str],
             who: str, ordered: bool) -> list[tuple[Production, int]]:
    """`π` on one member: the k-th production of each signature to the k-th of the representative's."""
    by_signature: dict[tuple, list[int]] = {}
    for k, r in enumerate(rep):
        by_signature.setdefault(signature(r, class_of, ordered), []).append(k)
    out = []
    for p in member:
        free = by_signature.get(signature(p, class_of, ordered))
        if not free:
            if ordered and any(signature(p, class_of, False) == signature(r, class_of, False) for r in rep):
                raise Refused(f"{who}: rules {p.rule!r} and {rep[0].rule!r} are twins only up to the order of a body "
                              f"(production {p.key}), so fusing them may reorder words; ordered=False fuses them")
            raise Refused(f"{who}: rules {p.rule!r} and {rep[0].rule!r} are not twins (production "
                          f"{p.key} has no relabelled equal); the program merges only twins (VII.D6)")
        out.append((p, free.pop(0)))
    if len(member) != len(rep):
        raise Refused(f"{who}: rules {member[0].rule!r} and {rep[0].rule!r} are not twins "
                      f"({len(member)} and {len(rep)} productions); the program merges only twins (VII.D6)")
    return out


def _ref_order(p: Production, image: Production, class_of: Mapping[str, str]) -> tuple[int, ...]:
    """`σ_p`: for each reference of the image, the reference of `p` it reads (class by class, in order)."""
    free: dict[str, list[int]] = {}
    for k, r in enumerate(p.refs):
        free.setdefault(class_of[r], []).append(k)
    return tuple(free[class_of[r]].pop(0) for r in image.refs)


def coarsest(grammar: Grammar, respect_components: bool = False, ordered: bool = True) -> Merge:
    """The coarsest merge `E*` (VII.D21), or `E*_c` when `respect_components` (VII.36), of bodies compared in order;
    with `ordered=False`, of the counts VII.D21 compares, tokens beside them (see the module's Scope)."""
    if respect_components:
        block = {R: ("c", grammar.component(R).rules) for R in grammar.rules}
    else:
        block = dict.fromkeys(grammar.rules, "rest")
    block[grammar.start] = "start"
    count = len(set(block.values()))
    while True:
        refined = {R: (block[R], tuple(sorted((signature(p, block, ordered) for p in grammar.rule(R)), key=repr)))
                   for R in grammar.rules}
        ids = {key: k for k, key in enumerate(dict.fromkeys(refined.values()))}
        block = {R: ids[refined[R]] for R in grammar.rules}
        if len(ids) == count:
            break
        count = len(ids)
    classes: dict[int, list[str]] = {}
    for R in grammar.rules:
        classes.setdefault(block[R], []).append(R)
    return Merge([ms for ms in classes.values() if len(ms) > 1], ordered=ordered)


def tree_map(change: Change, derivation: Derivation) -> Derivation:
    """The merge's tree map (VII.D6): every node relabelled by `π`, children placed by `σ_p`."""
    record = getattr(change, "record", None)
    if not isinstance(record, MergeRecord):
        raise InvalidArgument("tree_map reads the Change of a Merge")
    return change.forward(derivation)


def _merge_down(record: MergeRecord, merged: Grammar, derivation: Derivation) -> Derivation:
    """`π` on a derivation of the unmerged grammar: each node relabelled, children placed by `σ_p`."""

    def step(node: Derivation, go: Any) -> Any:
        key = node.production.key
        order = record.ref_order.get(key, range(len(node.children)))
        return node_of(merged.production(*record.image.get(key, key)), [go(node.children[k]) for k in order],
                       "merge: forward")

    return mapped(step, derivation)


def _merge_up(record: MergeRecord, original: Grammar, derivation: Derivation) -> Derivation:
    """The inverse of `π` (a bijection of derivations, VII.12(b)), read from the root down: at a node of
    a merged rule the member is the rule the parent's reference names (the start at the root), and its one
    production whose image is the node's production; the children return to their references by `σ_p`."""
    what = "merge: back"
    by_image: dict[tuple[str, ProductionKey], Production] = {}
    for p in original.productions:
        by_image[(p.rule, record.image.get(p.key, p.key))] = p

    def step(node: Derivation, rule: str, go: Any) -> Any:
        p = by_image.get((rule, node.production.key))
        if p is None:
            raise Refused(f"{what}: {node.production.key} has no preimage at {rule!r}")
        order = record.ref_order.get(p.key, tuple(range(len(p.refs))))
        children: list[Any] = [None] * len(p.refs)
        for k, child in enumerate(node.children):
            children[order[k]] = go(child, p.refs[order[k]])
        return node_of(p, children, what)

    return mapped(step, derivation, record.start)


@dataclass(frozen=True)
class Unmerge(StructureChange):
    """The duplication from a merge's record (VII.D22): every merged rule copied at once, one copy per
    member, each with its own productions and, at KEEP, its recorded row. The inverse of `Merge`."""

    # VII.D23: the merge's inverse, the joint duplication
    recorded = (
        "PricedGrammars.Merge.mergeRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    record: MergeRecord

    def skeleton(self, grammar: Grammar) -> Skeleton:
        rec = self.record
        check_result_of(self, grammar, rec.produced)
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for R in rec.rules:
            productions = rec.originals.get(R, None) or grammar.rule(R)
            rules[R] = [production_entry(p.body, p) for p in productions]
            for p in productions:
                key = rec.image.get(p.key, p.key)
                correspondence.append((grammar.production_positions[key],))
        return Skeleton(Grammar(rules, start=rec.start), None, tuple(correspondence))

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Each copy takes its member's recorded row; every other row is carried (VII.D20)."""
        m = along(skeleton, old.shares.array, new_value=1.0)
        for M, row in self.record.rows.items():
            m[skeleton.grammar.prod_rule == skeleton.grammar.rule_index(M)] = row
        return m

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray | None:
        return log_law_along(old, skeleton)

    def forward_map(self, result: Change, derivation: Derivation, **options: Any) -> Derivation:
        """The inverse of the merge's tree map: every node back to its member (VII.4(a))."""
        own_derivation(derivation, result.applied_to().grammar, f"{self.describe()}: forward")
        return _merge_up(self.record, result.priced.grammar, derivation)

    def back_map(self, result: Change, derivation: Derivation) -> Derivation:
        """Forgetting the copies: the merge's tree map `π` (VII.4(a), VII.12(b))."""
        own_derivation(derivation, result.priced.grammar, f"{self.describe()}: back")
        return _merge_down(self.record, result.applied_to().grammar, derivation)

    def inverse(self, record: Any) -> Merge:
        classes = list(self.record.classes.items())
        return Merge([ms for _, ms in classes], names=[name for name, _ in classes],
                     ordered=self.record.ordered)
