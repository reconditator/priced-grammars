"""DUPLICATE, SPLIT, ANNOTATE (VII.D4, VII.D5): copies of rules, and forgetting them.

- `Duplicate(rule, assignment)`: the rule `A ≠ s` is replaced by copies `A_j`, each carrying `A`'s
  production list; every occurrence (production, reference) of `A` is assigned a copy by
  `assignment(occurrence)`. An occurrence inside one of `A`'s own productions is read once per copy
  (`occurrence.within` names the copy), so a copy may reference itself or another copy (VII.D4).
  A copy that receives no occurrence is not built. Undone by the merge of the copies.
- `Split(rule, feature)`: a duplication whose assignment is a parent-edge feature, a function of the
  occurrence alone (`"parent"`: the parent rule; `"ref"`: the occurrence itself; or a function).
- `Annotate(values)`: the replicating duplication `G^Φ` (VII.D5) for value sets `𝒱(R)` (a count or a
  list; `𝒱(s)` and every rule not named a singleton): rules `(R, j)`, productions `(p, c)` for every
  value tuple `c` on `p`'s references. Undone by `Forget`, forgetting the values.

Share policies (VII.D20). KEEP: a copy takes its original's shares; a replica `(p, c)` takes
`m_p / n^𝒱_p`, the row rescaled to its new count (the refined shares, VII.D5). LAW: the old law
carried along forgetting copies (a copy's row is its original's; a replica's is `P(p|R)/n^𝒱_p`),
read off by the chart; under a data charge it is KEEP's vector (VII.1, VII.3(a)). The
pricing is carried exactly at the refined shares (G31); at equal shares an annotation moves it
(VII.3(b)). FORGET at KEEP gives each production the sum of its replicas' shares when the copies'
rows agree, else equal shares. Its LAW is computed when every copy of a rule forgets to the same row
(the forgotten law is then a row law of `G`): a sufficient condition, not a necessary one — a
law-keeping vector may exist when the copies' rows differ (VII.D20 "where one exists"), and LAW is then
refused although one might exist.

`annotation_measure(priced, values, shares)` is VII.3(d)'s MEASURE: the divergence of the law the
caller's policy hands on (`shares`, KEEP by default) from the law-keeping law of `G^𝒱` (the law of `G` read on
`G^𝒱` through the forgetting map; `measure.divergence`), zero exactly when the policy moved nothing. It hands back
no share vector: the law-keeping pricing is what `Annotate(values).apply(priced, Law())` installs — the
refined shares under the carried charge (VII.D5) — and the policy's is `Annotate(values).apply(priced, policy)`.
Nothing is installed (EQUAL is one row of the report: `shares=Equal()`).

`forgotten_rows` is FORGET's agreement test and its forgotten rows, the one test: `Forget` reads it, and so does
`Refinement.agreement` (VI.D18's copies that agree); `copy_totals` gives each copy's totals.

## Implements
VII.D4, VII.D5, VII.1, VII.3(a),(b),(d) (G31), VII.6(a) (never refused), VII.13(a),(b), VII.D20, VII.37(a),
VII.37(c) (the inverses return `G` itself: `PricedGrammars.Book.ChapterVII.duplication_merge_keep_pricing`,
`PricedGrammars.Book.ChapterVII.annotate_forget_keep_roundTrip`).

## Scope
Copy names are `A_j` (`str(j)`, primed if taken): a split by parent names the copy under `S` `A_in_S`,
a split by `"ref"` names the copy at reference `k` of production `(T, i)` `A_at_T_i_k` (readable, and writable
in the text form). A rule with a singleton value set keeps its name.
Duplicating the start is refused (VII.D4 duplicates `A ≠ s`; the start is copied only inside a word).

The derivation maps (VII.4). A duplication's `Change.forward` is the relabelling that puts each node in
the copy its occurrence is assigned, its `Change.back` forgetting the copies (a bijection, VII.4(a)). An
annotation's `Change.forward(τ, label=f)` relabels by a node annotation `f(node)` (the value of every
non-root node in its rule's value set; injective, VII.4(b)), its `Change.back` forgetting the values.
Altered rules (VII.D23): the duplicated rule; the rules with more than one value (VII.35(d), locality:
duplicate, annotate).
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Hashable, Iterable, Mapping
from dataclasses import dataclass, field
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..derivation import Derivation
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Ref
from ..measure.divergence import divergence
from ..priced import PricedGrammar
from ..sample import whole_number
from .automaton_product import DEFAULT_MAX_MEMORY, require_room
from .change import (
    Change,
    Skeleton,
    StructureChange,
    check_result_of,
    fresh_name,
    log_law_along,
    mapped,
    node_of,
    own_derivation,
    production_entry,
)
from .merge import Merge
from .policy import Law, share_policy

MAX_COPIES = 10_000  # the copy set of a duplication must close within this many copies


@dataclass(frozen=True)
class Occurrence:
    """The reference `ref` (its position among the references) of production `index` of rule `rule`.

    `within` is the copy the production is read in when it is one of the duplicated rule's own
    productions, else None.
    """

    rule: str
    index: int
    ref: int
    within: Hashable = None


@dataclass(frozen=True)
class DuplicateRecord:
    """The duplicated rule and its reached copies: what the merge back needs (VII.D2's data)."""

    rule: str
    copies: tuple[str, ...]


@dataclass(frozen=True)
class Duplicate(StructureChange):
    """Copies of `rule`, every occurrence assigned a copy by `assignment(occurrence) -> label`."""

    # VII.D23: a duplication of `A ≠ s`
    recorded = (
        "PricedGrammars.Skeleton.duplicationRecorded",
    )

    rule: str
    assignment: Callable[[Occurrence], Hashable]

    def __post_init__(self) -> None:
        if not callable(self.assignment):
            raise WrongType(f"Duplicate: the assignment is a function of the occurrence (or, for `duplicate` and `Split`, "
                            f"one of {sorted(PARENT_EDGE_FEATURES)}), got {type(self.assignment).__name__}")

    def label(self, occurrence: Occurrence) -> Hashable:
        """The copy an occurrence of `rule` is assigned."""
        return self.assignment(occurrence)

    def _named(self, occurrence: Occurrence) -> Hashable:
        """`label`, checked: every occurrence goes to a copy, and the copies are told apart by their labels."""
        label = self.label(occurrence)
        if label is None or not isinstance(label, Hashable):
            raise WrongType(f"{self.describe()}: the assignment gives every occurrence of {self.rule!r} a label that can "
                            f"be a dict key (a string, a number, a tuple); it gave {label!r} at {occurrence}")
        return label

    def skeleton(self, grammar: Grammar) -> Skeleton:
        A = self.rule
        grammar.rule_index(A)
        if grammar.start == A:
            raise Refused(f"{self.describe()}: the start {A!r} is not duplicated (VII.D4)")
        outside = {
            (p.key, ref): self._named(Occurrence(p.rule, p.index, ref))
            for p in grammar.productions if p.rule != A
            for ref, name in enumerate(p.refs) if name == A
        }
        labels = list(dict.fromkeys(outside.values()))
        inside = [(p, ref) for p in grammar.rule(A) for ref, name in enumerate(p.refs) if name == A]
        for j in labels:  # close the copy set: a copy's own occurrences may name further copies
            for p, ref in inside:
                label = self._named(Occurrence(p.rule, p.index, ref, j))
                if label not in labels:
                    labels.append(label)
            if len(labels) > MAX_COPIES:
                raise Refused(
                    f"{self.describe()}: the assignment keeps naming new copies of {A!r} inside the "
                    f"copies (past {MAX_COPIES}: {labels[:3]} ...); a duplication has finitely many "
                    "copies, so the assignment must map the occurrences inside a copy back to copies "
                    "already named"
                )
        names: dict[Hashable, str] = {}
        for j in labels:
            names[j] = fresh_name(f"{A}_{j}", lambda n: n in grammar.rule_positions or n in names.values())
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for R in grammar.rules:
            owners = [(names[j], j) for j in labels] if R == A else [(R, None)]
            for owner, j in owners:
                rules[owner] = []
                for p in grammar.rule(R):
                    body, ref = [], 0
                    for s in p.body:
                        if isinstance(s, Ref) and s.name == A:
                            label = (outside[(p.key, ref)] if j is None
                                     else self._named(Occurrence(p.rule, p.index, ref, j)))
                            s = Ref(names[label])
                        ref += isinstance(s, Ref)
                        body.append(s)
                    rules[owner].append(production_entry(body, p))
                    correspondence.append((grammar.production_positions[p.key],))
        new = Grammar(rules, start=grammar.start)
        kept = [k for k, (name, _) in enumerate(_owners(rules)) if name in new.rule_positions]
        copies = tuple(n for n in names.values() if n in new.rule_positions)
        return Skeleton(new, DuplicateRecord(A, copies), tuple(correspondence[k] for k in kept))

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray | None:
        return log_law_along(old, skeleton)

    def inverse(self, record: DuplicateRecord) -> Merge:
        return Merge([record.copies], names=[record.rule])

    def altered(self, record: DuplicateRecord) -> frozenset[str]:
        """The duplicated rule (VII.35(d), locality: duplicate)."""
        return frozenset({record.rule})


def _owners(rules: Mapping[str, list[Any]]) -> list[tuple[str, int]]:
    """`(rule, i)` for every production of `rules`, in order."""
    return [(name, i) for name, alts in rules.items() for i in range(len(alts))]


PARENT_EDGE_FEATURES: dict[str, Callable[[Occurrence], Hashable]] = {
    "parent": lambda o: f"in_{o.rule}",
    "ref": lambda o: f"at_{o.rule}_{o.index}_{o.ref}",
}


@dataclass(frozen=True)
class Split(Duplicate):
    """A duplication by a parent-edge feature (VII.D4): `"parent"`, `"ref"` or a function of the
    occurrence `(rule, index, ref)` alone."""

    # VII.D23: a duplication whose assignment is a parent-edge feature
    recorded = (
        "PricedGrammars.Skeleton.duplicationRecorded",
    )

    def __init__(self, rule: str, feature: str | Callable[[Occurrence], Hashable] = "parent"):
        if isinstance(feature, str):
            if feature not in PARENT_EDGE_FEATURES:
                raise InvalidArgument(f"Split: no parent-edge feature {feature!r}; one of {sorted(PARENT_EDGE_FEATURES)}, "
                                      "or a function of the occurrence")
            feature = PARENT_EDGE_FEATURES[feature]
        set_frozen(self, rule=rule, assignment=feature)
        self.__post_init__()

    def label(self, occurrence: Occurrence) -> Hashable:
        """The feature's value at an occurrence, which names its copy."""
        return self.assignment(Occurrence(occurrence.rule, occurrence.index, occurrence.ref))


# -- annotation and forgetting ------------------------------------------------------------------------


@dataclass(frozen=True)
class AnnotateRecord:
    """What forgetting needs: each new rule's old rule and each new production's old index. Beyond
    VII.D2's data: the old rule order (so forgetting returns `G` itself) and the value sets (so
    the inverse of forgetting can annotate again)."""

    rules: tuple[str, ...]
    rule_of: Mapping[str, str]
    index_of: tuple[int, ...]
    values: Mapping[str, tuple[Hashable, ...]]
    produced: Grammar = field(repr=False)  # the annotated grammar, the one `Forget` applies to
    names: Mapping[tuple[str, Hashable], str] = field(default_factory=dict)  # (rule, value) → copy (forward map)


def read_values(values: Any, what: str) -> dict[str, tuple[Hashable, ...]]:
    """The value set of each rule named: a count `n` read as `1, …, n`, or a list of distinct hashable values."""
    if not isinstance(values, Mapping):
        raise WrongType(f"{what}: values is {{rule: count or list of values}}, got {type(values).__name__}")
    sets: dict[str, tuple[Hashable, ...]] = {}
    for R, v in values.items():
        if isinstance(v, (int, np.integer)):
            v = range(1, whole_number(v, f"{what}: the number of values of {R!r}", 1) + 1)
        if isinstance(v, str) or not isinstance(v, Iterable):
            raise WrongType(f"{what}: the values of {R!r} are a count or a list, got {v!r}")
        v = tuple(v)
        if not all(isinstance(j, Hashable) for j in v):
            raise WrongType(f"{what}: the values of {R!r} are hashable, got {v!r}")
        if not v or len(set(v)) < len(v):
            raise InvalidArgument(f"{what}: the values of {R!r} are {'distinct' if v else 'at least one'}, got {v!r}")
        sets[R] = v
    return sets


@dataclass(frozen=True)
class Annotate(StructureChange):
    """The replicating duplication `G^Φ` (VII.D5); `values` maps a rule to a count (the values `1, …, n`) or a list
    of distinct values. A production over rules of several values has one replica per tuple of values: past
    `max_productions` in all the annotation is refused with the count."""

    # VII.D23: the replicating duplication
    recorded = (
        "PricedGrammars.Skeleton.annotationRecorded",
    )

    forward_options = ("label",)

    values: Mapping[str, Any]
    max_productions: int | None = 1_000_000

    def __post_init__(self) -> None:
        set_frozen(self, values=read_values(self.values, "Annotate"))

    def value_sets(self, grammar: Grammar) -> dict[str, tuple[Hashable, ...]]:
        """The values of every rule: those named, else the single value None; refused when the start has several."""
        sets: dict[str, tuple[Hashable, ...]] = dict.fromkeys(grammar.rules, (None,))
        for R, v in self.values.items():
            grammar.rule_index(R)
            sets[R] = v
        if len(sets[grammar.start]) != 1:
            raise Refused(f"{self.describe()}: the start's value set is a singleton (VII.D5)")
        return sets

    def skeleton(self, grammar: Grammar) -> Skeleton:
        phi = self.value_sets(grammar)
        require_room(self.describe(), sum(len(phi[p.rule]) * math.prod(len(phi[S]) for S in p.refs)
                                          for p in grammar.productions),
                     sum(len(v) for v in phi.values()), self.max_productions, DEFAULT_MAX_MEMORY)
        name: dict[tuple[str, Hashable], str] = {}
        for R in grammar.rules:
            for j in phi[R]:
                name[(R, j)] = R if len(phi[R]) == 1 else fresh_name(
                    f"{R}_{j}", lambda n: n in grammar.rule_positions or n in name.values())
        rules: dict[str, list[Any]] = {}
        origin: list[int] = []
        for R in grammar.rules:
            for j in phi[R]:
                rules[name[(R, j)]] = []
                for p in grammar.rule(R):
                    for c in itertools.product(*(phi[S] for S in p.refs)):
                        values = iter(c)
                        body = [Ref(name[(s.name, next(values))]) if isinstance(s, Ref) else s
                                for s in p.body]
                        rules[name[(R, j)]].append(production_entry(body, p))
                        origin.append(grammar.production_positions[p.key])
        new = Grammar(rules, start=grammar.start)
        kept = [k for k, (n, _) in enumerate(_owners(rules)) if n in new.rule_positions]
        rule_of = {n: R for (R, _), n in name.items() if n in new.rule_positions}
        index_of = tuple(grammar.productions[origin[k]].index for k in kept)
        names = {key: n for key, n in name.items() if n in new.rule_positions}
        record = AnnotateRecord(grammar.rules, rule_of, index_of, phi, new, names)
        return Skeleton(new, record, tuple((origin[k],) for k in kept))

    def altered(self, record: AnnotateRecord) -> frozenset[str]:
        """The rules with more than one value (VII.35(d), locality: annotate)."""
        return frozenset(R for R, v in record.values.items() if len(v) > 1)

    def forward_map(self, result: Change, derivation: Derivation, label: Any = None, **options: Any) -> Derivation:
        """The relabelling by a node annotation (VII.4(b)): `label(node)` is the value of a non-root node
        (in its rule's value set; a rule with one value needs none); the node goes to the copy `(R, label)`
        and the replica whose references carry the children's values. Injective; its image is the
        `label`-consistent derivations of `G^𝒱`."""
        rec, new = result.record, result.priced.grammar
        what = f"{self.describe()}: forward"
        own_derivation(derivation, result.applied_to().grammar, what)
        if label is not None and not callable(label):
            raise WrongType(f"{what}: label is a function of a node, got {type(label).__name__}")
        replica: dict[tuple[str, int, tuple[str, ...]], Any] = {}
        for q, origins in result.correspondence.items():
            prod = new.production(*q)
            replica[(q[0], result.applied_to().grammar.production(*origins[0]).index, prod.refs)] = prod

        def value(node: Derivation) -> Hashable:
            values = rec.values[node.rule]
            if len(values) == 1:
                return values[0]
            if label is None:
                raise InvalidArgument(f"{what}: give label=, a value for every node of a rule with several values")
            v = label(node)
            if v not in values:
                raise Refused(f"{what}: {v!r} is not a value of {node.rule!r} ({values})")
            return v

        def step(node: Derivation, v: Hashable, go: Any) -> Any:
            vs = [value(c) for c in node.children]
            refs = tuple(rec.names[(c.rule, cv)] for c, cv in zip(node.children, vs))
            q = replica.get((rec.names[(node.rule, v)], node.production.index, refs))
            if q is None:
                raise Refused(f"{what}: no replica of {node.production.key} at these values")
            return node_of(q, [go(c, cv) for c, cv in zip(node.children, vs)], what)

        return mapped(step, derivation, rec.values[derivation.rule][0])

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The refined shares: replica `(p, c)` takes `m_p / n^𝒱_p` (VII.D5)."""
        q = _replicas(skeleton)
        return np.array([old.shares.array[o[0]] / q[o[0]] for o in skeleton.correspondence])

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`P(p|R) / n^𝒱_p` on every replica: the old law with the replicas equally likely (VII.3(a))."""
        q = _replicas(skeleton)
        return np.array([old.probabilities.log[o[0]] - math.log(q[o[0]]) for o in skeleton.correspondence])

    def inverse(self, record: AnnotateRecord) -> "Forget":
        return Forget(record)


def _replicas(skeleton: Skeleton) -> dict[int, int]:
    """`n^𝒱_p`: the number of replicas of each old production in one copy of its rule."""
    g = skeleton.grammar
    first_copy = {}
    for p, (o,) in zip(g.productions, skeleton.correspondence):
        first_copy.setdefault(o, p.rule)
    q: dict[int, int] = {}
    for p, (o,) in zip(g.productions, skeleton.correspondence):
        if p.rule == first_copy[o]:
            q[o] = q.get(o, 0) + 1
    return q


@dataclass(frozen=True)
class Forget(StructureChange):
    """Forget an annotation's values (VII.13(a)), from its record: the inverse of `Annotate`."""

    # VII.D23: the annotation's inverse (it returns `G` itself)
    recorded = (
        "PricedGrammars.Skeleton.annotationRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    record: AnnotateRecord
    no_law = ("the copies of a rule forget to different rows; the test used (every copy forgets to one "
              "row) is sufficient, not necessary, so a law-keeping vector may still exist (VII.D20 "
              "'where one exists'; VII.31)")

    def skeleton(self, grammar: Grammar) -> Skeleton:
        rec = self.record
        check_result_of(self, grammar, rec.produced)
        positions_of: dict[tuple[str, int], list[int]] = {}
        body_of: dict[tuple[str, int], Any] = {}
        for k, p in enumerate(grammar.productions):
            key = (rec.rule_of[p.rule], rec.index_of[k])
            positions_of.setdefault(key, []).append(k)
            body_of.setdefault(key, ([Ref(rec.rule_of[s.name]) if isinstance(s, Ref) else s
                                      for s in p.body], p))
        rules = {R: [] for R in rec.rules}
        correspondence: list[tuple[int, ...]] = []
        for R in rec.rules:
            i = 0
            while (R, i) in body_of:
                rules[R].append(production_entry(*body_of[(R, i)]))
                correspondence.append(tuple(positions_of[(R, i)]))
                i += 1
        start = rec.rule_of[grammar.start]
        return Skeleton(Grammar(rules, start=start), None, tuple(correspondence))

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Each production takes the sum of its replicas' shares when the copies' rows agree (VII.D20)."""
        rows = forgotten_rows(old.shares.array, old.grammar, skeleton)
        return np.array([1.0 if np.isnan(v) else v for v in rows])

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray | None:
        # a production's replicas read relative to the likeliest of them, so none falls below the smallest double
        log_P = old.probabilities.log
        top = np.array([np.max(log_P[list(origins)]) for origins in skeleton.correspondence])
        relative = np.empty(len(log_P))
        for origins, t in zip(skeleton.correspondence, top):
            relative[list(origins)] = np.exp(log_P[list(origins)] - t)
        rows = forgotten_rows(relative, old.grammar, skeleton)
        return None if np.any(np.isnan(rows)) else top + np.log(rows)

    def inverse(self, record: Any) -> Annotate:
        return Annotate({R: v for R, v in self.record.values.items() if len(v) > 1})


def copy_totals(values: np.ndarray, fine: Grammar, skeleton: Skeleton) -> list[dict[str, float]]:
    """Per production `p` of the forgotten grammar `skeleton.grammar`, `{copy: Σ values}` over the productions
    of `fine` over `p` within each copy (`skeleton.correspondence[k]` holds their positions in `fine`): the
    fibre totals per copy. At a law's rows the totals of a copy `R′` are its forgotten row `f_{R′}` (VI.D18).

    Lean: `PricedGrammars.GrammarCoarsening.Coarsening.fiberTotal`."""
    out = []
    for positions in skeleton.correspondence:
        per_copy: dict[str, float] = {}
        for pos in positions:
            copy = fine.productions[pos].rule
            per_copy[copy] = per_copy.get(copy, 0.0) + values[pos]
        out.append(per_copy)
    return out


def forgotten_rows(values: np.ndarray, fine: Grammar, skeleton: Skeleton) -> np.ndarray:
    """Per production of the forgotten grammar, the total of `values` over its replicas within one copy, if
    every copy agrees, to the relative tolerance 1e-9 (NaN over the whole row where the copies differ): the agreement
    test of FORGET, and the forgotten row where it passes.

    Lean: `PricedGrammars.GrammarCoarsening.Coarsening.AgreesAt`,
    `PricedGrammars.GrammarCoarsening.Coarsening.forgetRows`."""
    out = np.empty(len(skeleton.grammar.productions))
    for k, per_copy in enumerate(copy_totals(values, fine, skeleton)):
        sums = np.array(list(per_copy.values()))
        out[k] = sums[0] if np.allclose(sums, sums[0], rtol=1e-9, atol=0) else np.nan
    bad = np.unique(skeleton.grammar.prod_rule[np.isnan(out)])
    out[np.isin(skeleton.grammar.prod_rule, bad)] = np.nan
    return out


@dataclass(frozen=True)
class AnnotationMeasure:
    """VII.3(d)'s report for an annotation: `divergence`, `KL(policy law ‖ law-keeping law)` in nats (a float
    reading). Hand-back: a measurement; no share vector is handed back — the law-keeping pricing is
    `Annotate(values).apply(priced, Law())`, the policy's `Annotate(values).apply(priced, policy)`."""

    divergence: float


def annotation_measure(priced: PricedGrammar, values: Any, shares: Any = None) -> AnnotationMeasure:
    """MEASURE for an annotation by `values` (VII.3(d)): the divergence of the caller's policy's law (`shares`: a
    policy or vector, KEEP by default) from the law-keeping law (the annotation at `Law()`); zero exactly when the
    policy moved nothing (at KEEP under a data charge it is zero, VII.3(a)). Nothing is installed."""
    law = Annotate(values).apply(priced, Law())
    chosen = Annotate(values).apply(priced, share_policy(shares))
    return AnnotationMeasure(float(divergence(chosen.priced, law.priced)))
