"""INLINE (VII.D18): inline a rule at one of its references; its inverse; unit-production elimination.

`Inline((R, i), ref)` takes the production `p = (R, i)` and the rule `X` at its reference `ref`
(its position among the references, from 0). It lifts the two-node blocks `(p, x)`, one per `x ∈ out(X)`, and masks
`p`: `R` gains one production `p[ref := x]` per `x` — the body of `p` with the reference replaced by
the body of `x`, the cost the two costs summed, the label whichever of the two is set (none when both
are set and differ) — and loses `p`. The lifted productions take `p`'s place in `R`'s list, in the
order of `out(X)`; preconditioning prunes `X` when nothing else references it. Never refused
(VII.33(a)): every derivation of `G` maps to one of `G'`, one node fewer per use of a lifted production.

Shares (VII.D20). KEEP: each `p[ref := x]` takes `m_p · m_x / n_X`, the others keep theirs, `R`'s row
rescaled. LAW: the law of `G` carried along the bijection — `P(p|R) · P(x|X)` on `p[ref := x]`, the
rows of `G` elsewhere — read off by the chart (VII.33(b)).

The record (VII.D22) holds `p`, its place, `X`'s productions when preconditioning pruned `X`, the
rule order, and, from the priced grammar, `p`'s share, the total of `R`'s other shares, the pruned
row of `X` and the fixed charges of what was removed. `Uninline` reads it: `p` back at its place and
`X` reinstated, the lifted productions masked; at KEEP `p` takes its recorded share, the others
keep their proportions rescaled to their recorded total, `X` its recorded row — so an inlining and
its undo at KEEP return the original priced grammar exactly (VII.38(c)). INLINE is also the inverse
of FACTOR and of GROUP (`factor.py`, `group.py`).

`eliminate_units(priced, marked)` iterates INLINE at the caller-marked one-reference productions while the
unit relation `R ▷ X` (a marked production of `R` holds `X`) is acyclic; a lifted `p[1 := x]` is
marked iff `x` is (VII.41). A unit cycle is refused with the witness reason (VII.41(d)).

The tree map (VII.33(a)): `Change.forward` reads from the root down, every node applying `p` whose child
at `ref` applies `x` becoming one node applying `p[ref := x]`, the child's children at the references of
`x`'s body; `Change.back` is its inverse. The altered rule is `R` (VII.35(d), locality: inline).

## Implements
VII.D18, VII.33 (G76: (a) never refused, the bijection; (b) the carried law; (d) the inverse), VII.38(c),
VII.41 (G76: (a) termination, (b) one node fewer per marked node, (d) a unit cycle is a stay), the
inline rows of VII.D20 and VII.D22; G78's pair "inline and its unmask-then-mask".

## Scope
Under a fixed positive charge the lifted productions are new and take their values from `new_charge`
(else refused), as for a lift. The order in which `eliminate_units` inlines is: always a
marked production whose rule `X` holds no marked production (exists by acyclicity), so no step creates
a marked production; no claim on other orders.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field, replace
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..derivation import Derivation
from ..errors import InvalidArgument, Refused
from ..grammar import Grammar, Production, ProductionKey, Ref
from ..priced import PricedGrammar
from ..sample import whole_number
from .change import (
    Change,
    NewCharge,
    Skeleton,
    StructureChange,
    between_steps,
    chain,
    check_result_of,
    node_of,
    one_production,
    production_entry,
    production_keys,
    relabel_back,
    relabel_forward,
)
from .policy import Keep, pricing, share_policy


def merged_label(a: str | None, b: str | None) -> str | None:
    """The label of a production made of two: whichever is set; none when both are set and differ."""
    if a is None or b is None or a == b:
        return a if a is not None else b
    return None


def substituted(p: Production, ref: int, x: Production) -> tuple[list[Any], dict[str, Any]]:
    """`p[ref := x]`: `p`'s body with its `ref`-th reference replaced by `x`'s body; data summed."""
    body: list[Any] = []
    k = 0
    for s in p.body:
        if isinstance(s, Ref):
            body += list(x.body) if k == ref else [s]
            k += 1
        else:
            body.append(s)
    return body, {"cost": p.cost + x.cost, "label": merged_label(p.label, x.label)}


@dataclass(frozen=True)
class InlineRecord:
    """What `Uninline` needs (VII.D22): `p`, its place, `X`'s productions when pruned, and the share
    record. Beyond VII.D2's data: the rule order (so `X` returns at its place) and the fixed
    charges of what was removed (a fixed charge has no family to recompute them from)."""

    rules: tuple[str, ...]
    production: Production
    ref: int
    lifted: int  # how many lifted productions stand at p's place
    produced: Grammar = field(repr=False)  # the grammar the inlining made, the one `Uninline` applies to
    pruned: tuple[Production, ...] = ()  # X's productions, when preconditioning pruned X
    share: float | None = None
    others_total: float | None = None
    pruned_row: tuple[float, ...] = ()
    charge: float | None = None
    pruned_charges: tuple[float, ...] = ()
    log_charge: float | None = None
    log_pruned_charges: tuple[float, ...] = ()


@dataclass(frozen=True)
class Inline(StructureChange):
    """Inline the rule at the reference `ref` of production `production = (R, i)` (VII.D18). `charges`, one per
    production of the inlined rule, are the values the lifted productions take under a fixed charge when `new_charge`
    gives none: the recorded ones, where the inlining undoes a factoring or a grouping (`log_charges` their logarithms, for
    a value below the smallest double)."""

    # VII.D23: the inlining; also the inverse of a factoring and of a grouping
    recorded = (
        "PricedGrammars.Skeleton.InlineSite.inlineRecorded",
        "PricedGrammars.Skeleton.Factoring.factorRecorded",
        "PricedGrammars.Skeleton.Grouping.groupRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    production: ProductionKey
    ref: int = 0
    charges: tuple[float, ...] | None = None
    log_charges: tuple[float, ...] | None = None

    def __init__(self, production: ProductionKey, ref: int = 0, charges: Iterable[float] | None = None,
                 log_charges: Iterable[float] | None = None):
        set_frozen(self, production=one_production(production, "Inline"), ref=whole_number(ref, "Inline: the reference"),
                   charges=None if charges is None else tuple(float(c) for c in charges),
                   log_charges=None if log_charges is None else tuple(float(c) for c in log_charges))

    def skeleton(self, grammar: Grammar) -> Skeleton:
        p = grammar.production(*self.production)
        if self.ref >= len(p.refs):
            raise InvalidArgument(f"{self.describe()}: {p.key} has no reference at position {self.ref}")
        X = p.refs[self.ref]
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for R in grammar.rules:
            rules[R] = []
            for q in grammar.rule(R):
                if q.key == p.key:
                    for x in grammar.rule(X):
                        rules[R].append(substituted(p, self.ref, x))
                        correspondence.append(())
                else:
                    rules[R].append(production_entry(q.body, q))
                    correspondence.append((grammar.production_positions[q.key],))
        new = Grammar(rules, start=grammar.start)
        pruned = grammar.rule(X) if X not in new.rule_positions else ()
        kept = [k for k, key in enumerate(_keys(rules)) if key[0] in new.rule_positions]
        record = InlineRecord(grammar.rules, p, self.ref, len(grammar.rule(X)), new, pruned)
        return Skeleton(new, record, tuple(correspondence[k] for k in kept))

    def priced_record(self, record: InlineRecord, old: PricedGrammar) -> InlineRecord:
        p = record.production
        logs = dict(zip((q.key for q in old.grammar.productions), old.resolved_charge.absolute_logs.tolist()))
        others = sum(old.shares[q.key] for q in old.grammar.rule(p.rule) if q.key != p.key)
        return replace(
            record, share=old.shares[p.key], others_total=float(others), charge=old.charge[p.key],
            pruned_row=tuple(old.shares[x.key] for x in record.pruned),
            pruned_charges=tuple(old.charge[x.key] for x in record.pruned),
            log_charge=logs[p.key], log_pruned_charges=tuple(logs[x.key] for x in record.pruned),
        )

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Each `p[ref := x]` takes `m_p · m_x / n_X`; every other production its own share."""
        n = len(old.grammar.rule(old.grammar.production(*self.production).refs[self.ref]))
        return self._rows(old, skeleton, old.shares.array, lambda m_p, m_x: m_p * m_x / n)

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`P(p|R) · P(x|X)` on `p[ref := x]`, the rows of `G` elsewhere (VII.33(b))."""
        return self._rows(old, skeleton, old.probabilities.log, lambda log_p, log_x: log_p + log_x)

    def _rows(self, old: PricedGrammar, skeleton: Skeleton, values: np.ndarray, lift: Any) -> np.ndarray:
        g = old.grammar
        p = g.production(*self.production)
        X = p.refs[self.ref]
        lifted = iter(g.rule(X))
        out = np.empty(len(skeleton.grammar.productions))
        for k, origins in enumerate(skeleton.correspondence):
            if origins:
                out[k] = values[origins[0]]
            else:
                x = next(lifted)
                out[k] = lift(values[g.production_positions[p.key]], values[g.production_positions[x.key]])
        return out

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The charges carried along the correspondence; a lifted production at its recorded one, else new."""
        gamma = super().fixed_charge(old, skeleton)
        lifted = [k for k, origins in enumerate(skeleton.correspondence) if not origins]
        if self.charges is not None and len(self.charges) == len(lifted):
            gamma[lifted] = self.charges
        return gamma

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The logarithms of `fixed_charge`."""
        logs = super().fixed_log_charge(old, skeleton)
        lifted = [k for k, origins in enumerate(skeleton.correspondence) if not origins]
        if self.log_charges is not None and len(self.log_charges) == len(lifted):
            logs[lifted] = self.log_charges
        return logs

    def inverse(self, record: InlineRecord) -> "Uninline":
        return Uninline(record)

    def altered(self, record: InlineRecord) -> frozenset[str]:
        """The rule `R` holding the inlined reference (VII.35(d), locality: inline)."""
        return frozenset({record.production.rule})

    def _lifted(self, result: Change) -> tuple[Production, list[Production], list[Production]]:
        """`p`, the productions of `X` in order, and the lifted `p[ref := x]` in the same order."""
        rec, old, new = result.record, result.applied_to().grammar, result.priced.grammar
        p = rec.production
        xs = list(old.rule(p.refs[self.ref]))
        return p, xs, [new.production(p.rule, p.index + j) for j in range(len(xs))]

    def forward_map(self, result: Change, derivation: Derivation, **options: Any) -> Derivation:
        """The tree map of VII.33(a), from the root down: a node of `p` whose child at `ref` applies
        `x` becomes one node of `p[ref := x]`, the child's children at the references of `x`'s body (when
        `X = R` a chain of uses of `p` pairs up from the top)."""
        p, xs, lifted = self._lifted(result)
        index = {x.key: j for j, x in enumerate(xs)}
        what = f"{self.describe()}: forward"

        def special(node: Derivation, rule: str, go: Any) -> Derivation | None:
            if node.production.key != p.key:
                return None
            child = node.children[self.ref]
            q = lifted[index[child.production.key]]
            kids = list(node.children[:self.ref]) + list(child.children) + list(node.children[self.ref + 1:])
            return node_of(q, [go(c, r) for c, r in zip(kids, q.refs)], what)

        return relabel_forward(result, derivation, special=special)

    def back_map(self, result: Change, derivation: Derivation) -> Derivation:
        """The inverse tree map: a node of `p[ref := x]` becomes a node of `p` over a node of `x`."""
        p, xs, lifted = self._lifted(result)
        which = {q.key: x for q, x in zip(lifted, xs)}
        what = f"{self.describe()}: back"

        def special(node: Derivation, go: Any) -> Derivation | None:
            x = which.get(node.production.key)
            if x is None:
                return None
            kids = [go(c) for c in node.children]
            r = len(x.refs)
            inner = node_of(x, kids[self.ref:self.ref + r], what)
            return node_of(p, kids[:self.ref] + [inner] + kids[self.ref + r:], what)

        return relabel_back(result, derivation, special=special)


def _keys(rules: dict[str, list[Any]]) -> list[ProductionKey]:
    return [(R, i) for R, alts in rules.items() for i in range(len(alts))]


@dataclass(frozen=True)
class Uninline(StructureChange):
    """Undo an inlining from its record: unmask `p` (and `X` if pruned), mask the lifted productions."""

    # VII.D23: the inlining's inverse
    recorded = (
        "PricedGrammars.Skeleton.InlineSite.inlineRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    record: InlineRecord

    def skeleton(self, grammar: Grammar) -> Skeleton:
        rec = self.record
        p = rec.production
        X = p.refs[rec.ref]
        check_result_of(self, grammar, rec.produced)
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for R in rec.rules:
            if R == X and rec.pruned:
                rules[R] = [production_entry(x.body, x) for x in rec.pruned]
                correspondence += [()] * len(rec.pruned)
                continue
            current = grammar.rule(R)
            rules[R] = []
            for q in current:
                if p.rule == R and p.index <= q.index < p.index + rec.lifted:
                    if q.index == p.index:
                        rules[R].append(production_entry(p.body, p))
                        correspondence.append(())
                    continue
                rules[R].append(production_entry(q.body, q))
                correspondence.append((grammar.production_positions[q.key],))
        return Skeleton(Grammar(rules, start=grammar.start), None, tuple(correspondence))

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`p` its recorded share, `R`'s others rescaled to their recorded total, `X` its recorded row."""
        rec = self.record
        p = rec.production
        g = skeleton.grammar
        m = np.empty(len(g.productions))
        others = np.zeros(len(g.productions), dtype=bool)
        pruned = iter(rec.pruned_row)
        for k, (q, origins) in enumerate(zip(g.productions, skeleton.correspondence)):
            if origins:
                m[k] = old.shares.array[origins[0]]
                others[k] = q.rule == p.rule
            else:
                m[k] = rec.share if q.key == p.key else next(pruned)
        if others.any():
            m[others] *= rec.others_total / m[others].sum()
        return m

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        rec = self.record
        pruned = iter(rec.pruned_charges)
        return np.array([
            old.charge.array[o[0]] if o else (rec.charge if q.key == rec.production.key else next(pruned))
            for q, o in zip(skeleton.grammar.productions, skeleton.correspondence)
        ])

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The logarithms of `fixed_charge`."""
        rec, logs = self.record, old.resolved_charge.absolute_logs
        pruned = iter(rec.log_pruned_charges)
        return np.array([
            logs[o[0]] if o else (rec.log_charge if q.key == rec.production.key else next(pruned))
            for q, o in zip(skeleton.grammar.productions, skeleton.correspondence)
        ])

    def inverse(self, record: Any) -> Inline:
        return Inline(self.record.production.key, self.record.ref)


# -- unit-production elimination (VII.41) -------------------------------------------------------------


def unit_relation(grammar: Grammar, marked: Iterable[ProductionKey]) -> dict[str, set[str]]:
    """`R ▷ X` when a marked production of `R` holds `X`; every marked production has one reference."""
    relation: dict[str, set[str]] = {R: set() for R in grammar.rules}
    for key in marked:
        p = grammar.production(*key)
        if len(p.refs) != 1:
            raise InvalidArgument(f"eliminate_units: {p.key} is not a production with one reference")
        relation[p.rule].add(p.refs[0])
    return relation


def unit_cycle(relation: dict[str, set[str]]) -> list[str] | None:
    """A cycle of the unit relation as a list of rules, or None when it is acyclic."""
    done: set[str] = set()
    for root in relation:
        if root in done:
            continue
        path, left = [root], [iter(sorted(relation[root]))]  # the rules being visited and what each still holds
        on_path = {root}
        while path:
            X = next(left[-1], None)
            if X is None:
                on_path.discard(path[-1])
                done.add(path.pop())
                left.pop()
            elif X in on_path:
                return path[path.index(X):] + [X]
            elif X not in done:
                path.append(X)
                on_path.add(X)
                left.append(iter(sorted(relation[X])))
    return None


def eliminate_units(
    priced: PricedGrammar | Grammar, marked: Iterable[ProductionKey], shares: Any = Keep(), new_charge: Any = None
) -> Change:
    """Unit-production elimination (VII.41): INLINE at marked one-reference productions until none is left.

    Returns one `Change` (a `Chain`): `.priced` is `G^U`, `.undo()` undoes every inlining in reverse
    order, and `.steps` (also by indexing, `change[-1]`) holds the inlinings in order. A `Grammar` is priced at the step
    charge and equal shares first.

    `shares` is the policy of the whole: KEEP (the default) and LAW hold at every step; equal shares or a vector of
    yours is for the final skeleton, applied at the last step, the steps before it at KEEP.

    Under a fixed positive charge each lifted production takes its value from `new_charge` (`{(rule, i): value}`,
    the key at the inlining that lifts it, or a function of the new `Production`), else the inlining is refused. Refused
    when the unit relation has a cycle: a unit cycle is a stay that no inlining removes (VII.41(d)).
    """
    start = priced.price() if isinstance(priced, Grammar) else pricing(priced, "eliminate_units")
    policy = share_policy(shares)
    between = between_steps(policy)
    current = start
    marks = set(production_keys(marked))
    cycle = unit_cycle(unit_relation(current.grammar, marks))
    if cycle is not None:
        raise Refused("eliminate_units: the unit relation has the cycle " + " ▷ ".join(cycle)
                      + "; a unit cycle is a stay that no inlining removes (VII.41(d))")
    values = NewCharge.read(new_charge, "eliminate_units", start)
    changes: list[Change] = []
    while marks:
        g = current.grammar
        holders = {key[0] for key in marks}  # the rules holding a marked production
        key = min((k for k in marks if g.production(*k).refs[0] not in holders),
                  key=lambda k: g.production_positions[k])
        # each step takes one mark away, so the step at the last mark is the last
        change = Inline(key, 0).apply(current, policy if len(marks) == 1 else between, values)
        # the lifted productions inline an unmarked X, so they are unmarked; the rest keep their marks
        marks = {new for new, old in change.correspondence.items() if old and old[0] in marks}
        changes.append(change)
        current = change.priced
    values.check_named()
    return chain(changes, start, policy)
