"""FACTOR (VII.D15): a production through a fresh rule.

`Factor((R, i), moved)` takes the production `p = (R, i)` and a nonempty set `moved` of its references
(positions among the references, from 0). A fresh rule `M` (named `R_f`, primed if taken) gets exactly one
production, holding the moved references; `p` is replaced, in place, by the *factored* production,
which holds the kept references and `M` once. Production data: the factored production keeps `p`'s
cost and label, `M`'s production carries zero cost and no label (one step under the step charge).
Tokens are not modelled (VII.7(d)); this module's choice: when no kept reference lies between the
first and the last moved one, that whole stretch of the body — tokens included — moves to `M` and
`⟨M⟩` stands where it was; otherwise only the moved references go to `M`, `⟨M⟩` at the first moved
reference's place, and every token stays: the factored production then spells its references in another order,
and so other words. Never refused (VII.27(a)).

Shares (VII.D20). KEEP: the factored production keeps `p`'s share; `M`'s one production has share one.
LAW: the law of `G` carried along the bijection — every row of `G` as it was, the factored production
at `P(p|R)`, `M`'s production at one — read off by the chart.

The record is the factored production's key, the position of the reference holding `M` and `p`'s charge: the
inverse is the inlining of `M` there (VII.27(d), `Inline`), and at KEEP the round trip returns the
priced grammar (VII.37(a));
when the moved stretch was taken whole, `G` itself.

## Implements
VII.D15, VII.27 (G60: (a) never refused, one node added per use; (b) the carried charge, the factored
production's charge equal to `p`'s when one reference moves or the family ignores the number of references; (d)
the inverse), the factor row of VII.D20, VII.37(a),(b).

The tree map (VII.27(a)): `Change.forward` sends a derivation of `G` to `G′`, every node of `p` becoming
the factored node with the fresh rule's node holding the moved children; `Change.back` is its inverse.
The altered rule is `R` (VII.35(d), locality: factor).

`binarize(priced, marked)` is FACTOR iterated on a body (VII.D15): each marked production
with more than two references is factored at its references after the first, through a fresh rule, and
the fresh production again while it holds more than two; the result is one `Chain` of `Factor` steps,
undone step by step. Not pricing-neutral (G60); Chomsky normal form is not re-established.

## Scope
Under a fixed positive charge the factored and fresh productions are new and take their values from
`new_charge` (else refused). Under a component-supplied family a new base is solved (VII.D3(b), `change.py`); VII.27(c)'s witness
is tested in `tests/test_diversity.py`.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, replace
from typing import Any

import numpy as np

from .._frozen import set_frozen
from ..derivation import Derivation
from ..errors import InvalidArgument
from ..grammar import Grammar, Production, ProductionKey, Ref
from ..priced import PricedGrammar
from .change import (
    Change,
    NewCharge,
    Skeleton,
    StructureChange,
    between_steps,
    chain,
    fresh_name,
    node_of,
    one_production,
    positions,
    production_entry,
    production_keys,
    relabel_back,
    relabel_forward,
)
from .inline import Inline
from .policy import Keep, pricing, share_policy


@dataclass(frozen=True)
class FactorRecord:
    """The factored production's key and the reference that holds the fresh rule: what the inlining
    back needs (VII.D2's data); beyond it `p`'s own charge, which a fixed charge has no family to recompute from."""

    factored: ProductionKey
    ref: int
    fresh: str
    charge: float | None = None
    log_charge: float | None = None


def split_body(p: Production, moved: frozenset[int]) -> tuple[list[Any], list[Any], int]:
    """The factored body (with a placeholder `None` for `⟨M⟩`), `M`'s body, and `⟨M⟩`'s position among the references."""
    positions = [k for k, s in enumerate(p.body) if isinstance(s, Ref)]  # body position of each reference
    first, last = positions[min(moved)], positions[max(moved)]
    whole = all(ref in moved for ref, pos in enumerate(positions) if first <= pos <= last)
    if whole:
        taken = set(range(first, last + 1))
    else:
        taken = {positions[ref] for ref in moved}
    kept = [None if k == first else s for k, s in enumerate(p.body) if k == first or k not in taken]
    fresh = [p.body[k] for k in sorted(taken)]
    ref = sum(1 for s in kept[: kept.index(None)] if isinstance(s, Ref))
    return kept, fresh, ref


@dataclass(frozen=True)
class Factor(StructureChange):
    """Factor the references `moved` of production `production = (R, i)` through a fresh rule (VII.D15)."""

    # VII.D23: the factoring
    recorded = (
        "PricedGrammars.Skeleton.Factoring.factorRecorded",
    )

    production: ProductionKey
    moved: frozenset[int]

    def __init__(self, production: ProductionKey, moved: Iterable[int]):
        set_frozen(self, production=one_production(production, "Factor"),
                   moved=frozenset(positions(moved, "Factor: the moved references")))

    def skeleton(self, grammar: Grammar) -> Skeleton:
        p = grammar.production(*self.production)
        if not self.moved or not all(k < len(p.refs) for k in self.moved):
            raise InvalidArgument(f"{self.describe()}: moved references {sorted(self.moved)} are not a "
                                  f"nonempty set of {p.key}'s {len(p.refs)} references")
        M = fresh_name(f"{p.rule}_f", lambda n: n in grammar.rule_positions)
        kept, fresh, ref = split_body(p, self.moved)
        factored = [Ref(M) if s is None else s for s in kept]
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for R in grammar.rules:
            rules[R] = []
            for q in grammar.rule(R):
                if q.key == p.key:
                    rules[R].append(production_entry(factored, p))
                    correspondence.append(())
                else:
                    rules[R].append(production_entry(q.body, q))
                    correspondence.append((grammar.production_positions[q.key],))
        rules[M] = [(fresh, {"cost": 0.0, "label": None})]
        correspondence.append(())
        record = FactorRecord(p.key, ref, M)
        return Skeleton(Grammar(rules, start=grammar.start), record, tuple(correspondence))

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The factored production keeps `p`'s share; `M`'s production has share one."""
        return self._carried(old, skeleton, old.shares.array, 1.0)

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Every row of `G`; the factored production at `P(p|R)`; `M`'s production at one."""
        return self._carried(old, skeleton, old.probabilities.log, 0.0)

    def _carried(self, old: PricedGrammar, skeleton: Skeleton, values: np.ndarray, fresh: float) -> np.ndarray:
        at_p = values[old.grammar.production_positions[self.production]]
        return np.array([
            values[o[0]] if o else (at_p if q.key == self.production else fresh)
            for q, o in zip(skeleton.grammar.productions, skeleton.correspondence)
        ])

    def priced_record(self, record: FactorRecord, old: PricedGrammar) -> FactorRecord:
        k = old.grammar.production_positions[self.production]
        return replace(record, charge=float(old.charge.array[k]), log_charge=float(old.resolved_charge.absolute_logs[k]))

    def inverse(self, record: FactorRecord) -> Inline:
        if record.charge is None:
            return Inline(record.factored, record.ref)
        return Inline(record.factored, record.ref, (record.charge,), (record.log_charge,))

    def altered(self, record: FactorRecord) -> frozenset[str]:
        """The factored rule `R` (VII.35(d), locality: factor)."""
        return frozenset({record.factored[0]})

    def forward_map(self, result: Change, derivation: Derivation, **options: Any) -> Derivation:
        """The tree map of VII.27(a): each node of `p` becomes the factored node, the fresh rule's node
        at the reference `record.ref` holding the moved children in order; one node added per use of `p`."""
        rec, new = result.record, result.priced.grammar
        factored, fresh = new.production(*rec.factored), new.production(rec.fresh, 0)
        moved = sorted(self.moved)
        what = f"{self.describe()}: forward"

        def special(node: Derivation, rule: str, go: Any) -> Derivation | None:
            if node.production.key != self.production:
                return None
            kept = [c for k, c in enumerate(node.children) if k not in self.moved]
            kept_refs = [r for k, r in enumerate(factored.refs) if k != rec.ref]
            mapped = [go(c, r) for c, r in zip(kept, kept_refs)]
            inner = node_of(fresh, [go(node.children[k], r) for k, r in zip(moved, fresh.refs)], what)
            return node_of(factored, mapped[:rec.ref] + [inner] + mapped[rec.ref:], what)

        return relabel_forward(result, derivation, special=special)

    def back_map(self, result: Change, derivation: Derivation) -> Derivation:
        """The inverse tree map: the factored node and its fresh child become one node of `p`."""
        rec, old = result.record, result.applied_to().grammar
        p = old.production(*self.production)
        moved = sorted(self.moved)
        what = f"{self.describe()}: back"

        def special(node: Derivation, go: Any) -> Derivation | None:
            if node.production.key != rec.factored:
                return None
            inner = node.children[rec.ref]
            kept = iter(go(c) for k, c in enumerate(node.children) if k != rec.ref)
            moved_children = dict(zip(moved, (go(c) for c in inner.children)))
            return node_of(p, [moved_children[k] if k in moved_children else next(kept)
                               for k in range(len(p.refs))], what)

        return relabel_back(result, derivation, special=special)


def binarize(priced: Any, marked: Any = None, shares: Any = Keep(), new_charge: Any = None) -> Change:
    """Binarization as iterated FACTOR (VII.D15): every marked production (default: every
    production with more than two references) is factored at its references after the first through a
    fresh rule, and that rule's production again while it holds more than two, so every production of
    the result holds at most two references. Returns one `Chain` of `Factor` steps (`undo()` inlines them
    back in reverse order). `shares` is the policy of the whole: KEEP (the default) and LAW hold at every step; equal
    shares or a vector of yours is for the final skeleton, applied at the last step, the steps before it at KEEP. Under a fixed
    positive charge each new production takes its value from `new_charge` (else refused).
    VII.27(a), applied once per step: never refused, one node added per factored reference beyond two."""
    start = pricing(priced, "binarize")
    policy = share_policy(shares)
    g = start.grammar
    keys = ([p.key for p in g.productions if len(p.refs) > 2] if marked is None
            else list(production_keys(marked)))
    values = NewCharge.read(new_charge, "binarize", start)
    count = sum(max(len(g.production(*key).refs) - 2, 0) for key in dict.fromkeys(keys))
    current, steps = start, []
    for key in dict.fromkeys(keys):
        r = len(current.grammar.production(*key).refs)
        while r > 2:
            last = len(steps) == count - 1
            step = Factor(key, range(1, r)).apply(current, policy if last else between_steps(policy), values)
            steps.append(step)
            current = step.priced
            key, r = (step.record.fresh, 0), r - 1
    values.check_named()
    return chain(steps, start, policy)
