"""MASK and UNMASK (VII.D8): forbid productions as a skeleton operation, and put them back.

A mask keeps every production but the masked ones, preconditions (a rule the start no longer reaches is
an orphan, pruned and reported in `Change.pruned`), reruns the productivity gate on what is left
(refused with the gate's reason when a rule the start still reaches is no longer productive, I.23(c)),
and re-solves at shares summing to the full production count over the survivors (G9). It is
never a zeroed probability: the masked productions are not in the new grammar at all.

Under KEEP the survivors keep their proportions, each altered row rescaled to its kept count (I.24
on a closed face). Under LAW the share vector is the one at which the new pricing is the old law
conditioned on using only kept productions (VII.D20; the conditional law's shares are read off by
the chart, so nothing is installed but shares).

The record (VII.D8, VII.D22) holds the rule order, the deleted productions at their original keys
with their bodies and data, the pruned rules, and, read off the priced grammar, the deleted
productions' shares (and fixed charges) and the survivors' share total at each altered row. UNMASK
reads it: the restored productions and rules take their recorded shares, the survivors keep their
proportions rescaled to their recorded total, so a mask followed by its unmask at KEEP returns the
original shares (VII.35(b)) and the original skeleton exactly (G59, VII.9(f)).

## Implements
VII.D8 (mask, unmask, orphans), VII.D20 / VII.D22 (keep rules, the share record),
VII.6(d) (the gate), VII.9(b),(f), VII.35(b),(c) (LAW for a mask; none for an unmask), VII.37(a);
G9, G32, G59, G78; I.35(e) (the conditioned law is the named law of the old rows on the support
skeleton, read through `named`).

*The restriction to the productive part* (VII.D8, VII.9(c)). `Restrict(productions)` masks the given
productions (none by default) and then, instead of refusing a rule the start still reaches that is no
longer productive, deletes every rule that is not productive with every production referencing one and
preconditions; it is refused only when the start is deleted (VII.6(d), VII.9(c)). On an admissible
grammar with nothing masked it is the identity. Its record is a mask's (the deleted productions with
their bodies, data and shares, the pruned rules), and `ReinstateRestriction` puts them back
(VII.38(a), the restriction; VII.42, restriction). Its keep rule and its law-keeping
vector are the mask's at the generating kept set (VII.35(a),(c), the restriction). Under
`keep_charge=True` it is read as a restriction of the charge too: the charge of `G` restricted to the
kept productions, no base solved (VII.9(e), VII.D3(b)).

The altered rules (VII.D23) of a mask and of a restriction are the surviving rules that lost a
production; below every rule reaching none of them KEEP and LAW agree (VII.35(d), locality: mask,
restriction).

## Scope
UNMASK applies only to the grammar its mask produced (any shares).
"""

from __future__ import annotations

import dataclasses
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field, replace
from typing import Any

import numpy as np

from .. import graph, named
from .._frozen import set_frozen
from ..errors import Refused
from ..grammar import Grammar, Production, ProductionKey
from ..priced import PricedGrammar
from ..systems import least_solution
from .change import Skeleton, StructureChange, check_result_of, production_entry, production_keys


@dataclass(frozen=True)
class Deleted:
    """One production a mask removed, at its original key; `share` and `charge` as they were, `log_charge` for a charge
    below the smallest double."""

    production: Production
    share: float | None = None
    charge: float | None = None
    log_charge: float | None = None


@dataclass(frozen=True)
class MaskRecord:
    """What UNMASK needs: the deleted productions with their bodies and data and the pruned rules
    (VII.D8's data), the share record (VII.D22). Beyond those: the rule order, so the pruned rules
    return at their places and UNMASK gives `G` itself; and the deleted productions' fixed charges,
    since a fixed charge has no family to recompute them from."""

    rules: tuple[str, ...]
    pruned: tuple[str, ...]
    deleted: tuple[Deleted, ...]
    produced: Grammar = field(repr=False)  # the masked grammar, the one the inverse applies to
    survivor_totals: Mapping[str, float] = field(default_factory=dict)

    @property
    def masked(self) -> tuple[ProductionKey, ...]:
        """The productions masked at rules that survived (the orphans' own come back with them)."""
        return tuple(d.production.key for d in self.deleted if d.production.rule not in self.pruned)


@dataclass(frozen=True)
class Mask(StructureChange):
    """Mask the productions `[(rule, i), ...]` (VII.D8)."""

    # VII.D23: a mask followed by preconditioning; also the lift's inverse
    recorded = (
        "PricedGrammars.Skeleton.maskRecorded",
        "PricedGrammars.BlockLift.liftRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    productions: tuple[ProductionKey, ...]

    def __init__(self, productions: Iterable[ProductionKey]):
        set_frozen(self, productions=production_keys(productions))

    def skeleton(self, grammar: Grammar) -> Skeleton:
        keep = np.ones(len(grammar.productions), dtype=bool)
        for rule, i in self.productions:
            keep[grammar.production_positions[grammar.production(rule, i).key]] = False
        new, positions = grammar.restricted(keep)
        kept = set(positions.tolist())
        deleted = tuple(Deleted(p) for k, p in enumerate(grammar.productions) if k not in kept)
        record = MaskRecord(grammar.rules, new.pruned, deleted, new)
        return Skeleton(new, record, tuple((int(k),) for k in positions))

    def instead(self, grammar: Grammar) -> str:
        try:
            Restrict(self.productions).kept_set(grammar)
        except Refused:
            return ""
        return (f"; to delete such a rule with every production that references it, apply "
                f"structure.Restrict({list(self.productions)!r})")

    def priced_record(self, record: MaskRecord, old: PricedGrammar) -> MaskRecord:
        logs = old.resolved_charge.absolute_logs
        deleted = tuple(
            Deleted(d.production, old.shares[d.production.key], old.charge[d.production.key],
                    float(logs[old.grammar.production_positions[d.production.key]]))
            for d in record.deleted
        )
        gone = {d.production.key for d in deleted}
        altered = {d.production.rule for d in deleted} - set(record.pruned)
        totals = {
            rule: float(sum(old.shares[p.key] for p in old.grammar.rule(rule) if p.key not in gone))
            for rule in altered
        }
        return dataclasses.replace(record, deleted=deleted, survivor_totals=totals)

    def carried_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The old law conditioned on using only kept productions, as rows on the survivors (I.31)."""
        with np.errstate(under="ignore"):
            return np.exp(self.carried_log_law(old, skeleton))

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`carried_law` in logarithms, read from the old law's logs (no underflow).

        The named law of the old law's rows with the masked productions at weight zero, read on its
        support skeleton — the mask's restriction itself (I.35(e)): its normaliser there is the kept
        probability `β`, its rows the conditioned rows.

        Lean: `PricedGrammars.TreeSystem.treeTotal_maskSub`, `PricedGrammars.Skeleton.keptProb_eq_treeTotal`,
        `PricedGrammars.Skeleton.mask_namedLaw_door`."""
        kept = np.asarray([origins[0] for origins in skeleton.correspondence])
        return log_conditioned_rows(skeleton.grammar, old.probabilities.log[kept])

    def inverse(self, record: MaskRecord) -> "Unmask":
        return Unmask(record)

    def altered(self, record: MaskRecord) -> frozenset[str]:
        """The surviving rules that lost a production (VII.35(d), locality: mask)."""
        return frozenset(d.production.rule for d in record.deleted if d.production.rule not in record.pruned)


@dataclass(frozen=True)
class Restrict(Mask):
    """Mask `productions` (none by default), then restrict to the productive part (VII.D8): every rule
    that is no longer productive is deleted with every production referencing one, then preconditioning;
    refused only when the start is deleted (VII.6(d), VII.9(c)). `keep_charge=True` keeps the charge
    of `G` restricted to the kept productions (a mask read as a restriction, VII.9(e))."""

    # VII.D23: the restriction to the productive part (a mask at the generating kept set, preconditioned)
    recorded = (
        "PricedGrammars.Skeleton.restrictionRecorded",
        "PricedGrammars.Skeleton.maskRecorded",
    )

    keep_charge: bool = False

    def __init__(self, productions: Iterable[ProductionKey] = (), keep_charge: bool = False):
        set_frozen(self,
                   productions=() if productions is None else production_keys(productions),
                   keep_charge=bool(keep_charge))

    def kept_set(self, grammar: Grammar) -> np.ndarray:
        """The kept productions: not masked, and referencing only rules that are still productive (the generating
        kept set of the masked grammar)."""
        keep = np.ones(len(grammar.productions), dtype=bool)
        for rule, i in self.productions:
            keep[grammar.production_positions[grammar.production(rule, i).key]] = False
        C = grammar.references()[np.flatnonzero(keep)]
        depth, _ = graph.productivity(C, grammar.prod_rule[keep], len(grammar.rules))
        productive = depth >= 0
        if not productive[grammar.start_index]:
            raise Refused(f"{self.describe()}: the start {grammar.start!r} is no longer productive, so the "
                          "restriction deletes it")
        refs_ok = np.asarray((grammar.references()[:, np.flatnonzero(~productive)]).sum(axis=1)).ravel() == 0
        return keep & refs_ok

    def skeleton(self, grammar: Grammar) -> Skeleton:
        keep = self.kept_set(grammar)
        new, positions = grammar.restricted(keep)
        kept = set(positions.tolist())
        deleted = tuple(Deleted(p) for k, p in enumerate(grammar.productions) if k not in kept)
        record = MaskRecord(grammar.rules, new.pruned, deleted, new)
        return Skeleton(new, record, tuple((int(k),) for k in positions))

    def charge_plan(self, priced: PricedGrammar, skeleton: Skeleton, new_charge: Any) -> tuple[Any, str]:
        """The family's charge on the result (VII.D3), or under `keep_charge` the charge of `G` restricted
        to the kept productions, no base solved (VII.9(e))."""
        if not self.keep_charge:
            return super().charge_plan(priced, skeleton, new_charge)
        kept = np.array([origin for (origin,) in skeleton.correspondence])
        return replace(priced.resolved_charge.restricted(kept), family=None), "fixed"

    def inverse(self, record: MaskRecord) -> "ReinstateRestriction":
        return ReinstateRestriction(record)

    def describe(self) -> str:
        """The change's name for messages."""
        return "Restrict"


def conditioned_rows(grammar: Grammar, Q: np.ndarray, rows: np.ndarray | None = None) -> np.ndarray:
    """`exp` of `log_conditioned_rows` at `ln Q` (see there)."""
    with np.errstate(divide="ignore"):
        log_Q = np.log(np.asarray(Q, dtype=float))
    with np.errstate(under="ignore"):
        return np.exp(log_conditioned_rows(grammar, log_Q, rows))


def log_conditioned_rows(grammar: Grammar, log_Q: np.ndarray, rows: np.ndarray | None = None) -> np.ndarray:
    """`Q(p) Π_S β_S^{c_p(S)} / β(R)` at the productions `rows` (all when None): the law `Q` given
    that a derivation uses only productions with `Q > 0`, as rows (`β` as in `kept_probabilities`).

    It is the named law (I.D21) of the weights `Q` — a law's rows, zero off the kept productions — with
    normaliser `β`: the normaliser and the rows are the steps of the named-law install
    (`named.log_tree_total`, `named.log_named_rows`, I.35), read in logarithms, so a mass `β` far below the
    smallest double — a deep grammar's — keeps its digits instead of dividing zero by zero. A rule with
    `β = 0` is allowed (its rows are not a law; a caller reads only rows where `β > 0`); an infinite `β`
    is refused ("normaliser infinite"), which a law's rows never give.

    The shares are read off these rows by the change's `Law()` policy through the chart. The size
    verdict is the bridge lemma's, not a check here: the old law is an admissible pricing, and each
    conditioning's named law has finite size from it — the mask
    (`PricedGrammars.Skeleton.mask_namedLaw_door`), the depth limit
    (`PricedGrammars.Skeleton.depth_namedLaw_door`), the constraint by an automaton
    (`PricedGrammars.Skeleton.TreeAutomaton.constrained_namedLaw_door`; the exact depth
    limit, `PricedGrammars.Skeleton.heightAutomaton_namedLaw_door`) and the product of
    experts (`PricedGrammars.Skeleton.Synchronization.expertRows_named_door`). The chart's
    sign check in `Law()` is defensive (an implementation choice): it can refuse only a law the
    floats cannot read.
    """
    log_Q = np.asarray(log_Q, dtype=float)
    beta = named.log_tree_total(grammar, log_Q, "the conditioned law", zero="allow")
    return named.log_named_rows(grammar, log_Q, beta.log, rows)


def kept_probabilities(grammar: Grammar, Q: np.ndarray) -> np.ndarray:
    """`β`, the least solution in `[0, 1]` of `β_R = Σ_p Q(p|R) Π_S β_S^{c_p(S)}` (`systems.least_solution`).

    `Q` is the old law with the masked productions at zero, so `β_R` is the probability that a
    derivation from `R` uses only kept productions (a measurement of the old law; nothing is
    installed); zero where every derivation from `R` uses a masked production.
    """
    with np.errstate(divide="ignore"):
        return least_solution(grammar, np.log(np.asarray(Q, dtype=float)))


@dataclass(frozen=True)
class Unmask(StructureChange):
    """Put back what a mask removed, from its record (VII.D8); the inverse of `Mask`."""

    # VII.D23: the unmask (without and with pruned rules), as a change of its own and as the mask's inverse
    recorded = (
        "PricedGrammars.ChangeRecord.unmaskRecorded",
        "PricedGrammars.MaskOrphanRecord.unmaskOrphansRecorded",
        "PricedGrammars.Skeleton.maskRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    record: MaskRecord

    def skeleton(self, grammar: Grammar) -> Skeleton:
        rec = self.record
        check_result_of(self, grammar, rec.produced)
        restored = {d.production.key: d.production for d in rec.deleted}
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for rule in rec.rules:
            survivors = iter(grammar.rule(rule) if rule in grammar.rule_positions else ())
            size = len(grammar.rule(rule)) if rule in grammar.rule_positions else 0
            size += sum(1 for key in restored if key[0] == rule)
            rules[rule] = []
            for i in range(size):
                if (rule, i) in restored:
                    p, origin = restored[(rule, i)], ()
                else:
                    p = next(survivors)
                    origin = (grammar.production_positions[p.key],)
                rules[rule].append(production_entry(p.body, p))
                correspondence.append(origin)
        return Skeleton(Grammar(rules, start=grammar.start), None, tuple(correspondence))

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Restored productions take their recorded shares; survivors keep their proportions, rescaled
        to their recorded total (VII.D20)."""
        recorded = {d.production.key: d.share for d in self.record.deleted}
        m = np.array([
            old.shares.array[origins[0]] if origins else recorded[p.key]
            for p, origins in zip(skeleton.grammar.productions, skeleton.correspondence)
        ])
        for rule, total in self.record.survivor_totals.items():
            survivors = np.array([
                bool(origins) and p.rule == rule
                for p, origins in zip(skeleton.grammar.productions, skeleton.correspondence)
            ])
            m[survivors] *= total / m[survivors].sum()
        return m

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        recorded = {d.production.key: d.charge for d in self.record.deleted}
        return np.array([
            old.charge.array[origins[0]] if origins else recorded[p.key]
            for p, origins in zip(skeleton.grammar.productions, skeleton.correspondence)
        ])

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The logarithms of `fixed_charge`: the old pricing's, and the record's at the productions that return."""
        logs = super().fixed_log_charge(old, skeleton)
        recorded = {d.production.key: d.log_charge for d in self.record.deleted}
        return np.array([x if origins or recorded[p.key] is None else recorded[p.key] for x, p, origins in
                         zip(logs, skeleton.grammar.productions, skeleton.correspondence)])

    def inverse(self, record: Any) -> Mask:
        return Mask(self.record.masked)

    def altered(self, record: Any) -> frozenset[str]:
        """The rules that regain productions (the mask's altered rules, read in the masked grammar)."""
        return frozenset(d.production.rule for d in self.record.deleted
                         if d.production.rule not in self.record.pruned)


@dataclass(frozen=True)
class ReinstateRestriction(Unmask):
    """Put back what a restriction deleted, from its record (VII.D8): the deleted productions at their
    places and the deleted rules with their productions; at KEEP the recorded shares
    (VII.38(a), the restriction; VII.42, restriction). The inverse of `Restrict`."""

    # VII.D23: the restriction's inverse, the reinstatement from the restriction record
    recorded = (
        "PricedGrammars.ChangeRecord.reinstate",
        "PricedGrammars.Skeleton.restrictionRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    def inverse(self, record: Any) -> Restrict:
        return Restrict(self.record.masked)
