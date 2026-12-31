"""PRODUCT (VII.D19): two grammars along a synchronisation of their productions; re-rooting undoes it.

A *synchronisation* `𝔖` is a set of pairs `((R₁, i), (R₂, j))` of productions with the same number of
references, each with a reference bijection `σ` (reference `k` of `p₁` is matched with reference `σ[k]` of
`p₂`; the identity when not given). `Synchronisation.identity(g)` pairs every production of `g` with
itself. `GrammarProduct(second, sync)` applied to `G₁` builds `G₁ ⊗_Σ G₂`: the pair rules `(R₁, R₂)`
(named `R₁_x_R₂`) reached from `(s₁, s₂)`, at each the synchronised pairs, the child at reference `k` the pair
of `p₁`'s child there and `p₂`'s child at `σ[k]`; the body is `p₁`'s, its references renamed (tokens
are not modelled); the data `cost = 1 + cost(p₁) + cost(p₂)`, and the installed charge of a pair the sum of its
factors' charges (VII.34(b)), and the label whichever is set. It is restricted to its productive part;
refused, with that reason, exactly when the start pair is not productive: no synchronised pair of
derivations exists (VII.34(a)). The skeleton is built by `synchronised_skeleton` from the product
synchroniser (VII.D24; `build`), whose runs on a derivation of `G₁` are the derivations of `G₂`
synchronised with it (`PricedGrammars.Skeleton.Synchronization.nonempty_runEquiv_synced`):
several runs may sit over one `G₁` derivation, so forgetting the second factor is not injective.

Shares (VII.D20). KEEP has no rule for a product, so it hands on equal shares (the fallback). LAW is
the *product of experts* (VII.34(c)): the law of an independent pair drawn from the two pricings,
conditioned on being synchronised, with rows `P₁(p₁|R₁) P₂(p₂|R₂) Π_k Z(child_k) / Z(R₁, R₂)`, `Z` the
probability that independent draws from `R₁` and `R₂` are synchronised (the least fixed point, read
from zero); `Law()` installs the share vector the chart reads off it — the program's policy for
this chart-defined share vector — and `synchronisation_probability` reports `Z(s₁, s₂)`.

The record is the first factor with its shares and charge (VII.D22); `Reinstate(record)` re-roots at
the first factor's start with the first factor reinstated (VII.34(d)), and at KEEP returns it exactly
(VII.38(e)).

The projections (VII.34(a)): `Change.back` returns the pair `(τ₁, τ₂)`, `Change.forward` takes a
synchronised pair back to its derivation of the product.

## Implements
VII.D19, VII.D32, VII.34 (G77: (a) refused iff no synchronised pair exists, the projections a bijection onto the
synchronised pairs; (b) the charges add under every pair of families, the identity witness; (c) the product of experts; (d) the
inverse), the product and re-root rows of VII.D20, VII.38(a),(e).

## Scope
The charge of a pair `(p₁, p₂)` is the SUM of its factors' charges `γ₁(p₁) + γ₂(p₂)` under every pair of
families in force (data or fixed, the two factors possibly at different families; VII.D32, VII.D24,
VII.34(b), G77), so no `new_charge` is needed. At the step charge on both factors this equals the step
charge of the pair data `1 + cost(p₁) + cost(p₂)` and the product stays at the step charge; at another
data family φ it is `φ₁(data₁) + φ₂(data₂)`, not `φ(1 + c₁ + c₂)`, installed as a fixed positive charge
(the production's `cost` keeps the pair data). Under a component-supplied family (either factor) a new
base is solved on the product and the product of experts is read through the chart of its cut at that
frozen charge (VII.D3(b), `change.py`); with two different component families (or a component and a data
family) the first factor's component family is the one that re-bases (an implementation choice). A fixed
sum over a cut pricing is priced on the product's cut. Names `R₁_x_R₂` are primed if taken.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, replace
from typing import Any

import numpy as np

from .. import named
from .._frozen import set_frozen
from ..charge import ComponentCharge, Resolved, StepCharge
from ..derivation import Derivation
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Production, ProductionKey
from ..priced import PricedGrammar
from .automaton_product import DEFAULT_MAX_MEMORY, require_room, synchronised_skeleton
from .change import (
    TINY,
    Change,
    Skeleton,
    StructureChange,
    mapped,
    node_of,
    one_production,
    own_derivation,
    positions,
)
from .inline import merged_label
from .mask import conditioned_rows, log_conditioned_rows
from .policy import Keep, pricing
from .reinstate import Reinstate, SourceRecord


@dataclass(frozen=True)
class Synchronisation:
    """Pairs of productions `(key₁, key₂)`, each once and with a reference bijection `σ` (a tuple; identity if
    absent): VII.D19's `𝔖`, a set of pairs."""

    pairs: tuple[tuple[ProductionKey, ProductionKey, tuple[int, ...] | None], ...]

    def __init__(self, pairs: Iterable[Any]):
        out: dict[tuple[ProductionKey, ProductionKey], tuple[int, ...] | None] = {}
        for item in pairs:
            try:
                a, b, sigma = item if len(item) == 3 else (*item, None)
                pair = one_production(a, "a synchronisation"), one_production(b, "a synchronisation")
                sigma = None if sigma is None else positions(sigma, "a synchronisation's reference bijection")
            except (TypeError, ValueError):
                raise WrongType("a synchronisation is pairs ((rule, i), (rule, j)) of productions, each with an "
                                f"optional reference bijection (k_1, ..., k_r), got {item!r}") from None
            if pair in out:
                raise InvalidArgument(f"a synchronisation pairs two productions once, with one reference bijection; "
                                      f"{pair[0]} and {pair[1]} are paired twice")
            out[pair] = sigma
        set_frozen(self, pairs=tuple((a, b, sigma) for (a, b), sigma in out.items()))

    @classmethod
    def identity(cls, grammar: Grammar) -> "Synchronisation":
        """Every production paired with itself, references in order."""
        return cls((p.key, p.key) for p in grammar.productions)


@dataclass(frozen=True, eq=False)
class GrammarProduct(StructureChange):
    """`G₁ ⊗_Σ G₂` (VII.D19), applied to `G₁`; `second` is `G₂` priced, `sync` the synchronisation."""

    # VII.D23: a product along a synchronisation, from the first factor
    recorded = (
        "PricedGrammars.Skeleton.productRecorded",
    )

    second: PricedGrammar
    sync: Synchronisation
    max_productions: int | None = 1_000_000
    max_memory: float | None = DEFAULT_MAX_MEMORY

    def __post_init__(self) -> None:
        sync = self.sync if isinstance(self.sync, Synchronisation) else Synchronisation(self.sync)
        set_frozen(self, second=pricing(self.second, "product"), sync=sync)

    def several_inputs(self) -> tuple[PricedGrammar, ...]:
        return (self.second,)

    def build(self, g1: Grammar) -> tuple[Grammar, list[tuple[int, int]]]:
        """The product grammar and, per production, the positions of its two factors' productions (see
        `built`)."""
        new, triples = self.built(g1)
        return new, [(a, b) for a, b, _ in triples]

    def built(self, g1: Grammar) -> tuple[Grammar, list[tuple[int, int, tuple[int, ...]]]]:
        """The product grammar and, per production, the positions of its two factors' productions and the
        reference bijection `σ` of their pair.

        Built by `synchronised_skeleton` from the product synchroniser: the copies are the pairs
        `(R₁, R₂)` (the state of a copy is a rule of `G₂`), the labels of `p₁` at `(R₁, R₂)` the pairs
        `(p₂, σ)` of `𝔖` with `p₂` a production of `R₂`, the child at reference `k` the copy `(S_k, p₂`'s
        child at `σ[k])`, the surcharge `1 + cost(p₁) + cost(p₂)`; every label kept, from `(s₁, s₂)`.
        Its skeleton is the product's up to renaming.

        Lean: `PricedGrammars.Skeleton.Synchronization.synchronizer`,
        `PricedGrammars.Skeleton.Synchronization.product_skeletonIso_atStart`."""
        g2 = self.second.grammar
        at: dict[tuple[str, str], list[tuple[Production, tuple[Production, tuple[int, ...]]]]] = {}
        for a, b, sigma in self.sync.pairs:
            p1, p2 = g1.production(*a), g2.production(*b)
            r = len(p1.refs)
            sigma = tuple(range(r)) if sigma is None else sigma
            if len(p2.refs) != r or sorted(sigma) != list(range(r)):
                raise InvalidArgument(f"{self.describe()}: {a} and {b} are not synchronised by {sigma}")
            at.setdefault((p1.rule, p2.rule), []).append((p1, (p2, sigma)))
        start = (g1.start, g2.start)
        built = synchronised_skeleton(
            g1,
            labels=at.__getitem__,
            next=lambda copy, p1, label: tuple(label[0].refs[k] for k in label[1]),
            kept=None,
            start=start,
            copies=sorted(at, key=lambda k: (k != start, g1.rule_index(k[0]), g2.rule_index(k[1]))),
            name=lambda copy: f"{copy[0]}_x_{copy[1]}",
            data=lambda copy, p1, label: {"cost": 1.0 + p1.cost + label[0].cost,
                                          "label": merged_label(p1.label, label[0].label)},
            room=lambda productions, rules: require_room(self.describe(), productions, rules,
                                                         self.max_productions, self.max_memory),
            refused=f"{self.describe()}: no synchronised pair of derivations exists from {start}",
        )
        new = built.grammar
        return new, [(built.origin[q.key], g2.production_positions[built.label[q.key][0].key],
                      tuple(built.label[q.key][1])) for q in new.productions]

    def _pairs(self, g1: Grammar) -> dict[ProductionKey, tuple[int, int, tuple[int, ...]]]:
        """Per pair production: the positions of its two factors' productions and the reference bijection `σ`
        (reference `k` of the pair reads reference `σ[k]` of the second factor's production)."""
        new, triples = self.built(g1)
        return {q.key: t for q, t in zip(new.productions, triples)}

    def back_map(self, result: Change, derivation: Derivation) -> tuple[Derivation, Derivation]:
        """The two projections (VII.34(a)): the derivation of `G₁` (each pair's first production, the
        same references) and the derivation of `G₂` (each pair's second production, reference `σ[k]` holding
        the pair's child `k`); together a bijection onto the synchronised pairs."""
        g1, g2 = result.applied_to().grammar, self.second.grammar
        pairs = self._pairs(g1)
        what = f"{self.describe()}: back"

        own_derivation(derivation, result.priced.grammar, what)

        def first(node: Derivation, go: Any) -> Any:
            a, _, _ = pairs[node.production.key]
            return node_of(g1.productions[a], [go(c) for c in node.children], what)

        def second(node: Derivation, go: Any) -> Any:
            _, b, sigma = pairs[node.production.key]
            kids: list[Any] = [None] * len(sigma)
            for k, child in enumerate(node.children):
                kids[sigma[k]] = go(child)
            return node_of(g2.productions[b], kids, what)

        return mapped(first, derivation), mapped(second, derivation)

    def forward_map(self, result: Change, derivation: Any, **options: Any) -> Derivation:
        """The inverse of the projections: a synchronised pair `(τ₁, τ₂)` to its pair derivation
        (VII.34(a)); refused when the two are not synchronised."""
        if not (isinstance(derivation, tuple) and len(derivation) == 2):
            raise InvalidArgument(f"{self.describe()}: forward takes a pair (τ₁, τ₂) of derivations")
        g1, new = result.applied_to().grammar, result.priced.grammar
        g2 = self.second.grammar
        pairs = self._pairs(g1)
        table = {(q[0], g1.productions[a].key, g2.productions[b].key): (q, sigma)
                 for q, (a, b, sigma) in pairs.items()}
        what = f"{self.describe()}: forward"
        for tau, g in zip(derivation, (g1, g2)):
            own_derivation(tau, g, what)

        def step(t1: Derivation, t2: Derivation, rule: str, go: Any) -> Any:
            hit = table.get((rule, t1.production.key, t2.production.key))
            if hit is None:
                raise Refused(f"{what}: {t1.production.key} and {t2.production.key} are not synchronised at {rule!r}")
            q, sigma = hit
            prod = new.production(*q)
            return node_of(prod, [go(c, t2.children[sigma[k]], r)
                                  for k, (c, r) in enumerate(zip(t1.children, prod.refs))], what)

        return mapped(step, derivation[0], derivation[1], new.start)

    def skeleton(self, grammar: Grammar) -> Skeleton:
        new, pairs = self.build(grammar)
        record = SourceRecord(None, new.rules, tuple(a for a, _ in pairs), new)
        return Skeleton(new, record, tuple(() for _ in new.productions))

    def priced_record(self, record: SourceRecord, old: PricedGrammar) -> SourceRecord:
        return replace(record, source=old, change=self)

    def charge_plan(self, old: PricedGrammar, skeleton: Skeleton, new_charge: Any) -> tuple[Any, str]:
        """A pair `(p₁, p₂)` is charged `γ₁(p₁) + γ₂(p₂)` under every pair of families (VII.D32, VII.34(b)).

        Both factors at the step charge: the sum IS the step charge of the pair data `1 + cost(p₁) + cost(p₂)`,
        so the result stays at the step charge (carried). A component-supplied family (either factor) re-bases
        on the product (VII.D3(b)); when the two factors carry DIFFERENT component families, or a component
        family and a data family, the product re-bases with the first factor's component family (the first
        factor's when both are component families) — an implementation choice: VII.D32 says only that a
        component-supplied family re-bases. Otherwise (data families, equal or different, or fixed charges) the
        sums are installed as a fixed positive charge: for a data family φ the pair's charge is
        φ₁(data₁) + φ₂(data₂), not φ(1 + c₁ + c₂). A fixed charge on a cut pricing (a re-charged Diversity base)
        is priced on the product's cut, as `StructureChange.charge_plan` keeps `priced.cut`; when only one factor
        is a cut pricing the product is priced on its cut (an implementation choice, not a clause of the book)."""
        a, b = old.family, self.second.family
        for f in (a, b):
            if isinstance(f, ComponentCharge):
                return f, f.law_at_change
        if isinstance(a, StepCharge) and isinstance(b, StepCharge):
            return a, a.law_at_change
        gamma = self.fixed_charge(old, skeleton)
        if not (old.cut or self.second.cut) or np.all(gamma >= TINY):
            return Resolved(gamma, bool(old.cut or self.second.cut)), "fixed"
        logs = self.fixed_log_charge(old, skeleton)
        with np.errstate(under="ignore"):
            return Resolved(np.exp(logs), True, log_values=logs), "fixed"

    def carried_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The product of experts: `P₁ P₂ Π Z(children) / Z(R₁, R₂)` (VII.34(c))."""
        g = skeleton.grammar
        return conditioned_rows(g, self.pair_weights(old))

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`carried_law` in logarithms (no underflow)."""
        return log_conditioned_rows(skeleton.grammar, self.log_pair_weights(old))

    def log_pair_weights(self, old: PricedGrammar) -> np.ndarray:
        """`ln P₁(p₁|R₁) + ln P₂(p₂|R₂)` on every pair production."""
        _, pairs = self.build(old.grammar)
        L1, L2 = old.probabilities.log, self.second.probabilities.log
        return np.array([L1[a] + L2[b] for a, b in pairs])

    def pair_weights(self, old: PricedGrammar) -> np.ndarray:
        """`P₁(p₁|R₁) · P₂(p₂|R₂)` on every pair production."""
        _, pairs = self.build(old.grammar)
        P1, P2 = old.probabilities.array, self.second.probabilities.array
        return np.array([P1[a] * P2[b] for a, b in pairs])

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """A pair is charged the sum of its factors' charges, `γ₁(p₁) + γ₂(p₂)` (VII.34(b))."""
        _, pairs = self.build(old.grammar)
        return np.array([old.charge.array[a] + self.second.charge.array[b] for a, b in pairs])

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The logarithms of the pairs' charges."""
        _, pairs = self.build(old.grammar)
        first, second = old.resolved_charge.absolute_logs, self.second.resolved_charge.absolute_logs
        return np.array([np.logaddexp(first[a], second[b]) for a, b in pairs])

    def inverse(self, record: SourceRecord) -> Reinstate:
        """Re-root at the first factor's start, the first factor reinstated (VII.34(d))."""
        return Reinstate(record)


def synchronisation_probability(first: PricedGrammar, second: PricedGrammar, sync: Synchronisation) -> float:
    """`Z(s₁, s₂)`: the probability that independent draws from the two pricings are synchronised."""
    first = pricing(first, "synchronisation_probability")
    change = GrammarProduct(second, sync)
    g, _ = change.build(first.grammar)
    log_Z = named.log_tree_total(g, change.log_pair_weights(first), "the synchronised pairs", zero="allow").log
    return float(np.exp(min(log_Z[g.start_index], 0.0)))  # a probability: rounding capped at one


def product(first: PricedGrammar, second: PricedGrammar, sync: Any = None, shares: Any = Keep()):
    """PRODUCT `first ⊗_Σ second` (`GrammarProduct`); `sync` defaults to the identity when the two
    skeletons are equal; `shares=Law()` installs the product of experts."""
    first, second = pricing(first, "product"), pricing(second, "product")
    if sync is None:
        if first.grammar != second.grammar:
            raise InvalidArgument("product: give a synchronisation (the identity needs one skeleton)")
        sync = Synchronisation.identity(first.grammar)
    return GrammarProduct(second, sync).apply(first, shares)
