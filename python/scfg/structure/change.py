"""STRUCTURE CHANGE: the shared act, the `Change` it returns, and the share policies (VII.D2, VII.D20).

Every structure change is the same four steps (VII.D2); only the first differs between
changes, so only the first is written per change:

1. **change the skeleton**: the concrete change's `skeleton(grammar)` builds the new grammar through
   `Grammar`'s constructor, so preconditioning and the gate run once, on the result. A
   result that fails the gate is refused here with `Refused` and the gate's reason (G32);
2. **charge the new grammar by the family** (VII.D3), nothing carried from the old one: the family
   resolves itself on the new grammar (`charge.resolve`), and the `Change` records which law that
   was (`charging`, the family's `law_at_change`, or "fixed"):
   - a `DataCharge` maps its `of` over the new productions' content (the CARRIED law: a copy has its
     original's content, hence its value);
   - a `ComponentCharge` is RE-BASED (VII.D3(b)): a new base is solved once on the new skeleton's
     cut at equal shares and frozen (`ComponentCharge.resolve`); the policy's shares (`Law()`
     included, through the chart of the cut skeleton, I.22) and the re-solve read that frozen charge,
     and the result is a cut pricing (II.D13) carrying the family;
   - a fixed positive charge (no family: an array, a re-charge) is carried along the change's
     production correspondence (VII.D16): each new production takes the value of the old productions
     it comes from, which must agree (a merge identifies only productions of one value); a production
     the correspondence pairs with nothing (a lifted production, a fresh start, a fresh rule's
     production) has no value under a fixed charge, so the caller gives it: `apply(...,
     new_charge={(rule, i): value})` (or a function of the new `Production`); without it the change
     is refused with a reason naming that option. Every change treats a fixed charge this way;
3. **hand on the shares of the caller's policy** (VII.D20, G78): `Keep()` (the default), `Law()`,
   `Equal()` or `Given(shares)`. A grammar at one of the program's own bases (`priced.base` is the
   `Base` recipe that built it) is handed that base recomputed on the new skeleton under `Keep()`
   (VII.D20): the base is a function of the skeleton, so there is no brought law to keep. A change of
   several grammars recomputes a base only when every one carries that same base;
4. **re-solve**, warm-started from the carried solved charges (G36): each new rule starts from the
   solved charge of the old rule its productions come from (zero for a fresh rule).

The result is a `Change`: the new priced grammar, the record (the data the inverse needs,
VII.D2, VII.D22), the production correspondence, and `inverse()` / `undo()`.

## How to add a change

Write a small frozen dataclass subclassing `StructureChange` in its own module under `structure/`:

- `skeleton(grammar) -> Skeleton(grammar, record, correspondence)`: the new grammar, the record, and
  for each new production (in `grammar.productions` order) the tuple of positions of the old
  productions it comes from (VII.D16; `()` for a new production). Build the grammar with
  `Grammar(rules, start=...)` so the gate runs; never touch shares or charges here.
- `inverse(record) -> StructureChange`: the change that undoes this one from its record.
- optional `keep(old, skeleton) -> array`: the keep rule (VII.D20), one share per new production
  BEFORE row rescaling (the framework rescales every row to its production count). The default
  carries each production's share along the correspondence (one origin: its share; several that
  agree: that share, a row where they disagree: equal shares) and enters a new production at one.
  `log_keep` in its place gives the logarithms, where a share can pass the smallest double.
- optional `several_inputs()`: the further priced grammars the change holds, when it joins several.
- optional `forward_map` / `back_map`, `forward_options`, `onto`: the derivation map where it is not the
  relabelling the correspondence reads, the keywords it takes, and whether an injection reaches every derivation.
- optional `carried_law(old, skeleton) -> array | None`: the law of the old grammar carried along the
  change's derivation map, as rows on the new grammar; `Law()` installs the share vector the inverse
  chart reads off it (I.21). The default is None: no law-keeping vector, and `Law()` is refused with
  `no_law` as the reason.
- optional `priced_record(record, old) -> record`: add to the record what only the priced grammar
  knows (the share record of VII.D22, the values of a fixed charge on what the change deletes).
- optional `fixed_charge(old, skeleton) -> array`: override the carrying of a fixed charge (NaN
  where a production has no value; the framework fills those from `new_charge` or refuses).
- optional `settle(result, old, skeleton, shares) -> PricedGrammar`: a last share choice made on the
  priced result (the union's start row realising a mixture, read off the result's solved charges).

Then export it from `structure/__init__.py`, give it a layer in `tests/test_layers.py`, and test
its round trip (`change.undo().priced` against the original) on the battery.

## The Lean contract (VII.D23, VII.42)
Every concrete change is a recorded change (`PricedGrammars.Skeleton.RecordedChange`);
its class attribute `recorded` names the Lean instance(s) it is, in full (checked to resolve by
`tests/test_structure_recorded.py`). The guarantees proved once on that contract are what this
module's act relies on:

- `apply`: for a change that is not refused, under its standing clauses (`KeepStanding`,
  `LawStanding`) at a share vector and a positive charge, every policy that hands on a vector hands on
  a share vector at which the new grammar prices safely; KEEP and EQUAL always hand one on, GIVEN
  exactly the share vectors (`PricedGrammars.Skeleton.RecordedChange.offer_safe`);
- `_warm_start` (G36): unaffected rules keep their solved charges, and the FAIR iteration from the
  carried state converges (`PricedGrammars.Skeleton.RecordedChange.warmStart`; once some
  rule's solved charge grows the carried state is not a supersolution); the solver uses the carried
  state as the warm start of its Newton–policy solve, made a checked supersolution first
  (`PricedGrammars.GrammarChange.certifiedWarmStart`);
- `Change.undo`: the charge, the solved charges and the pricing at equal shares return along the
  inverse's isomorphism (`PricedGrammars.Skeleton.RecordedChange.undo_pricing`), and a
  round trip that hands back the shares returns the solved charges and the pricing output
  (`PricedGrammars.Skeleton.RecordedChange.roundTrip_pricing`);
- the default keep rule (`along`): KEEP and LAW agree below every rule that reaches no altered rule,
  given the change's locality data
  (`PricedGrammars.Skeleton.RecordedChange.keep_eq_law_off_altered`);
- `Steps`, the composite (`PricedGrammars.Skeleton.RecordedChange.comp`): KEEP round
  trips compose (`PricedGrammars.Skeleton.RecordedChange.comp_roundTrip_keep`); at LAW the
  composite offers the second leg's law vector taken at the first leg's
  (`PricedGrammars.Skeleton.RecordedChange.compLaw`,
  `PricedGrammars.Skeleton.RecordedChange.compLaw_offer_law`), a LAW round trip on each leg
  returns the shares for the composite
  (`PricedGrammars.Skeleton.RecordedChange.compLaw_roundTrip_law`,
  `PricedGrammars.Skeleton.RecordedChange.compLaw_roundTrip_law_pricing`), and KEEP and LAW
  agree off the altered rules for the composite
  (`PricedGrammars.Skeleton.RecordedChange.compLaw_keep_eq_law_off_altered`) (VII.42(f), VII.42′).

The Lean defines a composite's inverse as steps only at the composite's own output, which is the only
place `Change.undo` applies it. The altered rules
(`PricedGrammars.Skeleton.RecordedChange.altered`) are defined per instance, in the Lean and here
(`StructureChange.altered`): the correspondence does not determine them (a duplication alters
only the duplicated rule, though every rule referencing it gets new productions).

## Implements
VII.D2 (the act once), I.D6 (shares summing to the production counts),
VII.D3 (carried / re-based), VII.D16 (the production correspondence), VII.D20 (KEEP, LAW, EQUAL,
GIVEN), VII.D22 (records hold shares), VII.6 / G32 (refusal at the gate), VII.35 / G78 (every
policy a share vector), G36 (warm start).

## What a change presents (VII.D2(iii), VII.D16, VII.D23)
- `Change.emphasis()`: the emphasis `h = ln(γ′(p′)/γ(p))` at every corresponding pair (VII.D16; the book's theorems
  VII.28(a)–(c)); at a merge image whose members' charges differ, the per-member readings; at a new
  production the charge `γ′(p′)` reported in place of `h`. `recharge_emphasis(p, q)` is the re-charge
  instance on one skeleton (VII.28(c)). A measurement: nothing is installed.
- `Change.forward(τ)` / `Change.back(τ′)`: the change's derivation map, where it has one (VII.D2(iii);
  the bijections of VII.25(b), VII.26(a), VII.27(a), VII.32(a), VII.33(a), VII.34(a), the
  expand map of VII.7(e)). The default reads the production correspondence: `back` relabels every
  node to the one old production its production comes from; `forward` reads a derivation of `G` from the
  new start down, each node to the one production of the rule it sits at that comes from its production.
  A change whose map is not a relabelling (a lift's expand, a factoring, a grouping, an inlining, a
  merge, a union, a constraint, a product) overrides `forward_map` / `back_map`. `carry_corpus` carries
  a corpus along `forward` (`𝒟′ := 𝒳(𝒟)`, VII.D2(iii)).
- `Change.divergence(direction, policy)`: II.28's divergence between the law of `G′` and the law of `G` read through
  the change's derivation map (VII.28(d)): on `G′` for a bijection or a reading on the new skeleton, on `G` for an
  injection (a mask, CONSTRAIN, a depth limit), refused for the changes VII.28(d) reads through another map.
- `Change.altered`: the rules of `G` whose rows the change alters (VII.D23; VII.35(d), VII.42(d)),
  `StructureChange.altered(record)` per change (None where the change does not state them);
  `Change.rule_map` (each new rule to the old rules it carries) and `Change.unaltered_rules()` (the new
  rules carrying only old rules that reach no altered rule), where KEEP and LAW agree (VII.42(d)).

## Scope
Under a `ComponentCharge` the new base is solved at equal shares on the new skeleton's cut and frozen
before the shares are chosen (VII.D3(b)). A fixed charge on a cut pricing (a re-charged Diversity base)
is carried and priced on the new skeleton's cut. A mask read as a restriction (a closed face, IV.20(d))
is not a structure change; the restriction to the productive part (VII.D8) is `mask.Restrict`.
A change of several inputs presents its maps on its first input (the `source` of its `Change`).
"""

from __future__ import annotations

import abc
import math
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any, ClassVar

import numpy as np

from ..charge import Resolved, resolve
from ..derivation import Derivation
from ..errors import InvalidArgument, NotProductive, Refused, WrongType
from ..grammar import Grammar, ProductionKey
from ..named import log_tree_total
from ..priced import PricedGrammar, price, price_later, priced_of
from ..sample import whole_number
from .derivation_maps import (
    carry_corpus,
    forward_table,
    mapped,
    node_of,
    own_derivation,
    relabel_back,
    relabel_forward,
)
from .emphasis import EMPHASIS_ATOL, Emphasis, emphasis_along, recharge_emphasis
from .policy import Keep, Law, SharePolicy, share_policy

__all__ = [
    # the shared act and its result (this module)
    "AGREE_RTOL", "Chain", "Change", "Skeleton", "Steps", "StructureChange", "chain",
    # the helpers the concrete changes share (this module)
    "along", "between_steps", "check_result_of", "fresh_name", "log_law_along", "one_production", "positions",
    "production_entry", "production_keys", "rules_reached", "rules_reaching", "NewCharge", "with_new_charge",
    # the emphasis (`emphasis`)
    "EMPHASIS_ATOL", "Emphasis", "emphasis_along", "recharge_emphasis",
    # the derivation maps (`derivation_maps`)
    "carry_corpus", "forward_table", "mapped", "node_of", "own_derivation", "relabel_back", "relabel_forward",
]

TINY = float(np.finfo(float).tiny)  # the smallest normal double: below it a charge is carried by its logarithm
AGREE_RTOL = 1e-9  # implementation choice: "the origins agree" to floating point, not a Lean clause


@dataclass(frozen=True)
class Skeleton:
    """What a concrete change builds: the new grammar, its record, and the production correspondence.

    `correspondence[k]` holds, for production `k` of `grammar`, the positions in the old grammar of
    the productions it comes from (VII.D16): one for a copy or a kept production, several for a
    merge image, none for a new production.
    """

    grammar: Grammar
    record: Any
    correspondence: tuple[tuple[int, ...], ...]


# -- the change and its result ------------------------------------------------------------------------


@dataclass(frozen=True, eq=False)
class Change:
    """The result of a structure change: the new priced grammar and what undoes it.

    - `priced`: the new priced grammar (charged, shares handed on, re-solved);
    - `record`: the data the inverse needs (VII.D2, VII.D22);
    - `change`: the `StructureChange` applied; `policy`: the share policy used;
    - `correspondence`: `{new (rule, i): tuple of old (rule, i)}` (VII.D16; `()` for a new production);
    - `charging`: how the new grammar was charged (VII.D3): the family's `law_at_change`
      ("carried" for a data charge, "re-based" for a component charge), or "fixed" for a fixed
      positive charge carried along the correspondence (VII.D16);
    - `pruned`: the rules the gate pruned from the result (a mask's orphans);
    - `source`: the priced grammar the change was applied to (its first input), read by the emphasis
      and the derivation maps.
    """

    change: "StructureChange"
    priced: PricedGrammar
    record: Any
    correspondence: Mapping[ProductionKey, tuple[ProductionKey, ...]]
    policy: SharePolicy
    charging: str = "carried"
    source: PricedGrammar | None = None

    @property
    def grammar(self) -> Grammar:
        """The new skeleton, `priced.grammar`."""
        return self.priced.grammar

    @property
    def pruned(self) -> tuple[str, ...]:
        """The rules the gate pruned from the result."""
        return self.priced.grammar.pruned

    def inverse(self) -> "StructureChange":
        """The change that undoes this one, read from the record (VII.13)."""
        return self.change.inverse(self.record)

    def undo(self, shares: Any = Keep(), new_charge: Any = None) -> "Change":
        """The change undone: its inverse applied to `priced`, as a new `Change` whose `.priced` is on the original
        skeleton at the original charge. A fixed charge comes back from the record; `new_charge` (as in
        `StructureChange.apply`) gives a production the undo puts back another value.

        The original shares come back too, and with them the solved charges and the pricing, when the change was made
        at `Keep()` and is undone at `Keep()`, the defaults, wherever VII.37 and VII.38 say so. A change made at `Law()`,
        `Equal()` or a vector of yours has moved the shares, and the undo carries back the moved ones. The original
        pricing itself, whatever the policy was, is `applied_to()`. Undoing the undo applies the change again, at `Keep()`
        by default.

        Lean: `PricedGrammars.Skeleton.RecordedChange.undo_pricing` (the charge, the solved charges and the pricing at
        equal shares return) and `PricedGrammars.Skeleton.RecordedChange.roundTrip_pricing` (a round trip that hands
        back the shares returns the pricing, VII.42(b),(c))."""
        return self.inverse().apply(self.priced, shares, new_charge)

    def __repr__(self) -> str:
        return f"<Change {self.change.describe()}: {self.priced!r}>"

    # -- what the change presents (VII.D2(iii), VII.D16, VII.D23) -------------------------------------

    def applied_to(self) -> PricedGrammar:
        """The priced grammar the change was applied to (`source`); `InvalidArgument` when this Change does
        not hold it. What every change's own readings (its maps forward and back, its record) read."""
        if self.source is None:
            raise InvalidArgument(f"{self.change.describe()}: this Change does not hold the grammar it was "
                                  "applied to")
        return self.source

    def emphasis(self) -> "Emphasis":
        """The emphasis of the change (VII.D16): `h(p′) = ln(γ′(p′)/γ(p))` at every corresponding pair,
        `γ` the charge of the grammar the change was applied to and `γ′` the charge of the result
        (VII.28(a)–(c)). At a production with several origins (a merge image) one value when the members'
        charges agree, else the per-member readings; at a new production the charge `γ′(p′)` is reported
        in place of `h`. A measurement: nothing is installed."""
        return emphasis_along(self.correspondence, self.applied_to().charge, self.priced.charge)

    def forward(self, derivation: Derivation, **options: Any) -> Derivation:
        """The change's derivation map, a derivation of `G` to one of `G′` (VII.D2(iii)): the tree map of
        a refinement, the embedding of a lift, the bijection of a factoring, a grouping, an inlining, a
        constraint or a depth limit (VII.25(b), VII.26(a), VII.27(a), VII.32(a), VII.33(a)).
        Refused when the derivation has no image (it uses a masked production, the automaton rejects it,
        it is higher than the bound). Options: `label=` at an annotation, `summand=` at a union
        (`StructureChange.forward_options`)."""
        unknown = sorted(set(options) - set(self.change.forward_options))
        if unknown:
            raise _no_such_option(self.change.describe(), unknown, self.change.forward_options)
        return self.change.forward_map(self, derivation, **options)

    def back(self, derivation: Derivation) -> Any:
        """The way back, a derivation of `G′` to one of `G`: forgetting copies, values, states or depths,
        a lift's expand map `ex_ℬ` (VII.7(e)), the inverse bijection of a factoring, a grouping or an
        inlining; a product's two projections (VII.34(a)) as a pair. Refused where the derivation has
        no preimage (it uses a production the change added)."""
        return self.change.back_map(self, derivation)

    def divergence(self, direction: str = "forward", policy: Any = None, start: str | None = None) -> float:
        """How far the law of the result `G′` is from the law of the original `G`, in nats: II.28's divergence, a
        derivation of one coded by the other through the change's derivation map (VII.28(d)).

        `direction="forward"` draws from `G′` and codes by `G`: `𝔼_{τ′∼P′}[ln P′(τ′)/P(map(τ′))]`; `"back"` draws from
        `G` and codes by `G′`. `policy` is the share policy of `G′`'s law: by default the one this change was applied
        with, and another re-applies the change at it. `start` is the rule of `G′` the derivations are drawn from, by
        default its start; the law of `G` is then read from the rule of `G` that `start` copies. The value is `≥ 0`
        and may be `inf`.

        How each change is read:
        - a duplication, a split, a merge, FACTOR, GROUP, INLINE (the map is a bijection of derivations): the
          divergence, on `G′`, between its law and the law of `G` carried along the map. Zero in both orders where the
          change moves nothing.
        - an annotation and FORGET: also on `G′`, against the law at the one share vector that reproduces `G`'s
          (VII.3(b)–(d)).
        - a mask, a restriction, CONSTRAIN, a depth limit (the derivations of `G′` are a part `I` of those of `G`):
          `forward` is the divergence from the law of `G` given `I`, plus `−ln P_G(I)`, so it is `−ln P_G(I)` at
          `Law()`; `back` is `inf` when `P_G(I) < 1`. Both `I` and its probability are read from `start`.
        - a union, read through the root it prepends (`union.union_divergence`): `back` is `−ln ν_1` at KEEP, `ν_1`
          the probability of the first summand, and `forward` is `inf` when there is another summand. From a rule
          of the first summand there is no root to read, and both are the divergence between the rows.

        Refused for a change that is read another way: a lift (`lift.LiftDivergence`), a product (each factor
        through its projection), a composition (`union.context_divergence`), a chain (each step's `divergence`); and
        where no share vector keeps the law of `G`. A measurement: nothing is installed.

        Lean, the cells of VII.28(d): `PricedGrammars.Book.ChapterVII.duplicate_pricing_divergence`,
        `PricedGrammars.Book.ChapterVII.bisimulation_pricing_divergence`,
        `PricedGrammars.Book.ChapterVII.replicate_law_divergence`,
        `PricedGrammars.Book.ChapterVII.unionGraph_summand_divergence`,
        `PricedGrammars.Book.ChapterVII.composeGraph_contextLaw_treeDivergence`. The readings of a mask, CONSTRAIN, a
        depth limit, FACTOR, GROUP and INLINE are elementary and are not theorems of the book.
        """
        from .. import measure
        from .constrain import log_base_rows

        if direction not in ("forward", "back"):
            raise InvalidArgument(f"divergence: direction is 'forward' or 'back', got {direction!r}")
        if isinstance(self, Chain):
            raise Refused(f"{self.change.describe()}: a chain is read step by step (each step's `divergence`)")
        reading = _divergence_reading(self.change)
        if reading == "through the root":
            from .union import union_divergence
            return union_divergence(self if policy is None else self._at(policy), direction, start)
        if reading is None:
            raise Refused(f"{self.change.describe()}: VII.28(d) reads this change through another map "
                          "(a lift by `lift.LiftDivergence`, a product on each factor, a "
                          "composition on its contexts by `union.context_divergence`); no divergence through a "
                          "derivation map here")
        source = self.applied_to()
        new = (self if policy is None else self._at(policy)).priced
        start = new.grammar.start if start is None else start
        at = new.grammar.rule_index(start)
        skeleton = self.change.skeleton(source.grammar)
        log_m = Law().shares(self.change, source, skeleton, new.resolved_charge)
        carried = price(new.grammar, new.resolved_charge, log_m)
        if direction == "forward":
            value = float(measure.divergence(new, carried, start))
        else:
            value = float(measure.divergence(carried, new, start))
        if reading != "injection":
            return value
        if direction == "back":
            return value if self.change.onto(self, start) else math.inf
        # ln P_G(I): the mass, under the rows of G, of the derivations of G′ from `start`
        log_image = log_tree_total(new.grammar, log_base_rows(source, skeleton), "the image", zero="allow").log[at]
        return value - min(float(log_image), 0.0)

    def _at(self, policy: Any) -> "Change":
        """This change applied again at `policy`; under a fixed charge its new productions keep their values."""
        values = None if self.priced.family is not None else lambda q: float(self.priced.charge[q.key])
        return self.change.apply(self.applied_to(), policy, values)

    @property
    def rule_map(self) -> Mapping[str, tuple[str, ...]]:
        """Each rule of `G′` to the rules of `G` it carries (VII.D23's rule map): the rules of the old
        productions its productions come from; `()` at a new rule."""
        out: dict[str, tuple[str, ...]] = {}
        for key, origins in self.correspondence.items():
            out[key[0]] = tuple(dict.fromkeys(out.get(key[0], ()) + tuple(o[0] for o in origins)))
        return out

    @property
    def altered(self) -> frozenset[str] | None:
        """The rules of `G` whose rows the change alters (VII.D23); None where the change does not state
        them."""
        return self.change.altered(self.record)

    def unaltered_rules(self) -> tuple[str, ...]:
        """The rules of `G′` that carry at least one rule of `G` and only rules of `G` from which no
        altered rule is reachable: below them KEEP and LAW agree (VII.35(d), VII.42(d))."""
        altered = self.altered
        if altered is None:
            raise Refused(f"{self.change.describe()}: the change does not state its altered rules")
        reaching = rules_reaching(self.applied_to().grammar, altered)
        return tuple(R for R, carried in self.rule_map.items()
                     if carried and not any(c in reaching for c in carried))


@dataclass(frozen=True, eq=False, repr=False)
class Chain(Change):
    """Several changes applied one after another, held as one `Change` (e.g. `eliminate_units`).

    `priced` is the last step's result, `record` the steps' records in order, `correspondence` the
    composed one (each final production to the original productions it comes from), and `undo()`
    undoes every step in reverse order. `steps` holds the `Change` of each step
    (`chain.steps[-1].priced is chain.priced`); the pricing between two steps is solved when it is first read, unless
    the policy or a component family needs it.
    """

    steps: tuple[Change, ...] = ()

    def forward(self, derivation: Derivation, **options: Any) -> Derivation:
        """Each step's derivation map in order (the composite's map, VII.D23); an option goes to the steps that
        take it."""
        taken = {name for step in self.steps for name in step.change.forward_options}
        unknown = sorted(set(options) - taken)
        if unknown:
            raise _no_such_option(self.change.describe(), unknown, sorted(taken))
        for step in self.steps:
            derivation = step.forward(derivation, **{k: v for k, v in options.items() if k in step.change.forward_options})
        return derivation

    def back(self, derivation: Derivation) -> Any:
        """Each step's way back, in reverse order."""
        for step in reversed(self.steps):
            derivation = step.back(derivation)
        return derivation

    @property
    def altered(self) -> frozenset[str] | None:
        """The composite's altered rules (VII.D23): the first step's, with the rules of `G` that the later
        steps' altered rules carry back through the earlier steps' rule maps."""
        out: set[str] = set()
        for k, step in enumerate(self.steps):
            altered = step.altered
            if altered is None:
                return None
            names = set(altered)
            for earlier in reversed(self.steps[:k]):
                rmap = earlier.rule_map
                names = {o for R in names for o in rmap.get(R, ())}
            out |= names
        return frozenset(out)


def _no_such_option(what: str, unknown: Any, taken: Any) -> InvalidArgument:
    takes = ", ".join(f"{name}=" for name in taken) or "no option"
    return InvalidArgument(f"{what}: forward takes {takes}, got {', '.join(f'{name}=' for name in unknown)}")


_DIVERGENCE_READINGS = {  # VII.28(d): how each change's divergence is read (class name, through the MRO)
    "Duplicate": "bijection", "Split": "bijection", "Merge": "bijection", "Unmerge": "bijection",
    "Factor": "bijection", "Group": "bijection", "Inline": "bijection",
    "Annotate": "on the new skeleton", "Forget": "on the new skeleton",
    "Mask": "injection", "Restrict": "injection", "Constrain": "injection", "DepthLimit": "injection",
    "Union": "through the root",
}


def _divergence_reading(change: Any) -> str | None:
    for cls in type(change).__mro__:
        if cls.__name__ in _DIVERGENCE_READINGS:
            return _DIVERGENCE_READINGS[cls.__name__]
    return None


def chain(steps: Any, start: PricedGrammar, policy: SharePolicy) -> Change:
    """One `Chain` holding `steps` (each a `Change`, applied in order from `start`)."""
    steps = tuple(steps)
    if not steps:
        result = start
        if between_steps(policy) is not policy:  # a vector for the final skeleton, which is the first one
            unchanged = Steps(())
            result = start.with_shares(policy.shares(unchanged, start, unchanged.skeleton(start.grammar),
                                                     start.resolved_charge))
        return Chain(Steps(()), result, (), {p.key: (p.key,) for p in start.grammar.productions}, policy,
                     "carried" if start.family is not None else "fixed", source=start, steps=())
    corr = dict(steps[0].correspondence)
    for step in steps[1:]:
        corr = {new: tuple(dict.fromkeys(o for mid in mids for o in corr[mid]))
                for new, mids in step.correspondence.items()}
    steps[-1].priced.solution  # noqa: B018  (the result is solved; the pricings between the steps when they are read)
    return Chain(Steps(tuple(s.change for s in steps)), steps[-1].priced,
                 tuple(s.record for s in steps), corr, policy, steps[-1].charging, source=start, steps=steps)


def between_steps(policy: SharePolicy) -> SharePolicy:
    """The policy of every step of a composite but the last: KEEP and LAW hold at each step; a vector for the final
    skeleton (Equal, Given) is applied at the last, the steps before it at KEEP (VII.D23, VII.42(a))."""
    return policy if isinstance(policy, (Keep, Law)) else Keep()


def _is_key(k: Any) -> bool:
    return (isinstance(k, (tuple, list)) and len(k) == 2 and isinstance(k[0], str)
            and isinstance(k[1], (int, np.integer)) and not isinstance(k[1], bool))


def one_production(production: Any, what: str) -> ProductionKey:
    """One production, a `Production` or its key `(rule, i)`, as its key; anything else is `WrongType`."""
    key = getattr(production, "key", production)
    if not _is_key(key):
        raise WrongType(f"{what}: expected one production as (rule, i), e.g. ('expr', 1), got {production!r}")
    return (key[0], int(key[1]))


def positions(values: Any, what: str) -> tuple[int, ...]:
    """Positions 0, 1, ... in a row or among the references of a body, given as a collection of whole numbers."""
    if isinstance(values, (str, bytes)) or not isinstance(values, Iterable):
        raise WrongType(f"{what}: expected a list of positions, e.g. [0, 1], got {values!r}")
    return tuple(whole_number(k, f"{what}: a position") for k in values)


def production_keys(productions: Any) -> tuple[ProductionKey, ...]:
    """`[(rule, i), ...]` as a tuple of keys; a single `(rule, i)` is accepted too. Anything else is
    `WrongType`, saying what to pass."""
    if _is_key(productions):
        return ((productions[0], int(productions[1])),)
    if isinstance(productions, (str, bytes)) or not hasattr(productions, "__iter__"):
        raise WrongType(f"expected productions as (rule, i) pairs, e.g. [('expr', 1)], got {productions!r}")
    keys = list(productions)
    bad = [k for k in keys if not _is_key(k)]
    if bad:
        raise WrongType(f"expected productions as (rule, i) pairs, e.g. [('expr', 1)]; {bad[0]!r} is not one")
    return tuple((k[0], int(k[1])) for k in keys)



class StructureChange(abc.ABC):
    """A skeleton change with its record, inverse and keep rule (ARCHITECTURE §4a; see the module doc).

    `recorded`: the full Lean names of the recorded change(s) this change is an instance of (VII.D23), or, for an
    inverse, of the change whose `inverse` it is.

    Lean: `PricedGrammars.Skeleton.RecordedChange`."""

    recorded: ClassVar[tuple[str, ...]] = ()
    forward_options: ClassVar[tuple[str, ...]] = ()  # the keywords `forward_map` takes
    no_law: str = "the change adds derivations the old law gives probability zero (VII.35(c))"

    # -- what a concrete change implements --------------------------------------------------------

    @abc.abstractmethod
    def skeleton(self, grammar: Grammar) -> Skeleton:
        """The new grammar (built through `Grammar`, so gated), the record and the correspondence."""

    @abc.abstractmethod
    def inverse(self, record: Any) -> "StructureChange":
        """The change that undoes this one, from its record."""

    def log_keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray | None:
        """The keep rule in logarithms, for a change whose shares may pass the smallest double; None: read `keep`."""
        return None

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The keep rule before row rescaling; by default carried along the correspondence.

        Below every rule that reaches no altered rule this is LAW's vector too, under a family
        satisfying the contract and the change's locality data; equal shares
        in a row whose origins disagree is the program's KEEP fallback (VII.D20).

        Lean: `PricedGrammars.Skeleton.RecordedChange.keep_eq_law_off_altered`."""
        m = along(skeleton, old.shares.array, new_value=1.0)
        disagreeing = np.unique(skeleton.grammar.prod_rule[np.isnan(m)])
        m[np.isin(skeleton.grammar.prod_rule, disagreeing)] = 1.0  # members differ: equal shares
        return m

    def carried_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray | None:
        """The old law carried to the new skeleton, as rows; None where there is none. A change gives this or
        `carried_log_law`, and the other is read from it."""
        if type(self).carried_log_law is StructureChange.carried_log_law:
            return None
        log_Q = self.carried_log_law(old, skeleton)
        with np.errstate(under="ignore"):
            return None if log_Q is None else np.exp(log_Q)

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray | None:
        """`carried_law` in logarithms, which keep a probability below the smallest double: the changes of this package
        read it from the old law's logs."""
        Q = self.carried_law(old, skeleton)
        if Q is None:
            return None
        with np.errstate(divide="ignore"):
            return np.log(np.asarray(Q, dtype=float))

    def priced_record(self, record: Any, old: PricedGrammar) -> Any:
        """The record completed with what only the priced grammar knows (shares, a fixed charge)."""
        return record

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """A fixed positive charge carried along the correspondence; NaN at a new production."""
        gamma = along(skeleton, old.charge.array, new_value=np.nan)
        for k, origins in enumerate(skeleton.correspondence):
            if origins and np.isnan(gamma[k]):
                raise Refused(f"{self.describe()}: production {skeleton.grammar.productions[k].key} comes "
                              "from old productions of different charge, so the charge does not pull back")
        return gamma

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`fixed_charge` in logarithms, read where a cut pricing's charge lies below the smallest double; NaN where
        there is none."""
        return along(skeleton, old.resolved_charge.absolute_logs, new_value=np.nan)

    def _fixed(self, old: PricedGrammar, skeleton: Skeleton, new_charge: Any = None) -> Resolved:
        """The fixed charge of the result, on the cut if the old one was: `fixed_charge` with the caller's new values,
        and `fixed_log_charge` where a value has no double."""
        gamma = np.array(self.fixed_charge(old, skeleton), dtype=float)
        low = gamma < TINY if old.cut else np.zeros(len(gamma), dtype=bool)
        if not low.any():
            return Resolved(with_new_charge(self, gamma, skeleton, new_charge), old.cut)
        carried = self.fixed_log_charge(old, skeleton)
        if not np.all(np.isfinite(carried[low])):
            k = np.flatnonzero(low & ~np.isfinite(carried))[0]
            raise Refused(f"{self.describe()}: the charge of production {skeleton.grammar.productions[k].key} lies below "
                          "the smallest double, and no one logarithm of it is carried to the result")
        logs = np.log(with_new_charge(self, np.where(low, 1.0, gamma), skeleton, new_charge))
        logs[low] = carried[low]
        with np.errstate(under="ignore"):
            return Resolved(np.exp(logs), True, log_values=logs)

    def charge_plan(self, priced: PricedGrammar, skeleton: Skeleton, new_charge: Any) -> tuple[Any, str]:
        """The charge specification of the result and its law at the change: the family itself (carried
        or re-based), or for a fixed charge the values carried along the correspondence (on the cut if it was)."""
        family = priced.family
        if family is None:
            return self._fixed(priced, skeleton, new_charge), "fixed"
        return family, family.law_at_change

    def settle(self, result: PricedGrammar, old: PricedGrammar, skeleton: Skeleton,
               shares: SharePolicy) -> PricedGrammar:
        """A last share choice on the priced result; by default none."""
        return result

    def instead(self, grammar: Grammar) -> str:
        """What a refusal of the gate adds: the change that does what was meant, where there is one."""
        return ""

    def describe(self) -> str:
        """The change's name for messages (here its class name)."""
        return type(self).__name__

    def forward_map(self, result: Change, derivation: Derivation, **options: Any) -> Derivation:
        """The derivation map `G → G′` (VII.D2(iii)); by default the relabelling the correspondence reads
        (`relabel_forward`). A change whose map is not a relabelling overrides it, and names in `forward_options`
        the keywords it takes."""
        return relabel_forward(result, derivation)

    def back_map(self, result: Change, derivation: Derivation) -> Any:
        """The way back `G′ → G`; by default the relabelling the correspondence reads (`relabel_back`)."""
        return relabel_back(result, derivation)

    def altered(self, record: Any) -> frozenset[str] | None:
        """The rules of `G` whose rows the change alters (VII.D23), read from the record; None where the
        change does not state them."""
        return None

    def onto(self, result: Change, start: str | None = None) -> bool:
        """For a change whose map is an injection into `Der(G)` read from the root down (a mask, a depth limit):
        whether every derivation of `G` has an image, that is whether every rule of the result that `start`
        (default the start) reaches has all the productions of the rule it copies."""
        old, new = result.applied_to().grammar, result.priced.grammar
        rule_map = result.rule_map
        return all(len(new.rule(R)) == len(old.rule(o))
                   for R in rules_reached(new, new.start if start is None else start) for o in rule_map[R])

    def several_inputs(self) -> tuple[PricedGrammar, ...]:
        """The further priced grammars a change of several grammars holds (a union, a composition, a product)."""
        return ()

    # -- the shared act, written once ---------------------------------------------------------------

    def apply(self, priced: PricedGrammar, shares: Any = Keep(), new_charge: Any = None) -> Change:
        """Change the skeleton, charge it by the family, hand on the shares, re-solve warm.

        `priced` is a `PricedGrammar` or a record carrying one (`.priced`: a `Change`, an
        `Estimate`, ...). `shares` is a `SharePolicy` or a share vector on the new skeleton (read as
        `Given(shares)`). `new_charge` (`{(rule, i): value}` or a function of the new `Production`)
        gives the new productions their values when `priced` carries a fixed charge (no family); under a
        family, which charges the new productions itself, it is refused, and so is a key that names no new
        production.

        Every policy that hands on a vector hands on a share vector at which the new grammar prices
        safely (VII.42(a)); a vector
        that is not one is refused (`Given`), and a change with no law vector refuses `Law()`.

        Lean: `PricedGrammars.Skeleton.RecordedChange.offer_safe`.
        """
        priced = priced_of(priced)
        if not isinstance(priced, PricedGrammar):
            raise WrongType(f"{self.describe()} applies to a priced grammar (a Grammar: call .price() "
                            f"first), got {type(priced).__name__}")
        shares = share_policy(shares)
        values = NewCharge.read(new_charge, self.describe(), priced)
        try:
            skeleton = self.skeleton(priced.grammar)
        except NotProductive as err:
            raise Refused(f"{self.describe()}: the result fails the gate: {err}{self.instead(priced.grammar)}") from err
        record = self.priced_record(skeleton.record, priced)
        new = skeleton.grammar
        spec, law = self.charge_plan(priced, skeleton, values)
        if values is not new_charge:  # not one step of several, which answers for all of them at its end
            values.check_named()
        # the base recomputed is the one every grammar handed in carries; else each keeps its own shares
        rebased = priced.base is not None and all(o.base == priced.base for o in self.several_inputs())
        if isinstance(shares, Keep) and rebased:
            result = priced.base.build(new, spec)
        else:
            # carried: `of` over the new content; re-based (VII.D3(b)): a new base solved once on the
            # new skeleton's cut at equal shares and frozen, read by the policy and the re-solve
            charge = resolve(spec, new)
            m = shares.shares(self, priced, skeleton, charge)
            if values is new_charge and not charge.cut:  # one step of several: solved if somebody reads it
                result = price_later(new, charge, m)
            else:
                result = price(new, charge, m, warm_start=self._warm_start(priced, skeleton))
        result = self.settle(result, priced, skeleton, shares)
        old_keys = [p.key for p in priced.grammar.productions]
        correspondence = {
            p.key: tuple(old_keys[k] for k in origins)
            for p, origins in zip(new.productions, skeleton.correspondence)
        }
        return Change(self, result, record, correspondence, shares, law, source=priced)

    def _warm_start(self, old: PricedGrammar, skeleton: Skeleton) -> dict[str, float]:
        """Each new rule starts at the solved charge of the old rule its productions come from (a fresh
        rule at zero): the carried state of `PricedGrammars.Skeleton.RecordedChange.warmStart`
        (unaffected rules keep their solved charge; the fair iteration from it converges). The solver
        starts its Newton–policy solve there after making it a checked supersolution
        (`PricedGrammars.GrammarChange.certifiedWarmStart`; VII.42(e), III.19)."""
        solved_charge, old_rule = old.solved_charge.array, old.grammar.prod_rule
        start: dict[str, float] = {}
        for p, origins in zip(skeleton.grammar.productions, skeleton.correspondence):
            if origins and p.rule not in start:
                start[p.rule] = float(solved_charge[old_rule[origins[0]]])
        return start


@dataclass(frozen=True, eq=False)
class Steps(StructureChange):
    """Several structure changes applied in order as one (the change a `Chain` holds); its record is
    the tuple of the steps' records, and its inverse undoes the steps in reverse order.

    The policies (VII.D23, VII.D33, VII.42(a),(f), VII.42′): at KEEP
    every step at KEEP (the composite's KEEP hands the first step's KEEP vector to the second); at LAW
    every step at LAW (the composite's law vector is the second leg's taken at the first's); at GIVEN and EQUAL every step but
    the last at KEEP and the last at the caller's policy, so GIVEN hands on the caller's vector on the
    final skeleton exactly when it is a share vector there.

    Lean: `PricedGrammars.Skeleton.RecordedChange.comp` (records paired, the inverse the reversed composite),
    `PricedGrammars.Skeleton.RecordedChange.compLaw`."""

    recorded = ("PricedGrammars.Skeleton.RecordedChange.comp",)
    changes: tuple[StructureChange, ...]

    def skeleton(self, grammar: Grammar) -> Skeleton:
        records, corr = [], None
        for change in self.changes:
            sk = change.skeleton(grammar)
            corr = sk.correspondence if corr is None else tuple(
                tuple(dict.fromkeys(o for mid in mids for o in corr[mid])) for mids in sk.correspondence)
            records.append(sk.record)
            grammar = sk.grammar
        if corr is None:
            corr = tuple((k,) for k in range(len(grammar.productions)))
        return Skeleton(grammar, tuple(records), corr)

    def apply(self, priced: PricedGrammar, shares: Any = Keep(), new_charge: Any = None) -> Change:
        """Each step applied to the last one's result: KEEP and LAW at every step; GIVEN and EQUAL at the
        last step only, the steps before it at KEEP (VII.D23, VII.42(a))."""
        policy = share_policy(shares)
        between = between_steps(policy)
        current, steps = priced_of(priced), []
        values = NewCharge.read(new_charge, self.describe(), current)
        for i, change in enumerate(self.changes):
            last = i == len(self.changes) - 1
            steps.append(change.apply(current, policy if last else between, values))
            current = steps[-1].priced
        if values is not new_charge:
            values.check_named()
        return chain(steps, priced_of(priced), policy)

    def inverse(self, record: Any) -> "Steps":
        """The steps' inverses in reverse order. At KEEP it returns the shares when each step's KEEP round trip does.

        Lean: `PricedGrammars.Skeleton.RecordedChange.comp_roundTrip_keep`; the inverse is defined there at the
        composite's own output, which is where `Change.undo` applies it."""
        return Steps(tuple(c.inverse(r) for c, r in reversed(list(zip(self.changes, record)))))

    def describe(self) -> str:
        """The steps' names in order, joined by "then"."""
        return " then ".join(c.describe() for c in self.changes) or "Steps()"


def along(skeleton: Skeleton, values: np.ndarray, new_value: float) -> np.ndarray:
    """Old per-production values carried along the correspondence.

    One origin: its value. Several: their common value (to `AGREE_RTOL`), or NaN where they disagree.
    None: `new_value`. Carrying KEEP's shares this way is what agrees with LAW below every rule
    reaching no altered rule (`PricedGrammars.Skeleton.RecordedChange.keep_eq_law_off_altered`).
    """
    out = np.empty(len(skeleton.grammar.productions))
    for k, origins in enumerate(skeleton.correspondence):
        if not origins:
            out[k] = new_value
            continue
        vals = values[list(origins)]
        out[k] = vals[0] if np.allclose(vals, vals[0], rtol=AGREE_RTOL, atol=0) else np.nan
    return out


class NewCharge:
    """The caller's `new_charge` read once: `{(rule, i): value}` or a function of the new `Production`, asked for the
    values of new productions by one change or by several in a row; `check_named` refuses the keys nobody asked for."""

    def __init__(self, given: Any, what: str):
        if given is not None and not callable(given) and not isinstance(given, Mapping):
            raise WrongType(f"{what}: new_charge is {{(rule, i): value, ...}} or a function of the new production, "
                            f"got {type(given).__name__}")
        self.what = what
        self.function = given if callable(given) else None
        self.values = {} if given is None or callable(given) else dict(given)
        self.unnamed = set(self.values)

    @classmethod
    def read(cls, given: Any, what: str, priced: Any) -> "NewCharge":
        """`given` as a `NewCharge`; refused at a grammar priced by a family."""
        if isinstance(given, cls):
            return given
        family = getattr(priced, "family", None)
        if family is not None and (callable(given) or given):
            raise InvalidArgument(f"{what}: new_charge gives values under a fixed charge; this grammar is priced by the "
                                  f"family {family!r}, which charges the new productions itself. Leave it out, or "
                                  "re-charge the result (`recharge`)")
        return cls(given, what)

    def of(self, production: Any, recorded: float) -> float | None:
        """The value of a new production: the caller's, else the `recorded` one (NaN: none), else None."""
        self.unnamed.discard(production.key)
        value = self.values.get(production.key)
        if value is None and np.isnan(recorded) and self.function is not None:
            value = self.function(production)
        if value is None:
            return None if np.isnan(recorded) else recorded
        value = float(value)
        if not math.isfinite(value):
            raise InvalidArgument(f"{self.what}: new_charge at {production.key} is {value!r}, not a finite number")
        return value

    def check_named(self) -> None:
        """Refuse a named charge that no new production asked for."""
        if self.unnamed:
            raise InvalidArgument(f"{self.what}: new_charge names {sorted(self.unnamed, key=repr)}, not a new production "
                                  "of the result (a production of the grammar keeps its charge; `recharge` changes it)")


def with_new_charge(change: StructureChange, gamma: np.ndarray, skeleton: Skeleton,
                    new_charge: Any) -> np.ndarray:
    """A fixed charge with its new productions' values filled from `new_charge`, or refused."""
    gamma = np.array(gamma, dtype=float)
    values = new_charge if isinstance(new_charge, NewCharge) else NewCharge(new_charge, change.describe())
    for k, origins in enumerate(skeleton.correspondence):
        if origins and not np.isnan(gamma[k]):
            continue
        p = skeleton.grammar.productions[k]
        value = values.of(p, gamma[k])
        if value is None and not values.values and values.function is None:
            raise Refused(f"{change.describe()}: production {p.key} is new, and a fixed positive charge "
                          f"has no value for it; give new_charge={{{p.key!r}: value, ...}} or price "
                          "with a charge family")
        if value is None or not value > 0:
            raise Refused(f"{change.describe()}: new_charge gives production {p.key} no positive value")
        gamma[k] = value
    return gamma


def log_law_along(old: PricedGrammar, skeleton: Skeleton) -> np.ndarray | None:
    """The logarithms of the old rows carried along a correspondence that is a relabelling (copies, images, kept rules).

    Every production of the new grammar must come from old productions of one probability (to `AGREE_RTOL`); None
    where a production is new or its origins disagree (a merge whose members' rows differ).
    """
    log_P, out = old.probabilities.log, np.empty(len(skeleton.correspondence))
    for k, origins in enumerate(skeleton.correspondence):
        values = log_P[list(origins)]
        if not origins or np.any(np.abs(values - values[0]) > AGREE_RTOL):
            return None
        out[k] = values[0]
    return out


def check_result_of(change: StructureChange, grammar: Grammar, produced: Grammar) -> None:
    """Refuse an inverse applied to another grammar than the one its change produced, saying where they part."""
    if grammar == produced:
        return
    who = f"{change.describe()}: applies only to the grammar its change produced"
    if grammar.rules != produced.rules:
        raise Refused(f"{who}; the rules here are {_first_few(grammar.rules)}, there {_first_few(produced.rules)}")
    if grammar.start != produced.start:
        raise Refused(f"{who}; the start here is {grammar.start!r}, there {produced.start!r}")
    rule = next(R for R in grammar.rules if grammar.rule(R) != produced.rule(R))
    raise Refused(f"{who}; the productions of rule {rule!r} are not the same: undo the later change first")


def _first_few(names: Sequence[str], shown: int = 8) -> str:
    return ", ".join(names[:shown]) + (f", ... ({len(names)} in all)" if len(names) > shown else "")


def production_entry(body: Any, production: Any) -> tuple[list[Any], dict[str, Any]]:
    """A production entry for `Grammar(...)` with `body` and the production data of `production`."""
    return list(body), {"cost": production.cost, "label": production.label}


def fresh_name(base: str, taken: Callable[[str], bool]) -> str:
    """`base`, primed until no rule has that name."""
    name = base
    while taken(name):
        name += "'"
    return name


def rules_reached(grammar: Grammar, start: str) -> tuple[str, ...]:
    """The rules a derivation from `start` can visit, `start` first."""
    seen = {start: None}
    todo = [start]
    while todo:
        for p in grammar.rule(todo.pop()):
            for S in p.refs:
                if S not in seen:
                    seen[S] = None
                    todo.append(S)
    return tuple(seen)


def rules_reaching(grammar: Grammar, targets: Any) -> frozenset[str]:
    """The rules of `grammar` from which a rule of `targets` is reachable (reflexively)."""
    targets = {t for t in targets if t in grammar.rule_positions}
    preds: dict[str, set[str]] = {R: set() for R in grammar.rules}
    for p in grammar.productions:
        for S in p.refs:
            preds[S].add(p.rule)
    seen, todo = set(targets), list(targets)
    while todo:
        for R in preds[todo.pop()]:
            if R not in seen:
                seen.add(R)
                todo.append(R)
    return frozenset(seen)
