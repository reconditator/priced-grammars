"""UNION and COMPOSITION (VII.D9): two grammars made one; selecting a summand and cutting undo them.

- `Union(others, start_shares=None, mixture=None)` applied to `G_1` adds a fresh start `union*` (`s_⊔`) with one
  production `s_⊔ → ⟨s_i⟩` per summand `G_1, others…` (one reference, no tokens, zero cost), charged by
  the family like every production. A summand whose rule names collide with an earlier one's has every
  rule renamed `R_i` (primed if taken). The start row is equal shares, `start_shares`, or the shares
  realising the mixture `ν` (the model average named by its mixture) (VII.24(b)): `m^⊔_i = k ν_i Γ̄^⊔_i / Σ_j ν_j Γ̄^⊔_j` with
  `Γ̄^⊔_i = γ°_i + Γ̄_i(s_i)` (read off the priced union, `settle`) — the *model average*, a share
  choice, not a change. Never refused for its skeleton.
  An explicit `mixture` or `start_shares` is always honoured or refused, never ignored:
  it is a KEEP-side choice of the start row. At KEEP on summands that ALL carry one of the
  program's own bases, the same one, the base is recomputed on the union skeleton first (VII.D20) — so the summands' rows follow the
  recomputed base, not their own — and then the start row is set from the caller's mixture or start
  shares (the explicit choice wins over the base's start row). Where one summand carries another base or
  none (shares of its own), every summand keeps its own shares.

  **Why that is safe and what it is (union at a program base).** The vector handed on is a PER-RULE
  ASSEMBLY of two share vectors: the start row `s_⊔` from the caller's choice (the start shares given,
  or the chart's read-off on that one row of the mixture, `PricedGrammars.Book.ChapterVII.unionGraph_chart_none_startShares_existsUnique`), every
  other row from what VII.D20 hands on — the summands' own shares under KEEP (VII.24(f)), or, for
  summands all at the same one of the program's own bases, that base recomputed on the union skeleton
  (`PricedGrammars.Book.ChapterVII.baseShares_safe`). A per-rule assembly of share vectors is a share
  vector and prices safely (G44: `PricedGrammars.Book.ChapterVI.shareMixing_safe`), and every share choice the
  caller makes across a change is safe (G78: `PricedGrammars.Book.ChapterVII.handOn_safe`). The mixture is
  then over the summands AS PRICED IN THE UNION (`PricedGrammars.Book.ChapterVII.unionGraph_modelAverage_law`): at KEEP on
  carried shares each summand keeps its pricing exactly (`PricedGrammars.Book.ChapterVII.unionGraph_keeps_pricing`);
  at a recomputed base each summand's rows are that base's on the union skeleton (the unit base and
  a component family's base keep each summand's rows by locality, VII.24(d); the flat base's
  parameter is the union's, so its rows can differ from a summand's own flat base). Under `Equal()`, `Given(...)` or
  `Law()` a mixture or start shares is refused with the reason (those policies fix the start row
  themselves). `ramped` passes its mixture through a union at KEEP, so it inherits this.
  KEEP hands on every summand's own shares (VII.24(f)), and every summand keeps its solved charges
  and pricing exactly (VII.24(a)); LAW is the same vector (the summands' laws, the start row read
  back from KEEP's). Undone by `Select(record, i)`: the summand re-rooted at `s_i`, its names restored,
  the fresh start and the other summands deleted (VII.13(a)); it alters no row of `G_i`, so the
  summand returns with its shares and pricing exactly (VII.37(d)).
- `Compose(second, rule)` applied to `G_1` is `G_1[X := s_2]` (`X ≠ s_1`): every reference to `X`
  redirected to `G_2`'s start, `X` deleted, `G_2`'s rules added (renamed on a collision); rules of
  `G_1` reached only through `X` are pruned (VII.24(e)). KEEP: both grammars keep their shares. No
  LAW (no map of derivations, VII.35(c)). The record holds `X`'s productions and the rules pruned with
  it, with their rows and fixed charges (VII.D22); `Cut(record)` cuts at `G_2`'s start and reinstates
  them, `G_1`'s rules keeping their shares (VII.D20).

*The divergence cells of VII.28(d).* A union is read through the root it prepends:
`summand_divergence(change, i)` is `−ln ν_i`, the divergence of summand `i`'s law (the root node prepended, its rows
as priced in the union) from the whole, `ν_i` the whole's start-row probability at `s_⊔ → ⟨s_i⟩` (the book's
theorem `PricedGrammars.Book.ChapterVII.unionGraph_summand_divergence`; Lean `PricedGrammars.Skeleton.unionGraph_summand_divergence`);
`Change.divergence` reads a union this way (direction `"back"`). A composition supplies no derivation map and is
read on the contexts above the substituted rule: `context_law(priced, X, u)` is the context law of `G_1` at `X` at
the value `u` held at `X` (the book's `PricedGrammars.Book.ChapterVII.compositionContextLaw`: the layer skeleton, `X`'s
productions removed and each reference to `X` a leaf, priced at the charge `γ_p + c_p(X)·u` and `G_1`'s shares), and
`context_divergence(change)` is II.28's divergence from `s_1` of the composition's context law (the value `Γ̄_2(s_2)`
held at `X`, the composition's charge on `G_1`'s rules) from `G_1`'s (the value `Γ̄_1(X)` held at `X`): finite, zero when the charges agree and
the two held values are equal (`PricedGrammars.Book.ChapterVII.composeGraph_contextLaw_treeDivergence`, clauses (a)–(e)).

Both are written as changes of the first grammar, the second (or further) carried in the change: a
production from `G_1` corresponds to its original, every other production is new under the
correspondence (it has no origin in `G_1`). All grammars must be priced at one charge family.

## Implements
VII.D9, VII.24 (G57: (a) admissible, every summand kept exactly; (b) the start row and the model
average; (e) the composition admissible, `G_2` kept), the union / composition / cut rows of VII.D20,
VII.D22, VII.37(d), VII.38(a),(e); VII.28(d), the union and composition cells (`summand_divergence`,
`context_law`, `context_divergence`).

## Scope
Under fixed positive charges (every grammar without a family) each grammar's productions carry their
own grammar's charge; the fresh start productions are new and take `new_charge` (else refused). The
grammars must share one family (compared with `==`), or all carry fixed charges. LAW for a union is the
same vector as KEEP's at every charge (VII.D20, VII.24(a),(c)), under fixed charges too: the start row is
read at the `γ°_i` the caller gives in `new_charge`. A composition supplies no derivation map
in either direction (VII.24(e)); VII.28(d) reads it on the contexts above the substituted rule
(`context_divergence`), at the composed shares (`G_1`'s and `G_2`'s own, KEEP's vector): the policy a composition
was applied with is not read there. All divergence readings are float readings. Merging rules shared between the summands is a separate MERGE afterwards.
"""

from __future__ import annotations

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Any

import numpy as np

from .. import measure
from .._frozen import set_frozen
from ..charge import Resolved, resolve
from ..charge import same_family as same_charge_family
from ..derivation import Derivation
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar, Production, Ref
from ..maps import NamedArray
from ..priced import PricedGrammar, price, priced_of
from ..sample import whole_number
from .change import (
    Change,
    Skeleton,
    StructureChange,
    check_result_of,
    fresh_name,
    mapped,
    node_of,
    own_derivation,
    production_entry,
)
from .policy import Keep, SharePolicy, pricing, share_policy

FRESH_START = "union*"  # the fresh start's name: `*` is no identifier character, so no text-form rule
                        # collides with it unless spelled `union*` in backquotes (then it is primed)


def renamed(grammar: Grammar, taken: set[str], suffix: str) -> dict[str, str]:
    """Each rule's name in the joined grammar: kept, or every rule `R_suffix` (primed) on a collision."""
    if not taken & set(grammar.rules):
        return {R: R for R in grammar.rules}
    names: dict[str, str] = {}
    for R in grammar.rules:
        names[R] = fresh_name(f"{R}_{suffix}", lambda n: n in taken or n in grammar.rule_positions
                              or n in names.values())
    return names


def relabelled(p: Production, names: Mapping[str, str]) -> tuple[list[Any], dict[str, Any]]:
    """A production's body and data with its references renamed by `names`."""
    return production_entry([Ref(names[s.name]) if isinstance(s, Ref) else s for s in p.body], p)


def same_family(change: StructureChange, first: PricedGrammar, others: Sequence[PricedGrammar]) -> None:
    """Refuse unless every grammar is priced at one charge family, or every one at a fixed charge, and then all on
    their cut skeletons (II.D13) or none: joined, one of them would be solved another way than it was priced."""
    if not all(same_charge_family(o.family, first.family) for o in others):
        raise Refused(f"{change.describe()}: the grammars must be priced at one charge family "
                      f"(got {[first.family] + [o.family for o in others]})")
    if any(o.cut != first.cut for o in others):
        raise Refused(f"{change.describe()}: one grammar carries a fixed charge on its cut skeleton (a re-charged "
                      "component family, II.D13) and another a fixed charge on the full grammar, so no one pricing "
                      "keeps both; price them the same way first")


def _start_row(values: Any, count: int, name: str) -> tuple[float, ...] | None:
    """A mixture or start shares: one finite positive number per summand (None: not given)."""
    if values is None:
        return None
    if isinstance(values, (str, bytes, Mapping)) or not hasattr(values, "__iter__"):
        raise WrongType(f"Union: {name} is {count} positive numbers in order, one per summand, got {values!r}")
    row = tuple(float(v) for v in values)
    if len(row) != count:
        raise InvalidArgument(f"Union: {name} is {count} positive numbers, one per summand, got {len(row)}")
    for k, v in enumerate(row):
        if not 0 < v < math.inf:
            raise InvalidArgument(f"Union: {name} is {count} finite positive numbers, got {v!r} at summand {k}")
    return row


def _log_row(log_weights: np.ndarray, k: int) -> np.ndarray:
    """The row of `k` shares proportional to positive weights, all in logarithms (their sum may pass a double)."""
    return log_weights - np.logaddexp.reduce(log_weights) + math.log(k)


# -- union and selection ------------------------------------------------------------------------------


@dataclass(frozen=True)
class UnionRecord:
    """Each summand's name map (old → new) and start, and the fresh start's name: what selecting a
    summand needs, its names restored (VII.D2's data)."""

    names: tuple[Mapping[str, str], ...]
    starts: tuple[str, ...]
    fresh: str
    produced: Grammar = field(repr=False)  # the union, the grammar `Select` applies to
    change: "Union | None" = field(default=None, repr=False, compare=False)  # the union itself: it undoes `Select` at 0


@dataclass(frozen=True, eq=False)
class Union(StructureChange):
    """The union of the grammar it is applied to with `others` under a fresh start (VII.D9)."""

    # VII.D23: a union, from each summand
    recorded = (
        "PricedGrammars.Skeleton.unionRecorded",
    )

    others: tuple[PricedGrammar, ...]
    start_shares: tuple[float, ...] | None = None
    mixture: tuple[float, ...] | None = None
    forward_options = ("summand",)

    def __init__(self, others: PricedGrammar | Sequence[PricedGrammar], start_shares: Any = None,
                 mixture: Any = None):
        others = (others,) if isinstance(priced_of(others), PricedGrammar) else tuple(others)
        others = tuple(_summand(o, "union") for o in others)
        if start_shares is not None and mixture is not None:
            raise InvalidArgument("Union: give start_shares or mixture, not both")
        set_frozen(self, others=others, start_shares=_start_row(start_shares, len(others) + 1, "start_shares"),
                   mixture=_start_row(mixture, len(others) + 1, "mixture"))

    def several_inputs(self) -> tuple[PricedGrammar, ...]:
        return self.others

    def skeleton(self, grammar: Grammar) -> Skeleton:
        summands = (grammar,) + tuple(o.grammar for o in self.others)
        taken: set[str] = set()
        maps = []
        for k, g in enumerate(summands):
            maps.append(renamed(g, taken, str(k + 1)))
            taken |= set(maps[-1].values())
        fresh = fresh_name(FRESH_START, lambda n: n in taken)
        start_row = [([Ref(m[g.start])], {"cost": 0.0}) for g, m in zip(summands, maps)]
        rules: dict[str, list[Any]] = {fresh: start_row}
        correspondence: list[tuple[int, ...]] = [()] * len(summands)
        for k, (g, m) in enumerate(zip(summands, maps)):
            for R in g.rules:
                rules[m[R]] = [relabelled(p, m) for p in g.rule(R)]
                correspondence += [(g.production_positions[p.key],) if k == 0 else () for p in g.rule(R)]
        new = Grammar(rules, start=fresh)
        record = UnionRecord(tuple(maps), tuple(g.start for g in summands), fresh, new)
        return Skeleton(new, record, tuple(correspondence))

    def priced_record(self, record: UnionRecord, old: PricedGrammar) -> UnionRecord:
        same_family(self, old, self.others)
        return replace(record, change=self)

    def altered(self, record: UnionRecord) -> frozenset[str]:
        """None of the first summand's rules: the union alters only the fresh start (VII.35(d),
        locality: union)."""
        return frozenset()

    def forward_map(self, result: Change, derivation: Derivation, summand: int = 0, **options: Any) -> Derivation:
        """The root prepended (VII.24(c)): a derivation of summand `summand` (0, the first, by default: the grammar
        the union was applied to), renamed, under `s_⊔ → ⟨s_i⟩`."""
        rec, new = result.record, result.priced.grammar
        summands = self._summands(result.applied_to())
        k = whole_number(summand, f"{self.describe()}: forward's summand")
        if k >= len(summands):
            raise InvalidArgument(f"{self.describe()}: forward: summand is in 0..{len(summands) - 1}, got {k}")
        names, what = rec.names[k], f"{self.describe()}: forward"
        own_derivation(derivation, summands[k].grammar, f"{what} (summand {k})")

        def step(node: Derivation, go: Any) -> Any:
            return node_of(new.production(names[node.rule], node.production.index), [go(c) for c in node.children], what)

        return node_of(new.production(rec.fresh, k), [mapped(step, derivation)], what)

    def back_map(self, result: Change, derivation: Derivation) -> Derivation:
        """The root removed: the derivation of the summand the start row chose, in that summand's names
        (the first summand's is a derivation of `G`)."""
        rec, what = result.record, f"{self.describe()}: back"
        if own_derivation(derivation, result.priced.grammar, what).rule != rec.fresh:
            raise InvalidArgument(f"{what} takes a derivation from the fresh start")
        k = derivation.production.index
        summand = self._summands(result.applied_to())[k].grammar
        back = {new: old for old, new in rec.names[k].items()}

        def step(node: Derivation, go: Any) -> Any:
            q = summand.production(back[node.rule], node.production.index)
            return node_of(q, [go(c) for c in node.children], what)

        return mapped(step, derivation.children[0])

    def _summands(self, old: PricedGrammar) -> tuple[PricedGrammar, ...]:
        return (old,) + self.others

    def apply(self, priced: PricedGrammar, shares: SharePolicy = Keep(), new_charge: Any = None):
        """As every change; a mixture or start shares is refused under any policy but KEEP."""
        shares = share_policy(shares)
        if (self.mixture is not None or self.start_shares is not None) and not isinstance(shares, Keep):
            raise Refused(f"{self.describe()}: a mixture or start shares chooses the start row, which "
                          f"{type(shares).__name__}() also chooses; give one or the other")
        return super().apply(priced, shares, new_charge)

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Each summand's own shares; the start row equal or given (a mixture is set by `settle`)."""
        summands = self._summands(old)
        k = len(summands)
        start = np.ones(k) if self.start_shares is None else np.exp(_log_row(np.log(self.start_shares), k))
        return np.concatenate([start] + [s.shares.array for s in summands])

    def settle(self, result: PricedGrammar, old: PricedGrammar, skeleton: Skeleton,
               shares: SharePolicy) -> PricedGrammar:
        """The start row realising the mixture, `m^⊔_i = k ν_i Γ̄^⊔_i / Σ_j ν_j Γ̄^⊔_j` with `Γ̄^⊔_i` the
        solved charge through the production `s_⊔ → ⟨s_i⟩` in the priced union (it does not read the start row,
        VII.24(b)); or, at a base, the given start shares."""
        k = len(self.others) + 1
        if self.mixture is not None:
            log_start = _log_row(np.log(self.mixture) + _logs(result.solved_charge_through)[:k], k)
        elif self.start_shares is not None and result.base is not None:
            log_start = _log_row(np.log(self.start_shares), k)
        else:
            return result
        log_m = _logs(result.shares).copy()
        log_m[:k] = log_start
        return result.with_shares(result.grammar.log_production_map(log_m))

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Each summand's own fixed charge; NaN at the fresh start productions (`new_charge`)."""
        k = len(self.others) + 1
        return np.concatenate([np.full(k, np.nan)] + [s.charge.array for s in self._summands(old)])

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """Each summand's own, in logarithms."""
        k = len(self.others) + 1
        return np.concatenate([np.full(k, np.nan)] + [s.resolved_charge.absolute_logs for s in self._summands(old)])

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The summands' laws; the start row of the pricing KEEP hands on (the same vector), at the
        family's charge on the union."""
        if old.family is None:
            raise Refused(f"{self.describe()}: under fixed charges the fresh start's charge is the caller's "
                          "new_charge; LAW reads it through `carried_log_law_at` (Law() does)")
        return self.carried_log_law_at(old, skeleton, resolve(old.family, skeleton.grammar))

    def carried_log_law_at(self, old: PricedGrammar, skeleton: Skeleton, charge: Resolved) -> np.ndarray:
        """The hook `policy.Law` reads, with the charge in force on the union (a family's, or under fixed charges the
        summands' own and `new_charge`'s `γ°_i`): the summands' laws and the start row `∝ m_i / Γ̄^⊔_i`,
        `Γ̄^⊔_i = γ°_i + Γ̄(s_i)`, `m` KEEP's start row. It is the law KEEP prices, so LAW is the same vector at every
        charge (VII.24(a),(c), VII.D20)."""
        summands = self._summands(old)
        k = len(summands)
        m = self.keep(old, skeleton)[:k]
        log_through = charge.absolute_logs[:k]
        # on the cut (a component family) the start production references nothing in its component:
        # Γ̄^⊔_i = γ°_i (VII.24(d))
        if not old.cut:
            log_through = np.logaddexp(log_through, [math.log(s.solved_charge[s.grammar.start]) for s in summands])
        start = np.log(m) - log_through
        return np.concatenate([start - np.logaddexp.reduce(start)] + [s.probabilities.log for s in summands])

    def inverse(self, record: UnionRecord) -> "Select":
        return Select(record, 0)


@dataclass(frozen=True)
class Select(StructureChange):
    """Select summand `index` of a union (VII.13(a)): re-root at its start, delete the rest, restore
    its names."""

    # VII.D23: the union's inverse
    recorded = (
        "PricedGrammars.Skeleton.unionRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    record: UnionRecord
    index: int = 0

    def skeleton(self, grammar: Grammar) -> Skeleton:
        rec = self.record
        if whole_number(self.index, "Select: the index of the summand") >= len(rec.names):
            raise InvalidArgument(f"Select: the index of the summand is in 0..{len(rec.names) - 1}, got {self.index}")
        check_result_of(self, grammar, rec.produced)
        names = rec.names[self.index]
        rules = {R: [relabelled(p, {v: k for k, v in names.items()}) for p in grammar.rule(new)]
                 for R, new in names.items()}
        correspondence = tuple((grammar.production_positions[(names[R], i)],)
                               for R in names for i in range(len(rules[R])))
        return Skeleton(Grammar(rules, start=rec.starts[self.index]), None, correspondence)

    def inverse(self, record: Any) -> StructureChange:
        """The union again, where the summand selected is the first, the one the union was applied to."""
        if self.index != 0 or self.record.change is None:
            raise Refused(f"Select: summand {self.index} is not the grammar the union was applied to, so no recorded change "
                          "leads back from it: build the union again (`scfg.union`)")
        return self.record.change


# -- composition and cutting --------------------------------------------------------------------------


@dataclass(frozen=True)
class ComposeRecord:
    """What `Cut` needs: `X`, the removed productions with their rows (VII.D22's data), `G_2`'s
    names. Beyond it: `G_1`'s rule order and start (so `G_1` returns itself) and the removed
    productions' fixed charges (a fixed charge has no family to recompute them from)."""

    rules: tuple[str, ...]
    start: str
    rule: str
    second: tuple[str, ...]  # G_2's rules, as named in the composition
    target: str  # G_2's start, as named in the composition
    removed: Mapping[str, tuple[Production, ...]]  # X and the rules pruned with it
    produced: Grammar = field(repr=False)  # the composition, the grammar `Cut` applies to
    rows: Mapping[str, tuple[float, ...]] = field(default_factory=dict)
    charges: Mapping[str, tuple[float, ...]] = field(default_factory=dict)
    change: "Compose | None" = field(default=None, repr=False, compare=False)  # the composition itself: it undoes a `Cut`


@dataclass(frozen=True, eq=False)
class Compose(StructureChange):
    """`G_1[X := s_2]`: substitute `second` for the rule `rule` of the grammar it is applied to."""

    # VII.D23: a composition, from the first input
    recorded = (
        "PricedGrammars.Skeleton.composeRecorded",
    )

    second: PricedGrammar
    rule: str

    def __post_init__(self) -> None:
        set_frozen(self, second=_summand(self.second, "compose"))

    def several_inputs(self) -> tuple[PricedGrammar, ...]:
        return (self.second,)

    def skeleton(self, grammar: Grammar) -> Skeleton:
        X = self.rule
        grammar.rule_index(X)
        if grammar.start == X:
            raise Refused(f"{self.describe()}: the substituted rule must not be the start, and {X!r} is the start (VII.D9)")
        g2 = self.second.grammar
        names = renamed(g2, set(grammar.rules), "2")
        redirect = {R: R for R in grammar.rules} | {X: names[g2.start]}
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for R in grammar.rules:
            if R != X:
                rules[R] = [relabelled(p, redirect) for p in grammar.rule(R)]
                correspondence += [(grammar.production_positions[p.key],) for p in grammar.rule(R)]
        for R in g2.rules:
            rules[names[R]] = [relabelled(p, names) for p in g2.rule(R)]
            correspondence += [()] * len(g2.rule(R))
        new = Grammar(rules, start=grammar.start)
        removed = {R: grammar.rule(R) for R in grammar.rules if R not in new.rule_positions}
        kept = [k for k, R in enumerate(R for R in rules for _ in rules[R]) if R in new.rule_positions]
        record = ComposeRecord(grammar.rules, grammar.start, X, tuple(names.values()), names[g2.start],
                               removed, new)
        return Skeleton(new, record, tuple(correspondence[k] for k in kept))

    def priced_record(self, record: ComposeRecord, old: PricedGrammar) -> ComposeRecord:
        same_family(self, old, (self.second,))
        return replace(record, rows={R: tuple(old.shares.row(R)) for R in record.removed},
                       charges={R: tuple(old.charge.row(R)) for R in record.removed}, change=self)

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`G_1`'s productions their own fixed charge, `G_2`'s theirs (no production is new)."""
        second = iter(self.second.charge.array)
        return np.array([old.charge.array[o[0]] if o else next(second) for o in skeleton.correspondence])

    def fixed_log_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The two charges in logarithms."""
        logs, second = old.resolved_charge.absolute_logs, iter(self.second.resolved_charge.absolute_logs)
        return np.array([logs[o[0]] if o else next(second) for o in skeleton.correspondence])

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`G_1`'s rows carried, `G_2`'s own shares."""
        second = iter(self.second.shares.array)
        return np.array([old.shares.array[o[0]] if o else next(second) for o in skeleton.correspondence])

    def inverse(self, record: ComposeRecord) -> "Cut":
        return Cut(record)


@dataclass(frozen=True)
class Cut(StructureChange):
    """Cut a composition at `G_2`'s start and reinstate the recorded rules (VII.13(a)): `G_1` returns."""

    # VII.D23: the composition's inverse
    recorded = (
        "PricedGrammars.Skeleton.composeRecorded",
        "PricedGrammars.Skeleton.RecordedChange.inverse",
    )

    record: ComposeRecord

    def skeleton(self, grammar: Grammar) -> Skeleton:
        rec = self.record
        kept_rules = tuple(R for R in rec.rules if R not in rec.removed)
        check_result_of(self, grammar, rec.produced)
        back = {R: R for R in kept_rules} | {rec.target: rec.rule}
        rules: dict[str, list[Any]] = {}
        correspondence: list[tuple[int, ...]] = []
        for R in rec.rules:
            if R in rec.removed:
                rules[R] = [production_entry(p.body, p) for p in rec.removed[R]]
                correspondence += [()] * len(rec.removed[R])
            else:
                rules[R] = [relabelled(p, back) for p in grammar.rule(R)]
                correspondence += [(grammar.production_positions[p.key],) for p in grammar.rule(R)]
        return Skeleton(Grammar(rules, start=rec.start), None, tuple(correspondence))

    def keep(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`G_1`'s rows carried; the reinstated rules their recorded rows (VII.D20)."""
        rows = iter([m for R in self.record.rules if R in self.record.removed for m in self.record.rows[R]])
        return np.array([old.shares.array[o[0]] if o else next(rows) for o in skeleton.correspondence])

    def fixed_charge(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        rec = self.record
        values = iter([c for R in rec.rules if R in rec.removed for c in rec.charges[R]])
        return np.array([old.charge.array[o[0]] if o else next(values) for o in skeleton.correspondence])

    def inverse(self, record: Any) -> StructureChange:
        """The composition again."""
        if self.record.change is None:
            raise Refused("Cut: the record does not hold the composition it cut: compose the second grammar again")
        return self.record.change


# -- the two-grammar entries (`scfg.union`, `scfg.compose`) -----------------------------------------


def union(first: PricedGrammar, *others: PricedGrammar, start_shares: Any = None,
          mixture: Any = None, shares: Any = Keep(), new_charge: Any = None):
    """Several priced grammars as one, under a fresh start that chooses among them (VII.D9, VII.24).

    `scfg.union(p, q, mixture=[0.3, 0.7])` draws from `p` 30% of the time and from `q` 70%; the
    result is a `Change` whose `.priced` is the union. Every summand is a priced grammar (or a record
    carrying one). The start row is given by one of two keywords: `start_shares`, one share per summand (equal by
    default), or `mixture`, the probability `ν_i` of each summand (the MODEL AVERAGE), whose start shares are read
    off by the chart on the start row alone, `m^⊔_i = k ν_i Γ̄^⊔_i / Σ_j ν_j Γ̄^⊔_j` (VII.24(b)).

    Either is a share choice for the START ROW only (G78: every share choice is safe); every other row is what the
    policy hands on — under KEEP each summand's own shares, or, for summands all at the same one of the program's own
    bases, that base recomputed on the union skeleton (VII.D20) — and the whole is a per-rule assembly of share
    vectors, safe by G44. The mixture is over the summands as priced in the union (VII.24(c)): `p` and `q` themselves
    under carried shares (VII.24(a)); the recomputed base's rows at a base (see `Union`).

    Lean: `PricedGrammars.Book.ChapterVII.handOn_safe`, `PricedGrammars.Book.ChapterVII.baseShares_safe`,
    `PricedGrammars.Book.ChapterVI.shareMixing_safe`."""
    change = Union(others, start_shares=start_shares, mixture=mixture)
    return change.apply(first, shares, new_charge)


def compose(first: PricedGrammar, second: PricedGrammar, rule: str, shares: Any = Keep()):
    """COMPOSITION `first[rule := start of second]` (`Compose`): every reference to `rule` in `first`
    now derives `second`'s language; returns a `Change`."""
    return Compose(second, rule).apply(first, shares)


def _summand(value: Any, what: str) -> PricedGrammar:
    """A summand read as a pricing (a record's `.priced`), or `WrongType` saying what to pass."""
    priced = priced_of(value)
    if isinstance(priced, PricedGrammar):
        return priced
    if isinstance(priced, Grammar):
        raise WrongType(f"{what}: every grammar must be priced; pass g.price() (or another pricing of "
                        "it), not the bare Grammar")
    if isinstance(priced, (list, tuple, np.ndarray)) and all(isinstance(v, (int, float, np.number))
                                                            for v in np.ravel(priced)):
        raise WrongType(f"{what}: numbers among the grammars; a mixture or start shares is a keyword: "
                        f"{what}(p, q, mixture=[0.3, 0.7])")
    raise WrongType(f"{what}: expected priced grammars, got {type(value).__name__}")


# -- the divergence cells of VII.28(d): the union and the composition ---------------------------------------------


def _union_change(change: Any, what: str) -> Change:
    if not isinstance(change, Change) or not isinstance(change.change, Union):
        raise WrongType(f"{what}: takes the Change a union returned (scfg.union(...) or Union(...).apply(...))")
    return change


def summand_divergence(change: Change, index: int = 0) -> float:
    """How far one summand of a union is from the whole, `−ln ν_i` in nats (VII.28(d), the union): the divergence of
    summand `index`'s law, read through the root the union prepends, from the whole's law, `ν_i` the whole's
    probability of `s_⊔ → ⟨s_i⟩`. Takes the `Change` a union returned; summand 0 is the grammar the union was applied
    to. "A summand's law" is the law on the union's skeleton whose start row puts
    all its mass on `s_⊔ → ⟨s_i⟩` and whose rows at the summand are the union's own (II.D14's mask law); the
    order is the summand's law first (the reverse order is infinite and is not stated). A float reading;
    nothing is installed.

    Lean: `PricedGrammars.Book.ChapterVII.unionGraph_summand_divergence`,
    `PricedGrammars.Skeleton.unionGraph_summand_divergence`."""
    change = _union_change(change, "summand_divergence")
    rec = change.record
    if not whole_number(index, "summand_divergence: index") < len(rec.starts):
        raise InvalidArgument(f"summand_divergence: index is in 0..{len(rec.starts) - 1}, got {index}")
    return float(-np.log(change.priced.probabilities.row(rec.fresh)[index]))


def union_divergence(change: Change, direction: str, start: str | None = None) -> float:
    """`Change.divergence` at a union (VII.28(d), the union): the law of `G`, the first summand, read through the root
    the union prepends, against the law of the whole. `start` is a rule of the union, by default its fresh start.

    From the fresh start, `"back"` (the law of `G` first) is `−ln ν_1 + KL_{s_1}(P_G ‖ P_⊔|_G)` by the chain rule at the
    root (II.28(a): one visit to `s_⊔`, then the summand's rows), `P_⊔|_G` the union's rows on `G`'s rules. At KEEP the
    second term is zero (VII.24(a)) and the value is the book's `−ln ν_1` (`summand_divergence`). `"forward"` (the
    whole first) is `inf` when there is another summand: the whole puts mass `ν_j > 0` on derivations the law of `G`
    does not reach (elementary, not a statement of the book).

    From a rule of the first summand no root is passed, and the value is the divergence between the union's rows and
    those of `G`. From a rule of another summand it is refused: no derivation of `G` is read there."""
    change = _union_change(change, "divergence")
    source, rec, whole = change.applied_to(), change.record, change.priced
    carried = Select(rec, 0).apply(whole, Keep()).priced
    name = rec.fresh if start is None else whole.grammar.rules[whole.grammar.rule_index(start)]
    if name != rec.fresh:
        rule = {new: old for old, new in rec.names[0].items()}.get(name)
        if rule is None:
            raise Refused(f"{change.change.describe()}: rule {name!r} belongs to another summand, so no derivation of the "
                          "first is read from it; take `start` in the first summand, or leave it out")
        first, second = (carried, source) if direction == "forward" else (source, carried)
        return float(measure.divergence(first, second, rule))
    if direction == "forward":
        return math.inf if len(rec.starts) > 1 else float(measure.divergence(carried, source))
    return summand_divergence(change, 0) + float(measure.divergence(source, carried))


def context_law(priced: Any, rule: str, held_value: float, charge: Any = None) -> PricedGrammar:
    """The law of `priced` above a rule: its grammar with `rule` (`X`) made a leaf of the solved charge `held_value`
    (`u`), priced again (VII.28(d), the composition). Returns the pricing of that smaller grammar; `priced` is not
    changed.

    The smaller grammar has no `X`, none of its productions, and no reference to it (tokens are kept); the rules
    reached only through `X` are pruned, since no derivation from the start visits them. A production `p` that
    referenced `X` carries what it held, `γ_p + c_p(X)·u`, and the shares are those of `priced`. `charge` replaces the
    charge `γ` in force: an array over the productions of `priced`, or `{(rule, i): value}` over the productions of
    every rule other than `X`.

    At `u = Γ̄(X)` and the charge in force, the rows are those of `priced` on the rules that remain. A cut pricing
    (a component family's, II.D13) is read on its own cut: a production holds the value of a rule it references,
    `X` included, where that rule lies in the component of its own rule in `priced`, and nothing elsewhere.

    Lean: `PricedGrammars.Book.ChapterVII.compositionContextLaw`, on `PricedGrammars.Skeleton.layerSkeleton`,
    `PricedGrammars.Skeleton.layerCharge` and `PricedGrammars.Skeleton.layerShares`; the rows are clause (b) of
    `PricedGrammars.Book.ChapterVII.composeGraph_contextLaw_treeDivergence`, a statement about a charge on the full
    grammar. On a cut the same equations are read on the cut skeleton."""
    priced = pricing(priced, "context_law")
    g = priced.grammar
    g.rule_index(rule)
    if rule == g.start:
        raise InvalidArgument(f"context_law: the rule must not be the start, and {rule!r} is the start (VII.D9: X ≠ s_1)")
    u = float(held_value)
    if not np.isfinite(u) or u <= 0:
        raise InvalidArgument(f"context_law: the held value is a positive number, got {held_value!r}")
    if charge is None:
        log_gamma = _logs(priced.charge)
    elif isinstance(charge, Mapping):
        missing = [q.key for q in g.productions if q.rule != rule and q.key not in charge]
        if missing:
            raise InvalidArgument(f"context_law: charge has no value at {missing[0]}")
        log_gamma = _log_charge([1.0 if q.rule == rule else charge[q.key] for q in g.productions], g)
    else:
        log_gamma = _log_charge(charge, g)
    component = {R: int(k) for R, k in zip(g.rules, g.component_of)}
    return _held_law(priced, rule, math.log(u), log_gamma, component if priced.cut else None)


def _logs(values: NamedArray) -> np.ndarray:
    """The logarithms of a pricing's positive values: those it holds, else of the floats."""
    log = getattr(values, "log", None)
    return np.log(values.array) if log is None else log


def _log_charge(values: Any, grammar: Grammar) -> np.ndarray:
    values = np.asarray(values, dtype=float)
    if values.shape != (len(grammar.productions),):
        raise InvalidArgument(f"context_law: charge has one value per production ({len(grammar.productions)})")
    for p, value in zip(grammar.productions, values):
        if not 0 < value < math.inf:
            raise InvalidArgument(f"context_law: a charge is a positive number, got {value!r} at {p.key}")
    return np.log(values)


def _held_law(priced: PricedGrammar, rule: str, log_u: float, log_gamma: np.ndarray,
              component: Mapping[str, int] | None) -> PricedGrammar:
    """`context_law` at the logarithms of the held value and of the charge. `component` gives, for a cut pricing, the
    component each rule lies in there: a production holds a reference only inside its own; None holds every one."""
    g = priced.grammar
    layer = Grammar({R: [production_entry([x for x in p.body if not (isinstance(x, Ref) and x.name == rule)], p)
                         for p in g.rule(R)] for R in g.rules if rule != R}, start=g.start)
    at = np.array([g.production_positions[q.key] for q in layer.productions])
    held = np.array([g.productions[k].refs.count(rule) for k in at], dtype=float)
    if component is not None:
        held *= [component[q.rule] == component[rule] for q in layer.productions]
    with np.errstate(divide="ignore"):
        log_charge = np.logaddexp(log_gamma[at], np.log(held) + log_u)
    log_shares = _logs(priced.shares)[at]
    if component is None:
        return price(layer, np.exp(log_charge), log_shares=log_shares)
    # Without `X` a component of `priced` may fall apart. A reference between two of its parts is still held there, but
    # it is outside the cut of the layer: its value goes into the charge, one part above another at each pass.
    row, part = layer.rule_positions, layer.component_of
    across = [(k, row[S]) for k, q in enumerate(layer.productions) for S in q.refs
              if component[S] == component[q.rule] and part[row[S]] != part[row[q.rule]]]
    log_total = log_charge
    for _ in layer.condensation:
        with np.errstate(under="ignore"):
            result = price(layer, Resolved(np.exp(log_total), True, log_values=log_total), log_shares=log_shares)
        solved, previous, log_total = _logs(result.solved_charge), log_total, log_charge.copy()
        for k, S in across:
            log_total[k] = np.logaddexp(log_total[k], solved[S])
        if np.array_equal(log_total, previous):
            break
    return result


@dataclass(frozen=True)
class ContextDivergence:
    """VII.28(d)'s composition cell, float readings: `value`, II.28's divergence from `s_1` of `composed` from
    `base`, in nats; `base`, the context law of `G_1` at `X` at `base_held_value = Γ̄_1(X)` and `G_1`'s charge;
    `composed`, the context law at `composed_held_value = Γ̄_2(s_2)` and the composition's charge on `G_1`'s rules."""

    value: float
    base_held_value: float
    composed_held_value: float
    base: PricedGrammar
    composed: PricedGrammar


def context_divergence(change: Change) -> ContextDivergence:
    """How far a composition `G_1[X := s_2]` moves the law of `G_1` above the substituted rule `X`, in nats (VII.28(d), the
    composition). Takes the `Change` that `scfg.compose` returned; returns the value with the two laws it compares.

    A composition has no derivation map, so the two grammars are compared on what they share: the rules of `G_1` with
    `X` a leaf (`context_law`). The composition's law there holds `Γ̄_2(s_2)` at `X` and has the composition's charge on
    the rules of `G_1`; `G_1`'s holds `Γ̄_1(X)` and has its own charge. The value is the divergence of the first from the
    second, from `s_1`, both at the shares of `G_1`. It is finite, and zero when the charges agree and the two held
    values are equal. The held values are the solved charges the two inputs carry; the policy the change was applied
    with is not read, and nothing is installed.

    Each law is its own grammar's pricing on those rules: `G_1`'s own rows, and the composition's at the composed shares
    (KEEP's). In a cut pricing (a component family's, II.D13) each is read on the cut of its own grammar; `s_2`
    never lies in a component of `G_1`, so there the composition's productions hold nothing for it.

    Lean: `PricedGrammars.Book.ChapterVII.composeGraph_contextLaw_treeDivergence`, a statement about a
    charge on the full grammar."""
    if not isinstance(change, Change) or not isinstance(change.change, Compose):
        raise WrongType("context_divergence: takes the Change a composition returned (scfg.compose(...))")
    source, comp, whole = change.applied_to(), change.change, change.priced
    X, second, g = comp.rule, comp.second, source.grammar
    composed_charge, positions = _logs(whole.charge), whole.grammar.production_positions
    log_gamma = _logs(source.charge).copy()
    for k, p in enumerate(g.productions):
        if p.rule != X and p.key in positions:
            log_gamma[k] = composed_charge[positions[p.key]]
    log_base = float(_logs(source.solved_charge)[g.rule_positions[X]])
    log_composed = float(_logs(second.solved_charge)[second.grammar.start_index])
    own = joined = None
    if source.cut:
        own = {R: int(k) for R, k in zip(g.rules, g.component_of)}
        joined = {R: int(k) for R, k in zip(whole.grammar.rules, whole.grammar.component_of)}
        joined[X] = joined[change.record.target]  # `X` is a leaf that stands for `s_2`
        for R in g.rules:
            joined.setdefault(R, -1)  # pruned with `X`: read by no derivation from the start
    base = _held_law(source, X, log_base, _logs(source.charge), own)
    composed = _held_law(source, X, log_composed, log_gamma, joined)
    return ContextDivergence(float(measure.divergence(composed, base)), math.exp(log_base), math.exp(log_composed),
                             base, composed)
