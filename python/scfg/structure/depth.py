"""DEPTH-LIMIT (VII.D14): the depth-indexed unrolling; grow, full and ramped; the exact depth limit.

`DepthLimit(K, mode)` builds the depth-unrolled skeleton `G^{[K]}`: a copy `R_d0`, `R_d1`, … of every
rule per depth `d = 0, …, K − 1` from the root, the production `(p, d)` of the copy at depth `d`
referencing the copies at depth `d + 1`, and at depth `K − 1` only the terminal productions (no
references). `mode="full"` masks, in addition, every terminal production at depths `d < K − 1` (every node
applying a terminal production at depth `K − 1`, the root at depth 0; "every leaf at depth `K`" counts the root at
depth 1). The result is restricted to its productive part from `s_d0` and preconditioned;
refused, with the reason, exactly when no derivation meets the bound (VII.26(a)). Forgetting the
depths is a bijection onto the base derivations of height at most `K` (grow), or with every terminal node at
depth `K − 1` (full; VII.26(a), the library's `PricedGrammars.Skeleton.fullMask`): the skeleton is the state synchroniser over the depths at the depth mask, built by
`synchronised_skeleton` (VII.D24, VII.43(a);
`PricedGrammars.Skeleton.growGrammar_eq_atStart`,
`PricedGrammars.Skeleton.fullGrammar_eq_atStart`), whose runs are unique and exist
exactly at the derivations meeting the bound (`PricedGrammars.Skeleton.run_depthMask_theory`,
`PricedGrammars.Skeleton.run_fullMask_theory`).
`ramped(priced, low, high, mode)` is the union (VII.D9) of the depth limits at `low, …, high` with
declared start shares or a mixture.

Shares (VII.D20). KEEP: each copy `(R, d)` takes `R`'s shares, each row rescaled after the depth mask.
LAW: the law of `G` conditioned on the kept derivation set (height at most `K` for grow), read on the
unrolled skeleton, read off by the chart (VII.26(e): a depth limit is not a conditioning; this is
the measurement). Under a data-charge family at KEEP from every share vector `m` of `G` (equal shares
the case `m = 𝟙`, VII.26(c)) the grow grammar's pricing returns to the base pricing at `m` as `K` grows
(VII.26(c′)): for `K − d > depth_max` (the largest productive depth of `G`, I.D1) every production survives at
the kept copy `(R, d)` and `Γ̄((R, d)) = Φ_{γ,m}(Γ̄((·, d+1)))(R)`, so `Γ̄((R, d)) → Γ̄_m(R)` and the rows
`P((p, d) | (R, d)) → P_m(p | R)` at the solver's geometric rate at `m`, and every base derivation's
probability under `G^{≤K}` tends to its probability at `m` (the book's theorems `PricedGrammars.Book.ChapterVII.depthLimit_keep_recursion`, `PricedGrammars.Book.ChapterVII.depthLimit_keep_rows`,
`PricedGrammars.Book.ChapterVII.depthLimit_keep_derivation`; Lean `PricedGrammars.Skeleton.depthLimit_keep_recursion`,
`PricedGrammars.Skeleton.depthLimit_keep_rows`,
`PricedGrammars.Skeleton.depthLimit_keep_derivation`).

The *exact* depth limit — the base given height at most `K` — is `exact_depth_limit(priced, K)`:
CONSTRAIN by the height automaton (`HeightAutomaton(K)`) at its conditional share vector (VII.39). It
returns to the base under every family. CONSTRAIN by the height automaton at equal shares is the
bottom-up-height form of VII.26(b): the same derivation set, a different pricing that need not return
to the base; it is not the program's depth limit.

The record (VII.D22) is the rows of `G` themselves (the source priced grammar): the inverse forgets
the depths and unmasks (`Reinstate`), returning the original priced grammar at KEEP (VII.38(e)).

## Implements
VII.D14, VII.26 (G58: (a) refused iff nothing meets the bound, the bijection; (c) the return to the
base at equal shares and (c′) at KEEP from every share vector; (e) the witness), VII.39 (G58, G49: the exact depth limit), the depth-limit rows of VII.D20,
VII.D22, VII.38(e).

## Scope
Copy names are `R_d0`, `R_d1`, … (primed if taken). Under a component-supplied family a new base is
solved on the depth-indexed grammar (VII.D3(b), `change.py`); VII.26(d)'s witness that it need not return
is tested in `tests/test_diversity.py`.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any

import numpy as np

from ..derivation import Derivation
from ..errors import InvalidArgument, Refused
from ..grammar import Grammar, ProductionKey
from ..priced import PricedGrammar, priced_of
from ..sample import whole_number
from .automaton import HeightAutomaton
from .automaton_product import DEFAULT_MAX_MEMORY, require_room, synchronised_skeleton
from .change import Chain, Change, Skeleton, StructureChange, chain, fresh_name, own_derivation
from .constrain import Constrain, base_rows, conditional_rows, log_base_rows
from .mask import log_conditioned_rows
from .policy import Keep, Law, share_policy
from .reinstate import Reinstate, SourceRecord
from .union import Union

MODES = ("grow", "full")


@dataclass(frozen=True)
class DepthLimit(StructureChange):
    """The depth limit at bound `K` (VII.D14): `mode` is `"grow"` (height at most `K`; a leaf production has height
    one, `Derivation.height`) or `"full"` (every leaf at height `K`)."""

    # VII.D23: ONE recorded change each: `mode="grow"` and `mode="full"`
    recorded = (
        "PricedGrammars.Skeleton.depthRecorded",
        "PricedGrammars.Skeleton.fullRecorded",
    )

    bound: int
    mode: str = "grow"
    max_productions: int | None = 1_000_000
    max_memory: float | None = DEFAULT_MAX_MEMORY

    def __post_init__(self) -> None:
        whole = isinstance(self.bound, (int, np.integer)) and not isinstance(self.bound, bool)
        if not whole or self.bound < 1 or self.mode not in MODES:
            raise InvalidArgument(f"DepthLimit: K a whole number >= 1 and mode in {MODES}, got {self.bound!r}, {self.mode!r}")

    def kept(self, p_refs: int, d: int) -> bool:
        """Whether a production with `p_refs` references is kept at depth `d` before the restriction."""
        if d == self.bound - 1:
            return p_refs == 0
        return p_refs > 0 or self.mode == "grow"

    def skeleton(self, grammar: Grammar) -> Skeleton:
        """The depth-unrolled skeleton through `synchronised_skeleton`: the state synchroniser over the
        depths `d < K` (one label per production, every reference at `d + 1`) at the depth mask `kept`,
        from `(s, 0)`.

        Lean: `PricedGrammars.Skeleton.growGrammar_eq_atStart`, `PricedGrammars.Skeleton.fullGrammar_eq_atStart`."""
        K = self.bound
        require_room(self.describe(), K * len(grammar.productions), K * len(grammar.rules),
                     self.max_productions, self.max_memory)  # the unrolling, before it is built
        names: dict[tuple[str, int], str] = {}
        taken: set[str] = set()
        for d in range(K):  # every copy's name, primed among the copies (d-major, rule order)
            for R in grammar.rules:
                names[(R, d)] = fresh_name(f"{R}_d{d}", taken.__contains__)
                taken.add(names[(R, d)])
        built = synchronised_skeleton(
            grammar,
            labels=lambda copy: ((p, None) for p in grammar.rule(copy[0])),
            next=lambda copy, p, label: (copy[1] + 1,) * len(p.refs),
            kept=lambda copy, p, label: self.kept(len(p.refs), copy[1]),
            start=(grammar.start, 0),
            copies=names,
            name=names.__getitem__,
            refused=(f"{self.describe()}: no derivation from {grammar.start!r} meets the bound "
                     f"K = {K} ({self.mode})"),
        )
        new = built.grammar
        origin = [built.origin[q.key] for q in new.productions]
        return Skeleton(new, SourceRecord(None, new.rules, tuple(origin), new), tuple((o,) for o in origin))

    def priced_record(self, record: SourceRecord, old: PricedGrammar) -> SourceRecord:
        return replace(record, source=old, change=self)

    def carried_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """The law of `G` given the kept derivation set, as rows on the unrolled skeleton; `Law()` installs
        the one share vector whose pricing output they are.

        Lean: `PricedGrammars.Skeleton.law_keeps_depthConditionedRows` (grow),
        `PricedGrammars.Skeleton.law_keeps_fullConditionedRows` (full)."""
        return conditional_rows(skeleton.grammar, base_rows(old, skeleton))

    def carried_log_law(self, old: PricedGrammar, skeleton: Skeleton) -> np.ndarray:
        """`carried_law` in logarithms (no underflow)."""
        return log_conditioned_rows(skeleton.grammar, log_base_rows(old, skeleton))

    def inverse(self, record: SourceRecord) -> Reinstate:
        return Reinstate(record)


def ramped(priced: PricedGrammar, low: int, high: int, mode: str = "grow", shares: Any = Keep(),
           start_shares: Any = None, mixture: Any = None, new_charge: Any = None) -> Change:
    """The ramped family over `low ≤ K ≤ high` (VII.D14): the union of the depth limits at each bound,
    each at the policy `shares`, under declared start shares or a mixture (VII.24(b)). The result is one `Change` from
    `priced` (`Ramp`): its maps, `applied_to()` and `undo()` read and return `priced`'s own grammar. Under a fixed
    positive charge the union's start productions `("union*", i)`, one per bound, take their values from `new_charge`."""
    low, high = whole_number(low, "ramped: low", 1), whole_number(high, "ramped: high", 1)
    if low > high:
        raise InvalidArgument(f"ramped: 1 <= low <= high, got {low}, {high}")
    limits = tuple(DepthLimit(K, mode).apply(priced, shares) for K in range(low, high + 1))
    union = Union([limit.priced for limit in limits[1:]], start_shares=start_shares, mixture=mixture).apply(
        limits[0].priced, new_charge=new_charge)
    first = chain((limits[0], union), priced_of(priced), share_policy(shares))  # the way back: the first limit undone
    origin: dict[ProductionKey, tuple[ProductionKey, ...]] = dict(first.correspondence)
    for limit, names in zip(limits, union.record.names):
        origin.update({(names[rule], i): old for (rule, i), old in limit.correspondence.items()})
    return Ramp(first.change, union.priced, first.record, origin, first.policy, union.charging, source=first.source,
                steps=first.steps, limits=limits)


@dataclass(frozen=True, eq=False, repr=False)
class Ramp(Chain):
    """What `ramped` returns: the union of `limits`, the depth limits of one pricing, as one `Change` from that
    pricing. `undo()` selects the first limit and forgets its depths; `limits[k]` is the `Change` of bound `low + k`."""

    limits: tuple[Change, ...] = ()

    def forward(self, derivation: Derivation, **options: Any) -> Derivation:
        """The image in the limit `summand` (0, the lowest bound, onward), under the union's root; by default in the
        first limit that keeps the derivation. Refused when none does."""
        unknown = sorted(set(options) - {"summand"})
        if unknown:
            raise InvalidArgument(f"ramped: forward takes summand=, got {unknown[0]}=")
        own_derivation(derivation, self.applied_to().grammar, "ramped: forward")
        limit = self.limits[0].change
        k = options.get("summand")
        if k is None:
            k = derivation.height - limit.bound
            k = max(k, 0) if limit.mode == "grow" else k
            if not 0 <= k < len(self.limits):
                raise Refused(f"ramped: forward: a derivation of height {derivation.height} meets no bound K in "
                              f"{limit.bound}..{limit.bound + len(self.limits) - 1} ({limit.mode})")
        elif not whole_number(k, "ramped: forward's summand") < len(self.limits):
            raise InvalidArgument(f"ramped: forward: summand is in 0..{len(self.limits) - 1}, got {k}")
        return self.steps[-1].forward(self.limits[k].forward(derivation), summand=k)

    def back(self, derivation: Derivation) -> Derivation:
        """The derivation of the original grammar: the union's root removed and the depths of its limit forgotten."""
        limited = self.steps[-1].back(derivation)
        return self.limits[derivation.production.index].back(limited)


def exact_depth_limit(priced: PricedGrammar, bound: int, start_states: Any = None,
                      max_productions: int | None = 1_000_000, new_charge: Any = None) -> Change:
    """The base given height at most `bound` (VII.39; a leaf production has height one, `Derivation.height`):
    CONSTRAIN by `HeightAutomaton(bound)` at its conditional share vector (`Law()`). Returns to the base as the bound
    grows, under every family. Under a fixed positive charge the fresh start's productions take their values from `new_charge`."""
    return Constrain(HeightAutomaton(bound), start_states, max_productions).apply(priced, Law(), new_charge)
