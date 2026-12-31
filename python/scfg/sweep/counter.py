"""The stage law on the counter skeleton: rows by the base's conditionals, shares by the chart.

The counter skeleton `G^𝒥` is CONSTRAIN of the grammar by the node counter `𝒜_𝒥` (V.D16,
`structure/automaton_product.py`). For a member `Q ∈ F_𝒥(P)` with size law `q`, the *law of `Q` on `G^𝒥`*
(V.D17) has the start row

    μ(s* → ⟨(s, k)⟩) = q_k  (k < 𝒥),      Σ_{n ≥ 𝒥} q_n  (k = 𝒥),

and below the start the base's rows conditioned on the count class,

    μ((p, k_1, …, k_r) | (R, k)) = P(p|R) Π_i p_{S_i}(k_i) / p_R(k),

with `p_R(k) = P_R(|τ| = k)` for `k < 𝒥` and `P_R(|τ| ≥ 𝒥)` at `k = 𝒥` (the size tables, II.47).
Its forgetting image is `Q` (V.30(b),(c)). The stage law's *door share vector* is `m = χ_{γ^𝒥}^{-1}(μ)`, the
share vector the chart reads off `μ` at the charge lifted by copying — each product production carries its original's
content, so a data family charges it as the original; the fresh start productions carry one
reference, no tokens and zero cost (`γ₀`). The program never builds this skeleton to draw: the stage
law is drawn top-down (`topdown.py`) and `m` is a theorem's object (V.30(c), VII.46(a)), formed here
only to check a stage law against.
At a fixed frontier only the start row moves (V.30(d)): the skeleton, the rows below the start and
the lifted charge are kept per frontier, and each stage's solve is warm-started.

## Implements
V.D16, V.D17, V.30 (G64).

## Scope
For checking only: the sweep never draws from here (the stage law is drawn top-down and `G^𝒥` never built;
`topdown.py` draws). The charge on `G^𝒥` is the one the door share vector is read at — the base's own charge lifted by copying, the fresh start at
its content's step value (`1` unless a data family reads that content otherwise); a cut base
(V.D11) has its frozen charge copied and `G^𝒥` is priced whole, not re-based (the book's theorems V.30(a) and V.30(c), `PricedGrammars.Book.ChapterV.counterSkeleton_admissible_install`,
`PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart`). The pricing here is in floats: a frozen charge below the smallest
double (a large grammar's Diversity charge) is past what is read here: it is for small
grammars.
"""

from __future__ import annotations

import math
from collections import OrderedDict
from dataclasses import dataclass, field

import numpy as np

from .. import flat, priced
from ..charge import DataCharge, Resolved
from ..counting import SizeTables
from ..errors import Refused
from ..priced import PricedGrammar
from ..structure import NodeCounter, Product, memory_estimate, product_skeleton
from .family import Member
from .finite import is_finite
from .topdown import FRESH_CONTENT

TOO_LARGE_REMEDY = (
    "remedies: a larger budget δ (the frontier, and with it the skeleton, shrinks as δ grows), or "
    "larger limits (Sweep(max_productions=..., max_memory=...)) on a machine with the memory. "
    "The stage's draws need no counter copy (Stage.draw)"
)


@dataclass(eq=False)
class CounterSkeleton:
    """`G^𝒥` with the base's conditional rows below the start and the lifted charge, per frontier."""

    product: Product
    rows_below: np.ndarray  # μ(p, k…| R, k) on product productions; NaN at the fresh start
    resolved: Resolved  # γ^𝒥: the family on G^𝒥, or the lifted fixed charge; cut for a cut base (V.D11)
    warm: np.ndarray | None = None
    pricings: dict[int, PricedGrammar] = field(default_factory=dict)  # stage index → its pricing here

    @property
    def charge(self) -> np.ndarray:
        """`γ^𝒥`, one value per production of `G^𝒥`."""
        return self.resolved.values

    @property
    def cut(self) -> bool:
        """Whether `G^𝒥` is priced on its cut skeleton (a cut base, V.D11)."""
        return self.resolved.cut

    @classmethod
    def build(
        cls,
        base: PricedGrammar,
        tables: SizeTables,
        frontier: int,
        start_states=None,
        max_productions: int | None = 1_000_000,
        max_memory: float | None = None,
    ) -> "CounterSkeleton":
        """`G^𝒥` for `base` at frontier `𝒥`; refused (never a raw `MemoryError`) past `max_productions`
        productions or `max_memory` bytes by `structure.memory_estimate`, before it is built."""
        g = base.grammar
        try:
            product = product_skeleton(g, NodeCounter(frontier), start_states, max_productions=max_productions,
                                max_memory=max_memory)
        except Refused as err:
            raise Refused(f"the counter skeleton at frontier={frontier}: {err.reason}; {TOO_LARGE_REMEDY}"
                          + ("" if is_finite(g) else ", nor does Laps, the lap sweep")) from err
        tables.resolve_tails(frontier)  # p_R(≥𝒥) to relative 1e-9 at every rule
        log_P = base.probabilities.log
        rows = np.full(len(product.grammar.productions), np.nan)
        for pos, q in enumerate(product.grammar.productions):
            origin = product.origin[q.key]
            if origin is None:
                continue
            rule, k = product.rule_state[q.rule]
            kids = [product.rule_state[s][1] for s in q.refs]
            log_value = log_P[origin] - _log_class_mass(tables, rule, k, frontier)
            for child, k_i in zip(g.productions[origin].refs, kids):
                log_value += _log_class_mass(tables, child, k_i, frontier)
            # clamped at one against rounding: the conditional row is a probability, read through χ⁻¹ below
            rows[pos] = math.exp(min(log_value, 0.0)) if log_value > -math.inf else 0.0
        keep = np.isnan(rows) | (rows > 0)  # a class the floats give no mass is masked (I.D13)
        product, positions = product.restricted(keep)
        rows = rows[positions]
        # the base's own charge lifted by copying (PricedGrammars.Book.ChapterV.counterSkeleton_admissible_install): a copy carries its original's value, the fresh
        # start its content's step value (a data family's own reading of that content; 1 otherwise); a cut
        # base's frozen charge is copied, never re-based on G^𝒥, and G^𝒥 is priced whole (PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart)
        log_gamma = flat.log_law(base.charge)
        fresh = base.family.of(FRESH_CONTENT) if isinstance(base.family, DataCharge) else 1.0
        log_lift = np.array([
            math.log(fresh) if product.origin[q.key] is None else log_gamma[product.origin[q.key]]
            for q in product.grammar.productions
        ])
        with np.errstate(under="ignore"):
            gamma = np.exp(log_lift)
        return cls(product, rows, Resolved(gamma, False, base.family if isinstance(base.family, DataCharge) else None))

    def start_row(self, member: Member) -> np.ndarray:
        """`q_k` per fresh start production, in the product's start order (zero classes masked)."""
        q = dict(zip(member.classes.sizes.tolist(), member.class_law.tolist()))
        return np.array([q.get(self.product.start_state[p.key], 0.0)
                         for p in self.product.grammar.rule(self.product.grammar.start)])

    def law(self, member: Member) -> np.ndarray:
        """The law of `Q` on `G^𝒥` (V.D17): the member's start row over the base's conditionals."""
        rows = self.rows_below.copy()
        start = self.product.grammar.rule(self.product.grammar.start)
        rows[[self.product.grammar.production_positions[p.key] for p in start]] = self.start_row(member)
        return rows

    def price(self, member: Member) -> PricedGrammar:
        """For checking only: the skeleton priced at the door share vector `m = χ_{γ^𝒥}^{-1}(μ)`; the pricing
        output is the stage law."""
        rows = self.law(member)
        with np.errstate(divide="ignore"):  # a class of mass zero has the share zero
            log_m = priced.log_read_off(self.product.grammar, np.log(rows), self.resolved)
        result = priced.price(self.product.grammar, self.resolved, log_shares=log_m, warm_start=self.warm)
        self.warm = result.solved_charge.array
        return result


class SkeletonCache:
    """The counter skeletons a sweep holds, and their stage pricings, within `max_memory` bytes.

    Each skeleton is charged `structure.memory_estimate` of its product; past the limit the least
    recently used skeletons are released with their pricings and rebuilt when asked for again (a
    stage is a function of the count, so a rebuilt one is the same law; its solve starts cold). The
    skeleton in use is never released, so one stage always fits if it passed the pre-build estimate.
    """

    def __init__(self, base: PricedGrammar, tables: SizeTables, max_productions: int | None,
                 max_memory: float | None):
        self.base, self.tables = base, tables
        self.max_productions, self.max_memory = max_productions, max_memory
        self._held: OrderedDict[tuple, tuple[CounterSkeleton, int]] = OrderedDict()

    def skeleton(self, frontier: int, positive: tuple[int, ...]) -> CounterSkeleton:
        """The counter skeleton at a frontier and its positive classes, held or built."""
        key = (frontier, positive)
        if key in self._held:
            self._held.move_to_end(key)
            return self._held[key][0]
        sk = CounterSkeleton.build(self.base, self.tables, frontier, positive,
                                   max_productions=self.max_productions, max_memory=self.max_memory)
        g = sk.product.grammar
        self._held[key] = (sk, memory_estimate(len(g.productions), len(g.rules)))
        while (self.max_memory is not None and len(self._held) > 1
               and sum(est for _, est in self._held.values()) > self.max_memory):
            self._held.popitem(last=False)  # the least recently used, with its pricings
        return sk

    def pricing(self, index: int, frontier: int, positive: tuple[int, ...], member: Member) -> PricedGrammar:
        """Stage `index`'s pricing on its skeleton, priced once while the skeleton is held."""
        sk = self.skeleton(frontier, positive)
        if index not in sk.pricings:
            sk.pricings[index] = sk.price(member)
        return sk.pricings[index]

    @property
    def held(self) -> int:
        """How many skeletons are held now."""
        return len(self._held)


def _log_class_mass(tables: SizeTables, rule: str, k: int, frontier: int) -> float:
    """`ln p_R(k)`: `P_R(|τ| = k)` for `k < 𝒥`, `P_R(|τ| ≥ 𝒥)` at `k = 𝒥` (in logs: tails can be tiny)."""
    return float(tables.log_mass(rule)[k]) if k < frontier else tables.log_mass_tail(rule, frontier, outward=False)
