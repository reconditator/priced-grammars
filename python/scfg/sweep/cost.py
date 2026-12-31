"""The sweep's cost regime at a base: V.24(k)'s order-one gap criterion.

The *order-one gap* of a base is `gap₁(P) = 𝒫(1) − b_∞`, the pressure at order one less the
asymptotic slope (V.D19, II.D8); where it is positive and a cyclic component is reachable, every
stage law of the sweep has strength, relative entropy, frontier and expected size `O(ln N)`: the
sweep spends logarithmically many nodes per new derivation (V.24(e); G79). V.24(k) says
where the gap closes. For a reachable *rigid* component `C` (II.D9: one directed cycle, every
outside rule its stays reference having one derivation) let `u_C` be the product of its rows along
one turn of the cycle and `ν_C` the nodes per turn — the cycle's own nodes and those of the
single-derivation subtrees hanging off them; its *per-node rate* is `ln(u_C)/ν_C`. Then
`𝒫(1) ≥ ln(u_C)/ν_C` at every reachable rigid component, `gap₁(P) = 0` exactly when some reachable
rigid component attains `𝒫(1)`, and every non-rigid reachable cyclic component has its own pressure
at order one strictly above its heaviest per-node rate. Hence the gap is positive at every base at
which no reachable rigid component turns at the top rate — at every base when no reachable cyclic
component is rigid (Lean `PricedGrammars.Book.ChapterV.returnRate_le_pressure_of_isRigid`, `PricedGrammars.Book.ChapterV.orderOneGap_eq_zero_iff`, `PricedGrammars.Book.ChapterV.heaviestPerNodeRate_lt_componentPressure`,
`PricedGrammars.Book.ChapterV.orderOneGap_pos_of_forall_returnRate_ne`).

`order_one_gap(base)` reads that criterion. With no reachable rigid component the verdict is
`positive = True` by (k) alone, nothing computed. Otherwise each rigid component's rate is
rounded upward from the logarithms of the base's rows, `𝒫(1)` is read as a certified bracket (`measure.counting_sequence.
abscissa_bracket`, on certified finite/infinite verdicts of the least solution), and the gap is
certified positive when every rate so rounded lies below the bracket's certified lower end. A rigid
rate within the bracket is reported (`top`) with `positive = None`: the floats cannot tell a zero
gap from a tiny positive one, and a zero gap does not decide the cost: there is a grammar of zero gap
whose cost is logarithmic (V.24(m)(i)); on V.24′'s it is zero and the stage laws have, at the checkpoints `N`, expected size
of the order of `√N` (V.24(m)(iii),(iv)), and it is linear under a persistent heavy derivation (V.24(h)).

## Implements
V.24(k) (the criterion), V.D19 (the gap's sign), V.24(e)'s hypothesis as a reading; II.D9 (rigid).

## Scope
The gap's value `𝒫(1) − b_∞` is not computed (`b_∞` would need the heaviest per-node rate of every
non-rigid component as well); only its sign, and only where the bracket decides it. The per-node
rate reads the base's output rows in logarithms, and both sides of the comparison read the same doubles: the verdict
is about the law those doubles name; a single-derivation subtree has probability one (a
productive grammar's rule with one derivation has one production on its whole reach).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..certify import up
from ..counting.sums import longest_per_rule
from ..measure import common
from ..measure.counting_sequence import abscissa_bracket
from ..moves.frame import read_pricing
from ..systems import log_least_solution


@dataclass(frozen=True)
class RigidComponent:
    """A reachable rigid component (II.D9): `rules` its rules, `log_turn = ln u_C` the log of the
    product of its rows along one turn, `nodes = ν_C` the nodes per turn (the cycle's own and those of
    the single-derivation subtrees hanging off it); `rate = ln(u_C)/ν_C` its per-node rate."""

    rules: tuple[str, ...]
    log_turn: float
    nodes: int

    @property
    def rate(self) -> float:
        """The per-node rate `ln(u_C)/ν_C`."""
        return self.log_turn / self.nodes

    @property
    def rate_upper(self) -> float:
        """An upper end of the rate: `log_turn` is a correctly rounded sum of the rows' logarithms and the rate one
        quotient of it, each moved up by a rounding."""
        return float(up(up(self.log_turn) / self.nodes))


@dataclass(frozen=True)
class OrderOneGap:
    """V.24(k)'s reading at a base (`order_one_gap`).

    `cyclic` says a cyclic component is reachable from the start (the gap is defined only then);
    `rigid` lists the reachable rigid components with their rates; `pressure` is the certified
    bracket `(lo, hi)` of `𝒫(1)` (None when no rigid component needed it); `top` lists the rigid
    components whose rate's upper end is not below the bracket, so not certified below `𝒫(1)`; `positive` is True when the gap is
    positive (by (k): no rigid component turns at the top rate), None when not decided (a rigid rate
    within the bracket, or no cyclic reach). `logarithmic` is V.24(e)'s verdict: True exactly when
    `positive` and `cyclic`."""

    cyclic: bool
    rigid: tuple[RigidComponent, ...]
    pressure: tuple[float, float] | None
    top: tuple[RigidComponent, ...]
    positive: bool | None

    @property
    def logarithmic(self) -> bool:
        """V.24(e) applies: a cyclic reach and a positive order-one gap (logarithmic cost)."""
        return bool(self.cyclic and self.positive)


def rigid_components(priced: Any, start: str | None = None) -> tuple[RigidComponent, ...]:
    """The rigid components reachable from `start` (II.D9) with their per-node rates (V.24(k))."""
    priced = read_pricing(priced)
    g = priced.grammar
    s = common.start_index(g, start)
    reachable = common.reach(g, s)
    log_P = common.log_output(priced)
    longest = None
    out = []
    for piece in common.cyclic_pieces(g, reachable):
        inside = np.asarray(piece.inside.sum(axis=1)).ravel()  # in-component references per production
        if inside.max() > 1:
            continue  # branching: not linear
        stays = np.flatnonzero(inside > 0)
        if np.any(np.bincount(piece.rule_of[stays], minlength=len(piece.rules)) != 1):
            continue  # a rule with two stays
        outside = piece.outside[stays]
        referenced = np.unique(outside.indices)
        nodes = len(stays)  # one node per stay along the turn
        if len(referenced):
            if longest is None:
                longest = longest_per_rule(g)
            if np.any(np.isinf(longest[referenced])):
                continue  # an outside rule reaching a cycle has infinitely many derivations
            log_counts = log_least_solution(g, np.zeros(len(g.productions)), targets=referenced)
            if not np.all(log_counts[referenced] < math.log(1.5)):
                continue  # an outside rule with two derivations or more
            # one derivation each: its size is the longest (and only) one; counted with multiplicity
            nodes += int(round(float(np.asarray(outside.sum(axis=0)).ravel()[referenced] @ longest[referenced])))
        prods = piece.prods[stays]
        out.append(RigidComponent(tuple(g.rules[int(r)] for r in piece.rules), float(math.fsum(log_P[prods])), nodes))
    return tuple(out)


def order_one_gap(base: Any, start: str | None = None) -> OrderOneGap:
    """V.24(k)'s criterion at a base: is the order-one gap positive (so V.24(e)'s logarithmic cost
    holds)? See the module docstring for what is read and what is certified."""
    base = read_pricing(base)
    g = base.grammar
    s = common.start_index(g, start)
    reachable = common.reach(g, s)
    cyclic = bool(common.cyclic_pieces(g, reachable))
    if not cyclic:
        return OrderOneGap(False, (), None, (), None)
    rigid = rigid_components(base, start)
    if not rigid:
        return OrderOneGap(True, (), None, (), True)
    bracket = abscissa_bracket(g, common.log_output(base), np.ones(len(g.productions)), s)
    lo = bracket.lo if bracket.lo_certified else -math.inf
    top = tuple(comp for comp in rigid if comp.rate_upper >= lo)
    return OrderOneGap(True, rigid, (bracket.lo, bracket.hi), top, True if not top else None)
