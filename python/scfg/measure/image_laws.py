"""Image laws under an automaton, and the closest law with a given image law (VII.D34, VII.60; G95).

A constraint automaton `𝒜` (VII.D10) evaluates every derivation to one of its states. The *image law* of a law
`μ` on the derivations from the start is the law of that state, `μ_𝒜(s, k) = μ{τ : τ evaluates to k}` (VII.D34);
at the caller's pricing `P` it is the state masses `P_𝒜(s, ·)`, the least solution of the tree system read at the
start (VII.25(d)). `image_law(pricing, automaton)` returns it over the automaton's declared states (zero where no
derivation lands), for ANY constraint automaton, read on CONSTRAIN's product with every state offered.

**The closest law with a given image law** (VII.60). For a law `q` on the states, positive only where
`P_𝒜(s, ·)` is, the law closest to `P` in relative entropy among all laws with image law `q` is the regular
mixture of `P` by `𝒜` (read with the states of positive `q` accepting) at the factor `w(k) = q(k)/P_𝒜(s, k)`:
it puts `q(k) P(τ)/P_𝒜(s, k)` on a derivation evaluating to `k`, so within each state it keeps `P`'s odds; its
divergence from `P` is `Σ_k q(k) ln(q(k)/P_𝒜(s, k))`, and every other law with image law `q` exceeds it by
`Σ_k q(k)·KL(μ(·|k) ‖ P(·|k))` (VII.60(a)). `closest_image_law(pricing, automaton, q)` returns that reading
(`ClosestImageLaw`: the state masses, the factor, the divergence, the density `M(τ)/P(τ)` of a derivation, and
the drawer of the law: top-down for a fold automaton, by rejection for any automaton). Two or more automata act through their product
(`structure.ProductAutomaton`, VII.60(c)); the quota law is the case of the node counter and the conditional law
given acceptance the case `q ∝ P_𝒜(s, ·)` on the accepting states (VII.60(d)).

**An interval on one event** (VII.60(b)). For the event `A` the automaton accepts, `0 < P(A) < 1`, and a closed
interval `[lo, hi] ⊆ [0, 1]`, the closest law with `μ(A) ∈ [lo, hi]` is the closest law at the image law putting
`x` — the point of the interval nearest `P(A)` — on the accepting states and `1 − x` on the others, each side in
`P`'s proportions; it is `P` itself when `P(A)` lies in the interval. `closest_in_interval(pricing, automaton,
lo, hi)` returns it as a `ClosestImageLaw`.

## Implements
VII.D34 (the image law, at `μ = P` the state masses `P_𝒜(s, ·)`), VII.60(a) (the closest law: factor, value,
density, the within-state odds; its drawer), VII.60(b) (the interval on one event), VII.60(c)
(several automata, through the product automaton: any automaton is read), VII.60(d) (the quota law and the
conditional law given acceptance as instances); G95. Lean: `PricedGrammars.Skeleton.TreeAutomaton.imageLaw`,
`PricedGrammars.Book.ChapterVII.imageLaw_closest_theory`, `PricedGrammars.Book.ChapterVII.imageLaw_closest_regularMixture`,
`PricedGrammars.Book.ChapterVII.imageLaw_interval_closest_theory`, `PricedGrammars.Book.ChapterVII.prod_imageLaw_closest`,
`PricedGrammars.Book.ChapterVII.quotaLaw_imageLaw_closest`, `PricedGrammars.Book.ChapterVII.cond_imageLaw_closest`.

## Scope
A reading of the caller's pricing: every function returns numbers, dictionaries or a `Drawer`, and nothing is
installed — the closest law is a draw law with its door share vector, installed nowhere (VII.60); no
probability row is edited, reweighted or renormalised (the drawer reads the pricing through the drawing layer's
regular mixture, `Drawer.mixture`). The state masses are floats, the least solution read on CONSTRAIN's product
(`structure.constrain`; its size limits apply). The drawer is the regular mixture drawer's (`draw.Mixture`):
top-down over the fold tables for a FOLD automaton, by rejection (`method="rejection"`) for any automaton,
products of two automata included (a base draw evaluating to `k` kept with probability `w(k)/max w`; the
expected number of base draws is `max_k w(k)`, large when the target puts mass where `P_𝒜(s, ·)` is small). VII.60(e), the classical form on a countable set with a
partition into cells (Jeffrey's rule), is general mathematics and has no
function here.
"""

from __future__ import annotations

import functools
import math
from collections.abc import Hashable, Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..errors import InvalidArgument, Refused, WrongType
from . import common

__all__ = ["ClosestImageLaw", "closest_image_law", "closest_in_interval", "image_law"]

LAW_TOLERANCE = 1e-9  # implementation choice: a target law's total may differ from one by this much
ROUNDING = 1e-12  # implementation choice: a caller's conditional divergence read as zero down to minus this


def _pricing(pricing: Any) -> Any:
    from ..priced import PricedGrammar, priced_of

    p = priced_of(pricing)
    if not isinstance(p, PricedGrammar):
        raise WrongType(f"an image law reads a priced grammar, got {type(pricing).__name__}")
    return p


@functools.cache
def _wrappers() -> tuple[type, type]:
    """The automaton read with another accepting set (a fold automaton stays a fold automaton)."""
    from ..structure.automaton import Automaton, FoldAutomaton

    class Reaccepted(Automaton):
        """`base` with the accepting set `accepting` (every state when None)."""

        def __init__(self, base: Any, accepting: frozenset | None) -> None:
            self.base, self.accepting = base, accepting

        @property
        def states(self) -> Any:
            return self.base.states

        def step(self, production: Any, child_states: Any) -> Hashable:
            return self.base.step(production, child_states)

        def accepts(self, state: Hashable) -> bool:
            return True if self.accepting is None else state in self.accepting

        def label(self, state: Hashable) -> str:
            return self.base.label(state)

        def __repr__(self) -> str:
            return f"Reaccepted({self.base!r})"

    class ReacceptedFold(Reaccepted, FoldAutomaton):
        """The same for a fold automaton: the fold read from `base`."""

        @property
        def folds(self) -> Any:
            return self.base.folds

        @property
        def unit(self) -> Hashable:
            return self.base.unit

        def combine(self, a: Hashable, b: Hashable) -> Hashable:
            return self.base.combine(a, b)

        def embed(self, state: Hashable) -> Hashable:
            return self.base.embed(state)

        def finish(self, production: Any, folded: Hashable) -> Hashable:
            return self.base.finish(production, folded)

        def step(self, production: Any, child_states: Any) -> Hashable:
            return self.base.step(production, child_states)

    return Reaccepted, ReacceptedFold


def _reaccepted(automaton: Any, accepting: frozenset | None) -> Any:
    from ..structure.automaton import FoldAutomaton

    plain, fold = _wrappers()
    return (fold if isinstance(automaton, FoldAutomaton) else plain)(automaton, accepting)


def _states(automaton: Any) -> tuple[Hashable, ...]:
    from ..structure.automaton import Automaton

    if not isinstance(automaton, Automaton):
        raise WrongType(f"an image law reads a structure.Automaton, got {type(automaton).__name__}")
    return tuple(automaton.states)


def image_law(pricing: Any, automaton: Any) -> dict:
    """`{k: P_𝒜(s, k)}` over the automaton's declared states: the image law of the pricing's law under
    `automaton` (VII.D34 at `μ = P`), the probability that a derivation from the start evaluates to `k`.

    Any constraint automaton (`structure.Automaton`); the masses are the least solution of the tree system on
    CONSTRAIN's product with every state offered (VII.25(d)); they sum to one on an admissible grammar."""
    from ..structure.constrain import Constrain, base_rows
    from ..structure.mask import kept_probabilities

    p = _pricing(pricing)
    states = _states(automaton)
    skeleton = Constrain(_reaccepted(automaton, None)).skeleton(p.grammar)
    beta = kept_probabilities(skeleton.grammar, base_rows(p, skeleton))
    product, g = skeleton.record.product, skeleton.grammar
    out = dict.fromkeys(states, 0.0)
    for name, (rule, k) in product.rule_state.items():
        if rule == p.grammar.start and name in g.rule_positions:
            out[k] = float(beta[g.rule_positions[name]])
    return out


@dataclass(frozen=True, eq=False)
class ClosestImageLaw:
    """The law closest to `pricing` with image law `target` under `automaton` (VII.60(a)): the regular mixture
    at the factor `q(k)/P_𝒜(s, k)`, read with the states of positive `target` accepting.

    `state_mass` is `P_𝒜(s, ·)`, `factor` the mixture's factor per state (zero where `target` is),
    `divergence` its relative entropy from the pricing's law, `Σ_k q(k) ln(q(k)/P_𝒜(s, k))`."""

    pricing: Any
    automaton: Any
    target: Mapping
    state_mass: Mapping
    factor: Mapping
    divergence: float

    def density(self, derivation: Any) -> float:
        """`M(τ)/P(τ)`: the factor at the state `τ` evaluates to (VII.D28's density reading)."""
        from ..structure.automaton import run

        return float(self.factor.get(run(self.automaton, derivation), 0.0))

    def excess(self, conditional_divergence: Mapping) -> float:
        """`Σ_k q(k)·KL(μ(·|k) ‖ P(·|k))`: how far a law `μ` with the same image law lies beyond the closest one,
        from the caller's conditional divergences per state (VII.60(a)); `KL(μ ‖ P)` is `divergence` plus it. One
        value for every state of positive `target`; `0` says that `μ` agrees with the pricing on that state."""
        if not isinstance(conditional_divergence, Mapping):
            raise WrongType(f"the conditional divergences are a mapping {{state: divergence}}, got "
                            f"{type(conditional_divergence).__name__}")
        unknown = [k for k in conditional_divergence if k not in self.target]
        if unknown:
            raise InvalidArgument(f"the conditional divergences name states the automaton does not declare: {unknown!r}")
        missing = [k for k, qk in self.target.items() if qk > 0 and k not in conditional_divergence]
        if missing:
            raise InvalidArgument(f"give a conditional divergence for every state of positive target; missing {missing!r}")
        total = 0.0
        for k, qk in self.target.items():
            if qk > 0:
                d = common.number(conditional_divergence[k], f"the conditional divergence at {k!r}")
                if not d >= -ROUNDING:
                    raise InvalidArgument(f"a conditional divergence is >= 0, got {d} at {k!r}")
                total += qk * max(d, 0.0)
        return total

    def drawer(self, method: str = "topdown") -> Any:
        """The `Drawer` of the closest law: the regular mixture (`Drawer.mixture`) of the pricing by the automaton
        read with the states of positive `target` accepting, at `factor`. Top-down for a fold automaton; by
        rejection (`method="rejection"`) for any automaton, a product of automata included (`method="topdown"`
        on a non-fold automaton is `WrongType`, the mixture drawer's contract); nothing is installed."""
        from ..draw import Drawer

        positive = frozenset(k for k, qk in self.target.items() if qk > 0)
        return Drawer(self.pricing).mixture(_reaccepted(self.automaton, positive), dict(self.factor), method)


def _target(states: tuple, target: Any) -> dict:
    if not isinstance(target, Mapping):
        raise WrongType(f"the image law is a mapping {{state: mass}}, got {type(target).__name__}")
    unknown = [k for k in target if k not in states]
    if unknown:
        raise InvalidArgument(f"the image law names states the automaton does not declare: {unknown!r}")
    q = {k: common.number(target.get(k, 0.0), f"the image law at {k!r}") for k in states}
    if not all(math.isfinite(v) and v >= 0 for v in q.values()):
        raise InvalidArgument("the image law is finite and nonnegative")
    if abs(sum(q.values()) - 1.0) > LAW_TOLERANCE:
        raise InvalidArgument(f"the image law sums to one, got {sum(q.values())!r}")
    return q


def _closest(p: Any, automaton: Any, q: dict, masses: dict) -> ClosestImageLaw:
    missing = [k for k, qk in q.items() if qk > 0 and not masses[k] > 0]
    if missing:
        raise Refused(f"no derivation evaluates to {missing!r} under the pricing: no law has this image law "
                      "at finite divergence (VII.60 reads q positive only where P_𝒜(s, ·) is)")
    factor = {k: (q[k] / masses[k] if q[k] > 0 else 0.0) for k in q}
    to, of = np.array([q[k] for k in q]), np.array([masses[k] for k in q])
    with np.errstate(divide="ignore", invalid="ignore"):  # a state of no mass on either side adds nothing
        value = float(np.sum(common.divergence_terms(to, np.log(to) - np.log(of), of)))
    return ClosestImageLaw(p, automaton, q, masses, factor, value)


def closest_image_law(pricing: Any, automaton: Any, target: Mapping) -> ClosestImageLaw:
    """The law closest to `pricing`'s in relative entropy among the laws with image law `target` under
    `automaton` (VII.60(a)): `{state: mass}`, a law on the automaton's states, positive only where the
    pricing's state masses are (else `Refused`). Any constraint automaton; several automata through their
    `ProductAutomaton` (VII.60(c))."""
    p = _pricing(pricing)
    states = _states(automaton)
    q = _target(states, target)
    return _closest(p, automaton, q, image_law(p, automaton))


def closest_in_interval(pricing: Any, automaton: Any, lo: float, hi: float) -> ClosestImageLaw:
    """The law closest to `pricing`'s with the probability of the event `A` (the automaton accepts) in
    `[lo, hi]` (VII.60(b)): the closest law at the image law putting `x = min(max(P(A), lo), hi)` on the
    accepting states and `1 − x` on the others, each side in the pricing's proportions; the pricing's own law
    (factor one everywhere it has mass) when `P(A) ∈ [lo, hi]`. `0 ≤ lo ≤ hi ≤ 1`; `0 < P(A) < 1` (else
    `Refused`)."""
    p = _pricing(pricing)
    lo, hi = common.real(lo, "lo"), common.real(hi, "hi")
    if not 0.0 <= lo <= hi <= 1.0:
        raise InvalidArgument(f"the interval is 0 <= lo <= hi <= 1, got [{lo}, {hi}]")
    states = _states(automaton)
    masses = image_law(p, automaton)
    accept = {k: bool(automaton.accepts(k)) for k in states}
    pa = math.fsum(masses[k] for k in states if accept[k])
    rest = math.fsum(masses[k] for k in states if not accept[k])  # 1 − P(A), which a difference would lose near one
    if not (pa > 0.0 and rest > 0.0):
        raise Refused(f"the event has probability {pa} under the pricing; VII.60(b) reads 0 < P(A) < 1")
    if lo <= pa <= hi:
        return _closest(p, automaton, dict(masses), masses)
    x = lo if pa < lo else hi
    q = {k: (x * masses[k] / pa if accept[k] else (1.0 - x) * masses[k] / rest) for k in states}
    return _closest(p, automaton, q, masses)
