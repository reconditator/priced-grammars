"""Share mixing, per-rule assembly and share shrink (G44, G45, G53).

Every move here is an operation on share vectors at one charge, followed by a re-solve:

    mix:       m = Σ_i a_i m_i                       (a convex combination)
    assemble:  m|_R = m_{source(R)}|_R               (one source per rule)
    shrink:    m' = (1 − λ) m + λ m⁰                 (m⁰ = 𝟙 by default)

Each is a share vector (positive, summing to `n_R` per rule), so it prices to a proper, strictly
positive, subcritical law along the whole segment (G44); the same moves on probability rows can go
supercritical (witness in `tests/test_moves.py`, VI.15(c)). `m_p/n_R = P(p|R) Γ̄(p)/Γ̄(R)` is the share
of the rule's solved charge carried by `p`, so mixing shares mixes these apportionments.

The a-priori margin of a shrink (VI.17(b), VI.26(b)) is `ρ ≤ 1 − δ_ret(t)` with
`δ_ret(t) = 1 − (1 − t^{|V|})^{1/|V|}`, where `t = λ/n_max` for the shrink toward equal shares and
`t = λ m^wit_{m⁰}` toward a base `m⁰`; `m^wit_{m⁰}` is the witness share of III.D11, the best over
depth-lowering choices (a witness production at every rule, I.D1) of the smallest `m⁰_{p^wit_R}/n_R`
(`PricedGrammars.Pricing.ChargeCeiling` `Skeleton.witnessShare`, read by `Skeleton.adaptMargin`).
`shrink_margin` reports it before any data is seen.
The charge-aware margin (VI.17(c), VI.26(c)) reads the charge too: `Γ̄_{γ,m^sh} ≤ bnd_{γ,λm⁰}` (the
structural bound I.D9 at the shares `λm⁰`), so `ρ ≤ 1 − γ_min/max_R bnd_{γ,λm⁰}(R)`; `shrink_bound` reports
it, with its charge-spread form and, toward equal shares, the explicit geometric bound of VI.17(c).
`mix(..., charges=...)` mixes the charges with the shares (joint mixing in charge cone × simplex, VI.15(a)).

The selection bound `ρ_sel(G, m)` (I.D15) by policy iteration (`selection_bound`) and the explicit ceiling
`(1 − (m^wit_m)^{|V|})^{1/|V|}` of III.15 (`ceiling_bound`, with the witness share of III.D11 read on witness
productions, I.D1) are the margins those moves are measured against (G6).
The ceiling constant `κ(G, m)`, the supremum of `ρ(M_{γ,m})` over every positive charge (I.D15), is bracketed
between a certified radius at the best charge a search finds and the selection bound (`charge_ceiling`).

The selection bound, the explicit ceiling, the ceiling constant and the witness share live in
`moves.ceiling`; this module holds the moves and their margins and re-exports them.

## Implements
G44 (VI.15(a),(b), joint mixing included),
G45 (VI.17(a)–(c)), G53 (VI.26(a)–(c)); I.D15, I.19, III.D11, III.15 (`selection_bound`, `ceiling_bound`); I.19(b), (d)'s `κ(G, m)` (`charge_ceiling`).

## Scope
Mixing needs one skeleton, and one charge unless `charges=` mixes the charges as well (then one arm:
all cut pricings or none, a cut pricing's frozen charge mixed as a fixed positive charge). The
charge-aware margin reads a charge positive in double precision; its structural bound is taken on the
gate's witness productions (any finishing selection gives a valid bound, I.D9) and can overflow to
`inf` on deep skeletons with small `λ`, where the margin is then `0`. The per-instance certificate of
the result is `result.certificate()`.

**Closed share vectors.** Every move also takes an `Estimate` (a closed share vector on the original
skeleton, zeros being masks; `estimate.install(base, vector)` makes one from a base pricing and a
closed vector) wherever it takes a pricing, and then returns an `Estimate`: the result is priced
directly when strictly positive (shrink always is), and through the mask of its support otherwise
(`front.install`). This is what VI.9(e)(ii) (damped, averaged, smoothed EM rounds), VI.15(a) and
VI.17 (shrink of "every closed share vector, from any source") ask for.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from dataclasses import dataclass
from numbers import Real
from typing import Any

import numpy as np

from .. import graph
from ..charge import resolve
from ..errors import InvalidArgument, Refused, WrongType
from ..grammar import Grammar
from ..measure.common import same_skeleton
from ..operator import _bound as structural_bound_on
from ..priced import PricedGrammar, price
from ..systems import blocks
from .ceiling import CeilingBound, ChargeCeiling, SelectionBound, ceiling_bound, charge_ceiling, selection_bound, witness_share
from .frame import _closed_vector, _target_shares, deliver, require_one_charge, share_source
from .inputs import kind_of, number_array, read_grammar, real_number

__all__ = ["CeilingBound", "ChargeCeiling", "ComponentBound", "SelectionBound", "ShrinkBound", "ShrinkMargin",
           "assemble", "ceiling_bound", "charge_ceiling", "mix", "selection_bound", "shrink", "shrink_bound",
           "shrink_margin", "witness_share"]

SUM_TOLERANCE = 1e-9


def mix(*args: Any, coefficients: Any = None, charges: Any = None) -> Any:
    """The convex combination `Σ a_i m_i` of the share vectors of pricings at one charge, re-solved.

    `mix(p, q, coefficients=[0.3, 0.7])` or `mix(p, q, r)` (equal coefficients); the two-pricing shorthand
    `mix(p, q, t)` is `t p + (1 − t) q`, `t` in `[0, 1]` the weight of the first pricing (VI.15(a)), as `alpha` is in
    `geometric_mix(p, q, alpha)`: `t = 1` gives `p`, `t = 0` gives `q`. Coefficients are nonnegative and sum to one.

    `charges` mixes the charges too (joint mixing of `(γ, m)` in charge cone × simplex, VI.15(a); I.8(a)):
    None (the default) requires one charge; True takes the charge
    `Σ a_i γ_i` with the share coefficients; an array of nonnegative weights `b_i` (not all zero) takes
    `Σ b_i γ_i`, a positive charge as every `γ_i` is. The pricings must then share a skeleton and an arm
    (all cut or none; a cut pricing's frozen charge is mixed as a fixed positive charge on the cut
    skeleton). Every point of the segment is a share vector at a positive charge, so it prices safely
    (G7); the result carries a fixed charge (its `family` is None).

    The result is a pricing, or an `Estimate` (its `.priced` is the pricing) when an argument is an `Estimate`, whose
    shares may be zero; every function that takes a pricing takes both.
    """
    priced, t = _split(args)
    if t is not None:
        if coefficients is not None:
            raise InvalidArgument("give either the shorthand mix(p, q, t) or coefficients=, not both")
        if len(priced) != 2:
            raise InvalidArgument("mix(p, q, t) takes exactly two pricings and a weight")
        coefficients = (t, 1.0 - t)
    if not priced:
        raise InvalidArgument("mix needs at least one pricing")
    sources = [share_source(x) for x in priced]
    frames = [frame for frame, _, _ in sources]
    a = _coefficients(coefficients, len(priced))
    if charges is None or charges is False:
        require_one_charge(*frames)
        frame = frames[0]
    else:
        frame = _joint_frame(frames, a if charges is True else _charge_weights(charges, len(priced)))
    shares = sum(w * m for w, (_, m, _) in zip(a, sources))
    return deliver(frame, shares, any(c for _, _, c in sources))


def assemble(sources: Mapping[str, Any], base: Any = None) -> Any:
    """The pricing whose share row at each named rule is that rule's row in its source pricing.

    Rules not named take their row from `base`; without a `base` they keep equal shares, and the
    skeleton and charge are those of the first source. All pricings are on one skeleton at one charge. The result is a
    pricing, or an `Estimate` when a source is one (as `mix`).
    """
    if not isinstance(sources, Mapping):
        raise WrongType(f"assemble reads a mapping {{rule: pricing}}, got {kind_of(sources)}")
    if not sources and base is None:
        raise InvalidArgument("assemble needs at least one source pricing")
    read = {rule: share_source(source) for rule, source in sources.items()}
    based = None if base is None else share_source(base)
    frame = based[0] if based is not None else next(iter(read.values()))[0]
    require_one_charge(frame, *(f for f, _, _ in read.values()))
    g = frame.grammar
    shares = based[1].copy() if based is not None else np.ones(len(g.productions))
    for rule, (_, row, _) in read.items():
        rows = g.prod_rule == g.rule_index(rule)
        shares[rows] = row[rows]
    closed = any(c for _, _, c in read.values()) or (based is not None and based[2])
    return deliver(frame, shares, closed)


def shrink(priced: Any, lam: float, toward: Any = None) -> Any:
    """`m' = (1 − λ) m + λ m⁰`, `λ ∈ (0, 1]`: every share becomes at least `λ m⁰_p` (G45, G53).

    `priced` is a pricing or an `Estimate` (a closed share vector, which the shrink pulls into the
    open simplex: VI.17 holds "for every closed share vector"). `toward` is None (equal shares), a
    pricing or `Estimate` at the same charge (its shares) or a share vector. The result is an `Estimate` when `priced`
    or `toward` is one, else a pricing (as `mix`).
    `shrink_margin(frame.grammar, lam, toward)` is the a-priori margin of the result.
    """
    lam = _shrink_lambda(lam)
    frame, shares, closed = share_source(priced)
    target, target_closed = _target(frame, toward)
    return deliver(frame, (1.0 - lam) * shares + lam * target, closed or target_closed)


@dataclass(frozen=True)
class ShrinkMargin:
    """The a-priori margin of a shrink: `ρ ≤ spectral_radius_bound = 1 − margin` at every charge.

    `coefficient` is `t` in `δ_ret(t) = 1 − (1 − t^{|V|})^{1/|V|}`: `λ/n_max` toward equal shares
    (VI.17(b)), `λ m^wit_{m⁰}` toward a base (VI.26(b)). It is fixed before any data or score is seen.
    """

    coefficient: float
    margin: float
    spectral_radius_bound: float


def shrink_margin(grammar: Grammar, lam: float, toward: Any = None) -> ShrinkMargin:
    """The charge-free a-priori margin of `shrink(·, lam, toward)` on `grammar` (G45, G53).

    Toward equal shares `t = λ/n_max` (VI.17(b)); toward a base `m⁰`, `t = λ m^wit_{m⁰}` with the
    depth-lowering witness share of III.D11 (`witness_share`), the margin of VI.26(b)
    (`PricedGrammars.Book.ChapterVI.shrinkToward_base_margins`, `Skeleton.adaptMargin`). `ρ ≤ 1 − δ_ret(t)` at every charge.
    """
    grammar = read_grammar(grammar)
    lam = _shrink_lambda(lam)
    if toward is None:
        t = lam / float(grammar.n.max())
    else:
        t = lam * witness_share(grammar, _target_shares(grammar, toward))
    size = len(grammar.rules)
    x = t**size
    margin = float(-math.expm1(math.log1p(-x) / size)) if x < 1 else 1.0
    return ShrinkMargin(t, margin, 1.0 - margin)


@dataclass(frozen=True)
class ComponentBound:
    """The charge-aware margin on one component of the cut skeleton (VI.17(c), cut arm: per component)."""

    rules: tuple[str, ...]
    least_charge: float
    largest_charge: float
    largest_bound: float
    spectral_radius_bound: float
    spread_margin: float


@dataclass(frozen=True, eq=False)
class ShrinkBound:
    """The charge-aware margin of a shrink `m^sh = (1 − λ) m + λ m⁰` at one charge (VI.17(c), VI.26(c)).

    `bound` is `bnd_{γ, λ m⁰}` per rule (I.D9 at the shares `λ m⁰`; the cut skeleton at a cut charge): every
    shrunk pricing has `Γ̄_{γ,m^sh} ≤ bound`, whatever the input shares, and so
    `ρ(M_{γ,m^sh}) ≤ spectral_radius_bound = 1 − margin`, `margin = γ_min / max_R bound(R)`.
    `unit_bound` is `max_R bnd_{𝟙, λ m⁰}(R)` and `spread_margin = (γ_min/γ_max)/unit_bound ≤ margin`: a
    margin reading the skeleton, `λ`, the base and the charge's spread only. Toward equal shares (VI.17(c))
    `explicit_bound = (n_max/λ) Σ_{j<depth_max} (b_max n_max/λ)^j ≥ unit_bound`, with `depth_max` the largest
    productive depth and `b_max` the largest total reference count of a production, attained by a unit
    chain; on a grounded skeleton also `grounded_bound = n_max/λ ≥ unit_bound`; toward another base both
    are None. At a cut charge `components` holds the margin per component, each with its own least charge
    and spread (and the global fields read the cut skeleton); else it is None.
    """

    bound: Any
    least_charge: float
    largest_charge: float
    margin: float
    spectral_radius_bound: float
    unit_bound: float
    spread_margin: float
    explicit_bound: float | None
    grounded_bound: float | None
    components: tuple[ComponentBound, ...] | None


def shrink_bound(grammar: Any, lam: float, toward: Any = None, charge: Any = None) -> ShrinkBound:
    """The charge-aware a-priori margin of `shrink(·, lam, toward)` at `charge` (VI.17(c), VI.26(c)).

    `grammar` is a `Grammar` or a pricing (its skeleton, and its charge when `charge` is None); `charge` is
    anything `charge.resolve` reads (None: the step charge). `toward` is None (equal shares, VI.17(c)), a pricing or `Estimate` at that charge, or a share
    vector (a base `m⁰`, VI.26(c)). The bound holds for every input share vector, closed ones included: it is fixed before
    any data is seen. `shrink_margin` is the charge-free margin (VI.17(b), VI.26(b)).
    """
    lam = _shrink_lambda(lam)
    frame = None
    source = grammar
    if not isinstance(source, Grammar):
        frame = share_source(source)[0]
        source = frame.grammar
    g = source
    if charge is None and frame is not None:
        resolved = frame.resolved_charge
    else:
        resolved = resolve(charge, g)
    gamma = np.asarray(resolved.values, dtype=float)
    if not np.all(np.isfinite(gamma) & (gamma > 0)):
        k = int(np.argmin(np.isfinite(gamma) & (gamma > 0)))
        raise Refused(f"the charge of production {g.productions[k].key} lies below the smallest double, so no margin "
                              "is read at it; read the bound at another charge (charge=), or `shrink_margin`, which reads none")
    cut = bool(resolved.cut)
    base = np.ones(len(g.productions)) if toward is None else _target_shares(g, toward)
    C = g.references(cut)
    with np.errstate(over="ignore", invalid="ignore", divide="ignore"):
        B = _structural_bound(g, C, gamma, lam * base)
        B1 = _structural_bound(g, C, np.ones(len(g.productions)), lam * base)
    lo, hi = float(gamma.min()), float(gamma.max())
    top, top1 = float(B.max()), float(B1.max())
    margin = lo / top
    explicit = grounded = None
    if toward is None:
        depth, _ = graph.productivity(C, g.prod_rule, len(g.rules))
        n_max = float(g.n.max())
        b_max = float(np.asarray(C.sum(axis=1)).max())
        ratio = b_max * n_max / lam
        explicit = (n_max / lam) * float(sum(ratio**j for j in range(int(depth.max()))))
        refs = np.asarray(C.sum(axis=1)).ravel()
        if np.all(np.bincount(g.prod_rule, refs == 0, minlength=len(g.rules)) > 0):
            grounded = n_max / lam
    components = None
    if cut:
        parts = []
        for block in blocks(g):
            prods = np.flatnonzero(np.isin(g.prod_rule, block))
            c_lo, c_hi = float(gamma[prods].min()), float(gamma[prods].max())
            b, b1 = float(B[block].max()), float(B1[block].max())
            parts.append(ComponentBound(tuple(g.rules[i] for i in block), c_lo, c_hi, b, 1.0 - c_lo / b,
                                        (c_lo / c_hi) / b1))
        components = tuple(parts)
    return ShrinkBound(g.rule_map(B), lo, hi, margin, 1.0 - margin, top1, (lo / hi) / top1, explicit, grounded,
                       components)


def _structural_bound(g: Grammar, C: Any, gamma: np.ndarray, m: np.ndarray) -> np.ndarray:
    """`bnd_{γ,m}` (I.D9) on the skeleton with references `C` (the cut skeleton at a cut charge)."""
    return structural_bound_on(C, g.prod_rule, len(g.rules), gamma, m, g.n.astype(float))



def _charge_weights(weights: Any, count: int) -> np.ndarray:
    b = number_array(weights, "charges= (True, or one nonnegative weight per pricing)")
    if b.shape != (count,) or not np.all(np.isfinite(b)) or np.any(b < 0) or not np.any(b > 0):
        raise InvalidArgument(f"charges= takes True or {count} nonnegative charge weights, not all zero; got {weights!r}")
    return b


def _joint_frame(frames: list, b: np.ndarray) -> PricedGrammar:
    """A pricing at the mixed charge `Σ b_i γ_i` on the common skeleton (at the first frame's shares)."""
    first = frames[0]
    for other in frames[1:]:
        try:
            same_skeleton(first, other)
        except InvalidArgument as err:
            raise InvalidArgument(f"{err}; joint mixing needs one skeleton") from err
        if other.cut != first.cut:
            raise InvalidArgument("joint mixing needs one arm: all cut pricings or none")
    gamma = sum(w * f.charge.array for w, f in zip(b, frames))
    if not np.all(np.isfinite(gamma) & (gamma > 0)):
        raise InvalidArgument("the mixed charge must be positive and finite in double precision")
    return price(first.grammar, gamma, first.shares, warm_start=first.solved_charge.array, cut=first.cut)


def _split(args: tuple) -> tuple[tuple[Any, ...], float | None]:
    tail = None
    if args and isinstance(args[-1], Real) and not isinstance(args[-1], bool):
        tail, args = float(args[-1]), args[:-1]
        if not 0.0 <= tail <= 1.0:
            raise InvalidArgument(f"the coefficient t of mix(p, q, t) must be in [0, 1], got {tail}")
    for item in args:
        share_source(item)  # WrongType for anything that is neither a pricing nor an Estimate
    return tuple(args), tail


def _coefficients(coefficients: Any, count: int) -> np.ndarray:
    if coefficients is None:
        return np.full(count, 1.0 / count)
    a = number_array(coefficients, "coefficients")
    if a.shape != (count,) or not np.all(np.isfinite(a)) or np.any(a < 0):
        raise InvalidArgument(f"coefficients must be {count} nonnegative numbers, got {coefficients!r}")
    if abs(a.sum() - 1.0) > SUM_TOLERANCE:
        raise InvalidArgument(f"coefficients must sum to 1, got {a.sum()}")
    return a


def _shrink_lambda(lam: Any) -> float:
    lam = real_number(lam, "the shrink coefficient")
    if not 0.0 < lam <= 1.0:
        raise InvalidArgument(f"the shrink coefficient must be in (0, 1], got {lam}")
    return lam


def _target(frame: PricedGrammar, toward: Any) -> tuple[np.ndarray, bool]:
    """The shares shrunk toward, and whether they are a closed vector (an `Estimate`, or a given array with zeros)."""
    if toward is None:
        return np.ones(len(frame.grammar.productions)), False
    try:
        other, shares, closed = share_source(toward)
    except WrongType:
        shares = _closed_vector(frame.grammar, toward)
        return shares, bool(np.any(shares == 0))
    require_one_charge(frame, other)
    return shares, closed

