"""The common frame of two pricings: one skeleton, one charge.

Mixing, assembling and shrinking act on share vectors, which are meaningful only at one charge
(VI.15(a), G44). The moves that read a law's shares back off by the chart
(`escort`, `geometric_mix`) and the gradients read the charge as a fixed positive array, which is
right for a data charge or a fixed charge, not for a charge that reads the pricing below it.

## Implements
Internal helpers of the share moves (VI.15, VI.17, VI.26); no public names.

## Scope
A cut pricing (a component-supplied charge, frozen, II.D13) is a pricing at a fixed charge on the
cut skeleton: mixing, shrinking, tempering, the escort, geometric mixing and the gradients act on it
as on any pricing (IV.19(a)). A closed share vector there (an `Estimate` with zeros, or a mixture
delivered as one) is a closed face priced with the frozen charge kept on its support (IV.20(d),
`cut.price_face` through `estimation.front.install`).

`read_pricing` reads an argument that is ONE pricing: the pricing itself, or the one a record carries (a
masked `Estimate`'s is the pricing on its support). `inputs` holds the readers of a grammar, a number and an array;
the three say what to pass when the kind is wrong.

A *share source* is a `PricedGrammar` (strictly positive shares) or an `Estimate` (a closed share
vector on the ORIGINAL skeleton, zeros being masks): `share_source` reads either as (frame, shares),
and `deliver` returns a `PricedGrammar` for positive sources and an `Estimate` (through the mask
path of `estimation.front.install`) when any source was closed. This is how mixing, assembly and shrink
serve the closed share vectors of VI.9(e)(ii), VI.15(a), VI.17 and VI.26.
`_target_shares` reads the shares a move is taken toward: the shares of a source on the same skeleton, or a given
share vector checked by `_closed_vector` (nonnegative rows summing to `n_R`, zeros allowed).
"""

from __future__ import annotations

from typing import Any

import numpy as np

from .. import chart
from ..errors import InvalidArgument, WrongType
from ..grammar import Grammar
from ..measure.common import same_skeleton, skeleton
from ..priced import PricedGrammar, priced_of
from .inputs import kind_of

CHARGE_TOLERANCE = 1e-12


def read_pricing(source: Any, what: str = "a priced grammar") -> PricedGrammar:
    """The pricing `source` is, or carries as a record (`priced_of`); anything else is refused with what to pass."""
    pricing = priced_of(source)
    if isinstance(pricing, PricedGrammar):
        return pricing
    raise WrongType(f"expected {what} (or a record that carries one), got {kind_of(source)}")


def read_positive(source: Any, what: str) -> PricedGrammar:
    """`read_pricing` where the shares must be strictly positive on the whole skeleton (`what` says of what): an
    `Estimate` with masked productions is refused, with the shrink that pulls it inside the simplex."""
    pricing = read_pricing(source)
    masked = getattr(source, "masked", ())
    if masked:
        raise InvalidArgument(f"{what} is strictly positive, and this Estimate masks {len(masked)} production(s), "
                              f"{masked[0]} the first: shrink it first, scfg.shrink(estimate, lam)")
    return pricing


def require_one_charge(first: Any, *others: Any) -> None:
    """Raise unless every pricing is on the skeleton of `first` at the same charge."""
    for other in others:
        try:
            same_skeleton(first, other)
        except InvalidArgument as err:
            raise InvalidArgument(f"{err}; a masked pricing has its own skeleton: pass its Estimate instead") from err
        if not np.allclose(first.charge.array, other.charge.array, rtol=CHARGE_TOLERANCE, atol=0.0):
            raise InvalidArgument(
                "the pricings must be at one charge: share vectors are charge-specific "
                "(re-charge one of them, or read the law through the chart at the other charge)"
            )


def share_source(source: Any) -> tuple[PricedGrammar, np.ndarray, bool]:
    """`(frame, shares, closed)`: the pricing on the full skeleton, its share vector, and whether it is closed.

    A `PricedGrammar` is its own frame; an `Estimate` is read on the skeleton its base had, with its
    closed share vector (zeros at masked productions).
    """
    from ..estimation.front import Estimate  # lazy: estimation imports moves

    if isinstance(source, Estimate):
        return source.base, source.shares.array, True
    source = priced_of(source)
    if isinstance(source, PricedGrammar):
        return source, source.shares.array, False
    raise WrongType(f"expected a priced grammar or an Estimate, got {kind_of(source)}")


def deliver(frame: PricedGrammar, shares: np.ndarray, closed: bool) -> Any:
    """The pricing at `shares` on `frame`; as an `Estimate` (masks priced on their support) when `closed`."""
    if not closed:
        return frame.with_shares(shares)
    from ..estimation.front import install  # lazy: estimation imports moves

    return install(frame, shares)


def _target_shares(grammar: Grammar, toward: Any) -> np.ndarray:
    try:
        frame, shares, _ = share_source(toward)
    except WrongType:
        return _closed_vector(grammar, toward)
    if frame.grammar is not grammar and skeleton(frame.grammar) != skeleton(grammar):
        raise InvalidArgument("the shares of a pricing are read on its own skeleton: the pricing given is on another "
                              "grammar (a masked pricing has its own skeleton: pass its Estimate instead)")
    return shares


def _closed_vector(grammar: Grammar, shares: Any) -> np.ndarray:
    """A share vector, possibly closed (nonnegative rows summing to `n_R`, zeros allowed)."""
    m = chart.per_production(grammar, shares, "shares")
    if np.any(np.isnan(m)) or np.any(m < 0):
        raise InvalidArgument("a share vector is given for every production and is nonnegative")
    if not np.allclose(np.bincount(grammar.prod_rule, m), grammar.n, rtol=1e-9):
        raise InvalidArgument("the rows of a share vector sum to n_R")
    return m
