"""THE EMPHASIS of a structure change (VII.D16): `h = ln(γ′(p′)/γ(p))` along the production correspondence.

`Emphasis` (the values, the per-member readings of a merge image whose members' charges differ, the charges of
the new productions), `emphasis_along` (read off a correspondence and two charges; `Change.emphasis`) and
`recharge_emphasis` (the re-charge instance on one skeleton, VII.28(c)). A measurement: nothing is installed.
`structure/change.py` re-exports every name here; its module docstring ("What a change presents") holds the
mathematics.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import numpy as np

from ..errors import InvalidArgument, Refused
from ..grammar import ProductionKey

__all__ = ["EMPHASIS_ATOL", "Emphasis", "emphasis_along", "recharge_emphasis"]


EMPHASIS_ATOL = 1e-12  # implementation choice: "the members' readings agree" to floating point


@dataclass(frozen=True)
class Emphasis:
    """The emphasis of a change (VII.D16), a measurement in pricing coordinates.

    - `values`: `h(p′) = ln(γ′(p′)/γ(p))` at every production of `G′` that corresponds to old
      productions whose readings agree (one origin, or a merge image whose members share a charge);
    - `readings`: at a production whose origins' readings differ (a merge fusing members of different
      charge), the per-member readings, in the order of its origins;
    - `new`: at a new production (no origin), the charge `γ′(p′)` reported in place of `h`.
    """

    values: Mapping[ProductionKey, float]
    readings: Mapping[ProductionKey, tuple[float, ...]]
    new: Mapping[ProductionKey, float]

    def __getitem__(self, key: ProductionKey) -> float:
        """`h` at a production with one reading; refused at a new production or one with several."""
        if key in self.values:
            return self.values[key]
        if key in self.readings:
            raise Refused(f"emphasis at {key}: its origins read differently {self.readings[key]}")
        if key in self.new:
            raise Refused(f"emphasis at {key}: a new production has no emphasis; its charge is "
                          f"{self.new[key]}")
        raise InvalidArgument(f"emphasis: no production {key!r}")

    def vanishes(self, atol: float = 1e-12) -> bool:
        """Whether `h = 0` at every corresponding pair (VII.28(a): every pair, under a data charge)."""
        return not self.readings and all(abs(h) <= atol for h in self.values.values())


def emphasis_along(correspondence: Mapping[ProductionKey, tuple[ProductionKey, ...]], gamma: Any,
                   gamma_new: Any) -> Emphasis:
    """The emphasis read off a production correspondence and two positive charges (VII.D16): `gamma` on
    the old productions, `gamma_new` on the new ones (each indexed by `(rule, i)`)."""
    values: dict[ProductionKey, float] = {}
    readings: dict[ProductionKey, tuple[float, ...]] = {}
    new: dict[ProductionKey, float] = {}
    for key, origins in correspondence.items():
        g_new = float(gamma_new[key])
        if not origins:
            new[key] = g_new
            continue
        hs = tuple(float(np.log(g_new / float(gamma[o]))) for o in origins)
        if all(abs(h - hs[0]) <= EMPHASIS_ATOL * max(1.0, abs(hs[0])) for h in hs):
            values[key] = hs[0]
        else:
            readings[key] = hs
    return Emphasis(values, readings, new)


def recharge_emphasis(priced: Any, recharged: Any) -> Emphasis:
    """The re-charge instance of the emphasis (VII.D16, VII.28(c)): the identity correspondence on one
    skeleton, `h = ln(γ′/γ)` at every production, the unique `h` with `γ′ = γ·e^h`.
    `priced` and `recharged` are two pricings of one skeleton (or records carrying them)."""
    from .policy import pricing  # read here: `policy` stands on this module's level

    p, q = pricing(priced, "recharge_emphasis"), pricing(recharged, "recharge_emphasis")
    if p.grammar != q.grammar:
        raise InvalidArgument("recharge_emphasis: the two pricings are not on one skeleton")
    return emphasis_along({k.key: (k.key,) for k in p.grammar.productions}, p.charge, q.charge)
