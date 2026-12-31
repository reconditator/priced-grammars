"""ENUMERATE: the derivations of a grammar in order, by position.

`scfg.enumerate(source, first=0, count=10, order="canonical", max_size=None)` lists the derivations at positions
`first, …, first + count − 1`:

- `order="canonical"` (II.D24): by size, then canonically within a size; it reads the skeleton
  alone (a `Grammar`, or a priced grammar's). `Canonical(grammar)` gives the order itself: the counting sequence
  `count(n)`, `rank`/`unrank`, the global `index`/`at`, and the uniform law of one size.
- `order="probability"` (II.49): most probable first, ties by the canonical index; it reads a law (a
  `PricedGrammar`, or a `Grammar` at its unit base, the package's default), and every answer passes II.49(b)'s
  stopping test, the tail checked against the floats' tail with a `1e-13` margin (`kbest`).
  `ProbabilityOrder(priced)` holds the search, with its memory and time limits.

| module | contents |
|---|---|
| `canonical` | `Canonical`: rank, unrank, the global index, the uniform of one size (II.D24, II.48) |
| `kbest` | `ProbabilityOrder`: the `k` most probable derivations, by II.49(b)'s stopping test |
| `lazy` | the lazy sorted lists the probability order is built from (`Lazy`, its cursors and entries) |

## Implements
II.D24, II.48, II.49 (G69).

## Scope
See the two modules.
"""

from __future__ import annotations

from typing import Any

from ..derivation import Derivation
from ..errors import InvalidArgument, OutOfRange
from ..priced import PricedGrammar, priced_of
from ..sample import whole_number
from .canonical import Canonical
from .kbest import ProbabilityOrder

__all__ = ["Canonical", "ProbabilityOrder", "enumerate"]


def enumerate(source: Any, first: int = 0, count: int = 10, order: str = "canonical",
              max_size: int | None = None) -> tuple[Derivation, ...]:
    """ENUMERATE: the derivations at positions `first, …, first + count − 1`, fewer (perhaps none) where the grammar
    has no more: a slice of the order, in both orders. (`Canonical.at` asks for one position, and refuses one past
    the end.)

    `order="canonical"` reads the skeleton alone (a `Grammar`, or a priced grammar's);
    `order="probability"` reads the law (a `PricedGrammar`, or a `Grammar` at its unit base) with the
    terminating stopping test of II.49(b), read in floats (`kbest`). `source` may also be a record carrying a pricing (`.priced`).

    `max_size` is the most nodes a derivation may have: a position past it is `Refused` in place of counting on, which
    the canonical order does without it (the probability order stops at 2^14 nodes by default).
    """
    first, count = whole_number(first, "enumerate: first"), whole_number(count, "enumerate: count")
    source = priced_of(source)
    if order == "canonical":
        g = source.grammar if isinstance(source, PricedGrammar) else source
        canonical = Canonical(g)
        out = []
        for i in range(first, first + count):
            try:
                out.append(canonical.at(i, max_size))
            except OutOfRange:  # past the last derivation of a finite grammar
                break
        return tuple(out)
    if order == "probability":
        search = ProbabilityOrder(source) if max_size is None else ProbabilityOrder(source, max_size)
        return search.positions(first, count)
    raise InvalidArgument(f"enumerate: order is 'canonical' or 'probability', got {order!r}")
