"""SAMPLE: drawing derivations from a priced grammar.

The law of a priced grammar expands each `R`-node by production `p` with probability `P(p|R)`, the
pricing output, independently at every node. It is subcritical (G2, G7), so every draw
finishes with probability one and its expected charge is the solved charge `Γ̄` (I.13(e)). At a cut pricing
(II.D13; `PricedGrammar.cut`) the law is the cut law on the full grammar and the solved charge `Γ̄` is the expected
charge of the PIECE of a draw, the nodes reached without crossing a component boundary (G3's cut
clause, II.27(a); `cut.piece_charge`); the full expected charge is read through the
re-chart (II.27(b); `cut.rechart`).

A draw is built in two passes, both iterative: the production choices in preorder, then the tree
from that sequence. This is the plain drawer of the drawing layer (`draw.Drawer` with no conditioning);
the rows are read through the layer's one read of a pricing output (`draw.pricing_rows`).

## Implements
The derivation law of a priced grammar; I.13(e) through the Monte Carlo tests; at a cut
pricing, II.27(a) (tested in `tests/guarantees/test_g03_expected_charge.py`).

## Scope
Randomness only through `seed`: a non-negative int (reproducible), a `numpy.random.Generator`
(used as is), or None, which draws fresh entropy from the operating system, so two calls differ. No
global state is touched. Each node draws against its rule's row of the pricing output exactly as
given; the rows are checked to sum to one within `ROW_TOLERANCE` first. No size cap: a subcritical
law finishes almost surely, but a law close to critical can draw very large derivations.
"""

from __future__ import annotations

import weakref
from typing import Any

import numpy as np

from .derivation import Derivation, assemble
from .draw import pricing_rows
from .errors import InvalidArgument, WrongType
from .priced import pricing_of


def generator(seed: Any) -> np.random.Generator:
    """A `numpy.random.Generator` from a non-negative int, None (fresh entropy) or a Generator."""
    if isinstance(seed, np.random.Generator):
        return seed
    if seed is None:
        return np.random.default_rng()
    if isinstance(seed, (bool, np.bool_)) or not isinstance(seed, (int, np.integer)):
        raise WrongType(f"seed must be a non-negative int or a numpy Generator, got {seed!r}")
    if seed < 0:
        raise InvalidArgument(f"seed must be a non-negative int or a numpy Generator, got {seed!r}")
    return np.random.default_rng(int(seed))


def sample(priced: Any, n: int | None = None, seed: Any = None, rule: str | None = None):
    """One derivation (`n=None`) or a tuple of `n`, from the start or from `rule`."""
    count = None if n is None else whole_number(n, "n")
    priced = pricing_of(priced, "sample")
    g = priced.grammar
    rng = generator(seed)
    root = g.rule_index(g.start if rule is None else rule)
    choices, children, ref_count = _tables(priced)

    def draw() -> Derivation:
        return _draw(g.productions, choices, children, ref_count, root, rng)

    return draw() if count is None else tuple(draw() for _ in range(count))


_TABLES: "weakref.WeakKeyDictionary[Any, tuple]" = weakref.WeakKeyDictionary()


def _tables(priced: Any) -> tuple[list, list[list[int]], list[int]]:
    """Per priced grammar, once: each rule's cumulative row, each production's child rules and number of references.

    Kept while the priced grammar lives (a sweep stage draws from one pricing many times; on a large
    counter skeleton building these is most of a draw's cost)."""
    try:
        return _TABLES[priced]
    except (KeyError, TypeError):
        pass
    g = priced.grammar
    choices = pricing_rows(priced).cumulative()
    children = [[g.rule_positions[name] for name in p.refs] for p in g.productions]
    tables = (choices, children, [len(kids) for kids in children])
    try:
        _TABLES[priced] = tables
    except TypeError:  # not weak-referenceable: no cache
        pass
    return tables


def whole_number(value: Any, what: str, least: int = 0) -> int:
    """`value` as an int, refused unless it is an integer (not a bool) of at least `least`.

    The one reader of a count argument (a number of draws, a draw count of the sweep)."""
    if isinstance(value, (bool, np.bool_)) or not isinstance(value, (int, np.integer)):
        raise WrongType(f"{what} must be an int (at least {least}), got {value!r}")
    if value < least:
        raise InvalidArgument(f"{what} must be an int of at least {least}, got {value}")
    return int(value)


def _draw(productions, choices, children, ref_count, root: int, rng: np.random.Generator) -> Derivation:
    """Choose productions in preorder, then assemble the tree from the end of the sequence (`assemble`)."""
    sequence: list[int] = []
    stack = [root]
    while stack:
        prods, cumulative = choices[stack.pop()]
        k = int(np.searchsorted(cumulative, rng.random(), side="right"))
        p = int(prods[min(k, len(prods) - 1)])
        sequence.append(p)
        stack.extend(reversed(children[p]))
    return assemble(productions, sequence, ref_count)
