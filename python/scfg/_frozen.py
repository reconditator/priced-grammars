"""Immutable values: writing their fields while they are built, the arrays they own, and pickling them.

The package's values are immutable (ARCHITECTURE §2): a frozen dataclass refuses `setattr`, and `Grammar`
refuses it by hand. Two moments still write to such a value, and both go through `set_frozen`:
1. construction — a `__post_init__` (or the function that has just built the value) normalises a field
   given by the caller (a tuple for a list, a `(rule, i)` pair for a production) or sets a field derived
   from the others;
2. a cache — a value computed on first read and kept with the object (`SolveResult`'s bracket ends,
   `Grammar`'s dense views and its component pieces, `RecastReport`'s radius); it holds what a read would
   compute, so no reader can tell it was not there from the start.

`set_frozen` writes each field through `object.__setattr__`, the one way past a frozen `__setattr__`.
Nothing else in the package calls `object.__setattr__`, and only the class itself, or the module that
builds the value, calls `set_frozen` on it; a caller never does.

`read_only` is how a value keeps an array a caller handed over: a copy nobody can write, so that a
later change of the caller's array cannot reach a value already built from it.

A read-only mapping (`types.MappingProxyType`: the name tables of a `Grammar`, the rows of a recursive
program) is not picklable by itself in Python; importing this module registers how to pickle one, as the
same read-only view of a copy, so that every value holding one can be pickled and deep-copied.

## Implements
No statement of the book: the immutability rule of ARCHITECTURE §2.

## Scope
No check and no validation of any value.
"""

from __future__ import annotations

import copyreg
from types import MappingProxyType
from typing import Any

import numpy as np


def set_frozen(obj: Any, **fields: Any) -> None:
    """Set each field of the immutable `obj`, in the order given (construction, or a first-read cache)."""
    for name, value in fields.items():
        object.__setattr__(obj, name, value)


def read_only(values: Any) -> np.ndarray:
    """`values` as an array nobody can write: itself when it already owns its memory read-only, else a copy."""
    if isinstance(values, np.ndarray) and values.base is None and not values.flags.writeable:
        return values
    values = np.array(values)
    values.flags.writeable = False
    return values


def read_only_view(items: dict) -> MappingProxyType:
    """A read-only view of `items`, by a name pickle can look up (the type has none)."""
    return MappingProxyType(items)


copyreg.pickle(MappingProxyType, lambda view: (read_only_view, (dict(view),)))
