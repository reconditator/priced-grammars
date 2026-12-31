"""The readers of single arguments that the moves, the estimators and the sweeps share: a number, a flag, an array of
numbers, one number per rule; and the check that an object lives on the grammar at hand (`require_skeleton`).

A value of the wrong kind is refused with `WrongType`, NaN and (where it has no meaning) an infinity with
`InvalidArgument`; each message names the argument.

## Implements
Internal helpers of `moves`, `estimation` and `sweep`; no public names.

## Scope
Kinds and finiteness only: ranges are checked by the function that knows them.
"""

from __future__ import annotations

import math
from collections.abc import Mapping
from typing import Any

import numpy as np

from ..errors import InvalidArgument, WrongType
from ..grammar import Grammar


def read_grammar(value: Any) -> Grammar:
    """`value` as a `Grammar`; a pricing is refused with the two arguments that carry its skeleton and its shares."""
    if isinstance(value, Grammar):
        return value
    hint = (" (pass its skeleton, p.grammar, and p itself where shares are asked for)"
            if isinstance(getattr(value, "grammar", None), Grammar) else "")
    raise WrongType(f"expected a Grammar, got {kind_of(value)}{hint}")


def real_number(value: Any, what: str, finite: bool = True) -> float:
    """`value` as a float: `WrongType` unless it is a real number, `InvalidArgument` for NaN and (with `finite`)
    an infinity. `what` names the argument."""
    if not isinstance(value, (str, bytes, bool, np.bool_)):
        try:
            x = float(value)
        except (TypeError, ValueError):
            pass
        except OverflowError:
            raise InvalidArgument(f"{what} is past the largest double") from None
        else:
            if math.isnan(x) or (finite and math.isinf(x)):
                raise InvalidArgument(f"{what} must be a {'finite ' if finite else ''}number, got {x}")
            return x
    raise WrongType(f"{what} must be a number, got {kind_of(value)}")


def true_or_false(value: Any, what: str) -> bool:
    """`value` as a bool, `WrongType` for anything else (the text `'no'` would read as True). `what` names it."""
    if isinstance(value, (bool, np.bool_)):
        return bool(value)
    raise WrongType(f"{what} is True or False, got {value!r}")


def kind_of(value: Any) -> str:
    """What `value` is, for a message, with the step that turns a `Grammar` into a pricing."""
    if isinstance(value, type):
        return f"the class {value.__name__}"
    hint = " (price it first: g.price())" if isinstance(value, Grammar) else ""
    return f"a value of type {type(value).__name__}{hint}"


def number_array(values: Any, what: str) -> np.ndarray:
    """`values` as a new float array, `WrongType` unless it holds numbers. Shapes and entries are the caller's to check."""
    try:
        return np.array(values, dtype=float)
    except (TypeError, ValueError, OverflowError):
        raise WrongType(f"{what} must be an array of numbers, got {kind_of(values)}") from None


def rule_vector(grammar: Grammar, values: Any, what: str) -> np.ndarray:
    """One finite number per rule as a new array: `{rule: value}` naming every rule, or an array over rules."""
    if isinstance(values, Mapping):
        missing = [rule for rule in grammar.rules if rule not in values]
        if missing:
            raise InvalidArgument(f"{what}: give a value for every rule; missing {missing}")
        out = np.array([real_number(values[rule], f"{what}: the value of rule {rule!r}") for rule in grammar.rules])
        for rule in values:
            grammar.rule_index(rule)  # an unknown name raises
    else:
        out = number_array(values, what)
        if out.shape != (len(grammar.rules),):
            raise InvalidArgument(f"{what}: expected {len(grammar.rules)} values, one per rule")
    require_finite(grammar, out, what)
    return out


def require_finite(grammar: Grammar, values: np.ndarray, what: str) -> None:
    """Refuse an array over rules with an entry that is not finite, naming the rule."""
    bad = np.flatnonzero(~np.isfinite(values))
    if bad.size:
        raise InvalidArgument(f"{what}: the value of rule {grammar.rules[int(bad[0])]!r} must be a finite number, got "
                              f"{values[bad[0]]}")


def require_skeleton(grammar: Grammar, other: Grammar, what: str) -> None:
    """Raise unless `other` has the skeleton of `grammar` (rules, start and references, in order). `what` names the
    object that lives on `other`: the numbers of two grammars with the same rule names and as many productions fit
    each other's arrays, and mean nothing there."""
    from ..measure.common import skeleton  # a module above this one

    if other is not grammar and skeleton(other) != skeleton(grammar):
        raise InvalidArgument(f"{what} is on another grammar: its rules, its start or the rules its productions "
                              "reference are not this grammar's")
