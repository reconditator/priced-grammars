"""Name-keyed read-only maps over numpy arrays: per-rule values, per-production values, and
per-production positive values held in logarithms.

`NamedArray` maps rule names (or any keys) to floats; `ProductionMap` is keyed by `(rule, i)`;
`LogProductionMap` (and `LogNamedArray`, per rule) keeps the logarithms (`.log`) of positive values
that may lie below the smallest double, beside their float view. A `Grammar` builds them (`rule_map`,
`production_map`, `log_production_map`, `log_rule_map`); `grammar` re-exports the names.

`float_array` reads the numbers a caller hands over into a new array.

## Scope
Containers only: no grammar, no arithmetic beyond the exponential of the logarithms.
"""

from __future__ import annotations

from collections.abc import Hashable, Iterator, Mapping, Sequence
from typing import Any

import numpy as np

from .errors import InvalidArgument, UnknownName, WrongType


def float_array(values: Any, what: str) -> np.ndarray:
    """The numbers `values` as a new float array, never the caller's own memory; `WrongType` when an
    entry is not a number. `what` names the input in the message."""
    if values is None:
        raise WrongType(f"{what}: expected numbers, got None")
    try:
        return np.array(values, dtype=float)
    except (TypeError, ValueError, OverflowError) as err:
        shown = repr(values)
        raise WrongType(f"{what}: expected numbers, got {shown if len(shown) <= 80 else shown[:77] + '...'}") from err


def refuse_nan(values: Any, what: str, keys: Sequence[Hashable] = ()) -> None:
    """Refuse a NaN among the `values` a caller hands over (an array, or a mapping to numbers or rows),
    naming the first entry that has one: a NaN is never read as "not given". `keys` names an array's entries."""
    if isinstance(values, Mapping):
        bad = [key for key, entry in values.items() if np.isnan(float_array(entry, f"{what}: entry {key!r}")).any()]
    else:
        positions = np.flatnonzero(np.isnan(float_array(values, what)))
        bad = [keys[k] if k < len(keys) else k for k in positions[:1].tolist()]
    if bad:
        raise InvalidArgument(f"{what}: entry {bad[0]!r} is NaN; give a number, or leave the entry out of a mapping")


class NamedArray(Mapping):
    """A read-only map from names to floats, backed by a numpy array (`.array`).

    Keys are rule names for per-rule values and `(rule, i)` pairs for per-production values;
    `.array` holds the values in the order of iteration. An unknown key raises `UnknownName`.
    """

    def __init__(self, positions: Mapping[Hashable, int], array: np.ndarray):
        self._positions = positions
        self._array = np.array(array, dtype=float)
        self._array.flags.writeable = False

    def __setstate__(self, state: dict[str, Any]) -> None:
        self.__dict__.update(state)
        for value in state.values():  # a pickled or copied array comes back writable
            if isinstance(value, np.ndarray):
                value.flags.writeable = False

    @property
    def array(self) -> np.ndarray:
        """The values as a read-only numpy array, in the order of iteration."""
        return self._array

    def __getitem__(self, key: Hashable) -> float:
        if key not in self._positions:
            raise UnknownName(key, self._positions, "key")
        return float(self._array[self._positions[key]])

    def __iter__(self) -> Iterator[Hashable]:
        return iter(self._positions)

    def __len__(self) -> int:
        return len(self._positions)

    def shown(self, key: Hashable, spec: str = ".6g") -> str:
        """The value at `key` as text; a positive value held in logarithms that a double cannot show in
        full digits (`0`, a subnormal, `inf`) is written from its logarithm, `e^-67784.6`."""
        value = self[key]
        log = getattr(self, "_log", None)
        if log is not None and not np.finfo(float).tiny <= value < np.inf:
            return f"e^{log[self._positions[key]]:.6g}"
        return format(value, spec)

    def __repr__(self) -> str:
        return "{" + ", ".join(f"{k!r}: {self.shown(k)}" for k in self) + "}"


class ProductionMap(NamedArray):
    """Per-production values keyed by `(rule, i)`; `row(rule)` gives one rule's values in order."""

    def row(self, rule: str) -> np.ndarray:
        """The values of `rule`'s productions, in their order."""
        positions = []
        while (rule, len(positions)) in self._positions:
            positions.append(self._positions[rule, len(positions)])
        if not positions:
            raise UnknownName(rule, dict.fromkeys(r for r, _ in self._positions), "rule")
        return self._array[positions]


class LogProductionMap(ProductionMap):
    """Per-production positive values held in logarithms (`.log`), with the float view as `.array`.

    The values of a pricing (shares, the pricing output) are positive exactly, but on a deep grammar
    some lie below the smallest double (`1e-308`): `.log` keeps their digits, and the float view —
    `.array`, `map[key]`, iteration — shows such an entry as `0.0` (or as a subnormal with few
    digits). Everything that takes a logarithm reads `.log`; a sum weighted by the values may read the
    view, where an underflowed entry contributes less than the floats can show.
    """

    def __init__(self, positions: Mapping[Hashable, int], log_values: np.ndarray,
                 values: np.ndarray | None = None):
        log_values = np.array(log_values, dtype=float)
        if values is None:
            with np.errstate(over="ignore", under="ignore"):
                values = np.exp(log_values)
        super().__init__(positions, values)
        log_values.flags.writeable = False
        self._log = log_values

    @property
    def log(self) -> np.ndarray:
        """The natural logarithms of the values, in the order of `.array` (finite where the view is 0)."""
        return self._log


class LogNamedArray(NamedArray):
    """Per-rule positive values held in logarithms (`.log`), with the float view as `.array` (an entry
    below the smallest double shows as `0.0` there; read `.log`), or with the view the caller gives as `values`."""

    def __init__(self, positions: Mapping[Hashable, int], log_values: np.ndarray, values: np.ndarray | None = None):
        log_values = np.array(log_values, dtype=float)
        with np.errstate(over="ignore", under="ignore"):
            super().__init__(positions, np.exp(log_values) if values is None else values)
        log_values.flags.writeable = False
        self._log = log_values

    @property
    def log(self) -> np.ndarray:
        """The natural logarithms of the values, in the order of `.array`."""
        return self._log
