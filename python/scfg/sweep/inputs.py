"""The arguments the three sweeps share, read in one place: the base, the budget, a clock, a draw count, a seed.

A sweep is built from a grammar and a recipe for its base, or from a pricing (or a record that carries one), which
is itself the base. `base_pricing` reads that pair and `charge` with it; the other readers check one argument each.
A wrong kind is refused with what to pass.

## Implements
Internal helpers of `Sweep`, `Laps` and `EnumerationSweep` (V.D9, V.D11, V.D15); no public names.

## Scope
Kinds and ranges only: what a base, a budget or a clock means is in the sweeps' own docstrings.
"""

from __future__ import annotations

from typing import Any

import numpy as np

from ..bases import Base, as_priced
from ..errors import InvalidArgument, WrongType
from ..grammar import Grammar
from ..moves.inputs import kind_of, real_number
from ..priced import PricedGrammar, priced_of
from ..sample import whole_number
from .clock import Clock


def base_pricing(source: Any, base: Any = None, charge: Any = None, default: Base | None = None) -> PricedGrammar:
    """The base of a sweep: `source` when it is a pricing (or carries one; `base` and `charge` are then refused),
    else the grammar `source` priced at the recipe `base` (`default` when None; the unit base when that is None
    too), at `charge` when given."""
    source = priced_of(source)
    if isinstance(source, PricedGrammar) and charge is not None:
        raise InvalidArgument("a priced grammar carries its own charge; give a Grammar with charge=")
    if base is not None and not isinstance(base, Base):
        if isinstance(priced_of(base), PricedGrammar):
            hint = "a pricing is itself a base: pass it in place of the grammar"
        elif isinstance(base, type) and issubclass(base, Base):
            hint = f"an instance is wanted, {base.__name__}()"
        else:
            hint = "for example UnitBase(), FlatBase() or DiversityBase()"
        raise WrongType(f"base is a recipe from scfg.bases, got {kind_of(base)}; {hint}")
    if base is None and isinstance(source, Grammar):
        base = default
    return as_priced(source, base, charge)


def repeat_budget(budget: Any) -> float:
    """The repeat budget `δ ∈ (0, 1)` (V.D15)."""
    budget = real_number(budget, "the repeat budget δ")
    if not 0 < budget < 1:
        raise InvalidArgument(f"the repeat budget δ lies in (0, 1), got {budget}")
    return budget


def stage_clock(clock: Any) -> Clock:
    """The run's clock: `Clock()` when None."""
    if clock is None:
        return Clock()
    if not isinstance(clock, Clock):
        raise WrongType(f"clock is a Clock, for example Clock(n0=8), got {kind_of(clock)}")
    return clock


def draw_count(count: Any) -> int:
    """A draw count of a run: a whole number `≥ 1`."""
    return whole_number(count, "a draw count", least=1)


def run_seed(seed: Any) -> Any:
    """A run's seed as given, a negative int refused (numpy seeds from non-negative ints)."""
    if isinstance(seed, (int, np.integer)) and seed < 0:
        raise InvalidArgument(f"seed must be a non-negative int or a numpy Generator, got {seed}")
    return seed
