"""DRAW's readings beyond the book's operations: labelled draws and coupled pairs.

`Labelled` (a draw with the labels of its nodes on the rooted labelled copy), `Antithetic` (a generator
reading `1 − u`) and `Pairs` (two drawers on one random stream per pair). Each draw of a pair reads one
pricing output; only the coupling is new. `draw.py` re-exports every name here; its module docstring
("Readings only") holds the mathematics.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Any

import numpy as np

from .derivation import Derivation

if TYPE_CHECKING:
    from .draw import Drawer

__all__ = ["Antithetic", "Labelled", "Pairs"]


class Labelled(tuple):
    """A labelled draw: `(derivation, labels)`, the labels of the rooted labelled copy's nodes in
    preorder (the draw law's labels, VII.D26)."""

    __slots__ = ()

    def __new__(cls, derivation: Derivation, labels: Any):
        return super().__new__(cls, (derivation, tuple(labels)))

    def __getnewargs__(self) -> tuple:
        return tuple(self)  # pickled and copied through `__new__`'s two arguments

    @property
    def derivation(self) -> Derivation:
        """The derivation drawn."""
        return self[0]

    @property
    def labels(self) -> tuple:
        """The labels of its nodes, in preorder."""
        return self[1]


class Antithetic(np.random.Generator):
    """The antithetic reflection of a generator: `random()` reads `1 − u` and `integers` the reflected
    integer, on the same bit stream; each marginal is uniform, so a drawer reading it draws its own law."""

    def random(self, *args: Any, **kwargs: Any) -> Any:
        return 1.0 - super().random(*args, **kwargs)

    def integers(self, low: Any, high: Any = None, size: Any = None, dtype: Any = np.int64,
                 endpoint: bool = False) -> Any:
        x = super().integers(low, high, size=size, dtype=dtype, endpoint=endpoint)
        lo, hi = (0, low) if high is None else (low, high)
        return lo + hi - x if endpoint else lo + hi - 1 - x


class Pairs:
    """Coupled draws (Python readings, beyond the book's operations): `first` and `second`, two drawers,
    read the SAME random stream for each pair (common random numbers; `antithetic=True`: the second reads the antithetic
    reflection of it). Each coordinate's marginal is its drawer's draw law; only the coupling is new."""

    def __init__(self, first: "Drawer", second: "Drawer", antithetic: bool = False):
        self.first, self.second, self.antithetic = first, second, antithetic

    def __repr__(self) -> str:
        return f"<Pairs {'antithetic' if self.antithetic else 'common'} {self.first!r} | {self.second!r}>"

    def draw(self, rng: np.random.Generator) -> tuple[Derivation, Derivation]:
        """One pair, both read from one stream seeded from `rng`."""
        seed = int(rng.integers(2**63))
        a = self.first.draw(np.random.Generator(np.random.PCG64(seed)))
        other = Antithetic if self.antithetic else np.random.Generator
        return a, self.second.draw(other(np.random.PCG64(seed)))

    def draws(self, n: int, seed: Any = None) -> tuple[tuple[Derivation, Derivation], ...]:
        """`n` pairs, from a seed or a generator."""
        from .sample import generator, whole_number

        rng = generator(seed)
        return tuple(self.draw(rng) for _ in range(whole_number(n, "n")))
