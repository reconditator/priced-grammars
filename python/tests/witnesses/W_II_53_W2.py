"""II.53's witness W2, the boundary inside the domain: `S → ⟨S⟩⟨S⟩ | ε` from the safe rows `(1/4, 3/4)`
along the size line `ln P + (ln x)·𝟙`.

`Z = (x/4) Z² + 3x/4`, finite exactly for `x ≤ 2/√3`, interior exactly below; at `x = 2/√3` the tree total is
`√3`, the named branching output `1/2`, and the named law critical (II.53-W2).
"""

import math

import numpy as np

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text("S -> S S | ε")  # production 0 the branching one


ROWS = (0.25, 0.75)
END = 2 / math.sqrt(3)  # the size line's exit point


def table(x: float) -> np.ndarray:
    return np.log(ROWS) + math.log(x)


def total(x: float) -> float:
    """The least root of `Z = (x/4) Z² + 3x/4` (finite for `x ≤ 2/√3`)."""
    return (1 - math.sqrt(1 - 3 * x * x / 4)) / (x / 2)
