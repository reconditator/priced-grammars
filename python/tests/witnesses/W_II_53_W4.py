"""II.53's witness W4, a whole line on the boundary: `S → ⟨S⟩⟨S⟩ | ε` at the critical rows `(1/2, 1/2)` along
the gauge direction `(−1, +1)`: every point differs from `ln Q` by the rule potential `c ≡ t`, lies in `D_s`
outside its interior, has tree total `e^t` and names `(1/2, 1/2)` (II.53-W4).
"""

from fractions import Fraction

import numpy as np

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text("S -> S S | ε")


ROWS = [Fraction(1, 2), Fraction(1, 2)]
DIRECTION = np.array([-1.0, 1.0])


def table(t: float) -> np.ndarray:
    return np.log([0.5, 0.5]) + t * DIRECTION
