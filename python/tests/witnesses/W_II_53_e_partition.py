"""II.53(e)'s second witness (with II.39(d), II.40): `s → ⟨s⟩ | e` at `P(stay) = 1/5` and `Q(stay) = 4/5`.

The midpoint `½ ln P + ½ ln Q` has weights `(2/5, 2/5)`, tree total `2/3` and names the stay output `2/5`;
the row-wise mixture and the row-wise renormalised table both give `1/2` (II.53(e), partition).
"""

import numpy as np

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> s | "e"')  # production 0 the stay, 1 the exit


P_STAY, Q_STAY = 1 / 5, 4 / 5


def log_rows(stay: float) -> np.ndarray:
    return np.log([stay, 1 - stay])
