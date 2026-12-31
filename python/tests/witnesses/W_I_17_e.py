"""W-I.17(e): one rule with two terminal productions at charges `a, b > 0` (I.17(e), witness family).

No references, so `γ_x(p) = γ(p)` at every state; every shape's operator is constant and has the fixed point
`(aφ(a) + bφ(b))/(φ(a) + φ(b))`. Equal contributions there force `aφ(a) = bφ(b)`.
"""

import numpy as np

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> "a" | "b"')


def charge(a: float, b: float) -> np.ndarray:
    return np.array([a, b], dtype=float)
