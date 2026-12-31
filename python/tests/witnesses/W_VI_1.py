"""VI.1's witness ("anchoring is needed"): `S → ⟨S⟩ | ε` with the count vector `(1, 0)`.

One use of the self-reference and none of the terminal production: the counts conserve flow with root mass
zero, are not anchored (a cyclic block receiving neither root mass nor flow from outside), and their count
matrix is `(1)`, of spectral radius one. The grammar itself is admissible at the unit charge.
"""

import numpy as np

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S | ""')


def counts() -> np.ndarray:
    """`N = (1, 0)`: the self-reference used once, the terminal production never."""
    return np.array([1.0, 0.0])


def priced():
    return grammar().price(charge=scfg.UnitCharge())
