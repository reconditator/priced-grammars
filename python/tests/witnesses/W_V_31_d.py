"""V.31(d)'s witness: one rule `S → a | b | c` at the output rows `(1/2, 1/4, 1/4)` and `(1/6, 5/12, 5/12)` (V.31(d)).

Both are pricing outputs (I.21); they have the same size strata at orders one and two (`Σ P = 1`, `Σ P² = 3/8`, all at
size 1) and different `𝔼 U(3)` under three draws from the one law: `65/32` against `583/288`
(`3 − 3 Σ P² + Σ P³`, `Σ P³ = 5/32` against `43/288`).
"""

from fractions import Fraction

import scfg

ROWS_P = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4))
ROWS_Q = (Fraction(1, 6), Fraction(5, 12), Fraction(5, 12))


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> "a" | "b" | "c"')


def priced(rows=ROWS_P, charge=None):
    return grammar().import_probabilities({"S": [float(r) for r in rows]},
                                          charge=scfg.UnitCharge() if charge is None else charge)
