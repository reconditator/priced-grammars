"""II.40(c): `s → a | a′` — a proper mixture of two distinct pricing outputs can be a pricing (II.40(c), witness).

Every strictly positive row is the pricing output of exactly one share vector at every charge (I.21); at the unit charge
the rows `(1/5, 4/5)` and `(4/5, 1/5)` are the shares `(2/5, 8/5)` and `(8/5, 2/5)`, and their mixture at `λ = 1/2`,
`(1/2, 1/2)`, is the equal-share pricing.
"""

import scfg

ROW_P = (1 / 5, 4 / 5)
ROW_Q = (4 / 5, 1 / 5)


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> "a" | "b"')


def priced(row, charge=None):
    return grammar().import_probabilities({"s": list(row)}, charge=scfg.UnitCharge() if charge is None else charge)
