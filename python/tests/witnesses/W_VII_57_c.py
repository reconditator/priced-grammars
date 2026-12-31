"""VII.57(c)'s witness (PricedGrammars.Book.ChapterVII.witness_postGraph_discDiv_stringObs_eq): `s → ⟨A⟩ | ⟨B⟩ | c`, `A → a`, `B → a`, at the unit charge, full arm.

The word `a` has two parses. Equal shares give the rows `(1/4, 1/4, 1/2)` at `s`; the shares `(3/5, 3/5, 9/5)` at
`s` give `(1/8, 1/8, 3/4)`; both parse posteriors given `a` are `(1/2, 1/2)`, and the string divergence equals
the derivation divergence, `KL(P^y ‖ Q^y) = KL(P ‖ Q) = ½ ln(4/3)`: equality with ambiguity.
"""

import math

import scfg

EQUAL_ROWS_S = (1 / 4, 1 / 4, 1 / 2)
SECOND_SHARES = {"s": [3 / 5, 3 / 5, 9 / 5], "A": [1.0], "B": [1.0]}
SECOND_ROWS_S = (1 / 8, 1 / 8, 3 / 4)
DIVERGENCE = math.log(4 / 3) / 2


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> A | B | "c"\nA -> "a"\nB -> "a"')


def priced():
    """`P`: equal shares at the unit charge."""
    return grammar().price(charge=scfg.UnitCharge())


def second():
    """`Q`: the shares `(3/5, 3/5, 9/5)` at `s` at the unit charge."""
    return grammar().price(charge=scfg.UnitCharge(), shares=SECOND_SHARES)
