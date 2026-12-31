"""W-I.39: `R → ⟨T⟩ | r`, `T → t | u`, charges `1, 2, 1, 3`, equal shares, and the share transfer of `δ = 1/2` from
`u` to `t` at `T` (I.39′; `PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_transfer`, `PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_values_before`,
`PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_values_after`, `PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_growth`).

Acyclic, so every quantity is rational. Before (equal shares): `Γ̄(t) = 1 < Γ̄(u) = 3`, `Γ̄(T) = 3/2`,
`Γ̄(R → ⟨T⟩) = 5/2`, `Γ̄(R) = 20/9`, `P(t|T) = 3/4`, `P(⟨T⟩|R) = 4/9`. After (shares `3/2, 1/2` at `T`):
`Γ̄(T) = 6/5`, `Γ̄(R → ⟨T⟩) = 11/5`, `Γ̄(R) = 44/21`, `P(t|T) = 9/10`, `P(⟨T⟩|R) = 10/21`. The growth chain
`g(T) = 4/5 < g(R → ⟨T⟩) = 22/25 < g(R) = 33/35 < g(R → r) = 1`: the largest fall is at `T`, and `R`'s row, its
shares untouched, moves toward the production that leans on `T`.
"""

from fractions import Fraction

import scfg

# production order: (R,0) R→⟨T⟩, (R,1) R→r, (T,0) T→t, (T,1) T→u
CHARGE = {("R", 0): 1.0, ("R", 1): 2.0, ("T", 0): 1.0, ("T", 1): 3.0}
RECEIVER, GIVER, DELTA = ("T", 0), ("T", 1), 0.5

BEFORE = {"rule": {"R": Fraction(20, 9), "T": Fraction(3, 2)},
          "through": {("R", 0): Fraction(5, 2), ("T", 0): Fraction(1), ("T", 1): Fraction(3)},
          "law": {("T", 0): Fraction(3, 4), ("R", 0): Fraction(4, 9)}}
AFTER = {"rule": {"R": Fraction(44, 21), "T": Fraction(6, 5)},
         "through": {("R", 0): Fraction(11, 5)},
         "law": {("T", 0): Fraction(9, 10), ("R", 0): Fraction(10, 21)}}
GROWTH = {"T": Fraction(4, 5), ("R", 0): Fraction(22, 25), "R": Fraction(33, 35), ("R", 1): Fraction(1)}


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> T | "r"\nT -> "t" | "u"')


def before():
    """The pricing at equal shares."""
    return grammar().price(charge=CHARGE)


def after():
    """The pricing after the transfer, the charge held (`PricedGrammar.share_transfer`)."""
    return before().share_transfer(RECEIVER, GIVER, DELTA)
