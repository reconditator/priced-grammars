"""II.8(c)'s rule, the witness of II.8(e) and W-II.7: `R → ⟨G⟩ | ⟨N⟩` at charges `(1, 1)` over the terminal
rules `G` (charges `(3, 1)`) and `N` (charges `(2, 6/5)`), equal shares.

Both solved charges through `R`'s productions are `5/2`, the row is `(1/2, 1/2)`; the cumulant sources at `R`
are `b_4 = 27/100`, `b_5 = 27/25`, `b_6 = 27/50`, `b_7 = −86373/6250`, `b_8 = −7347753/125000`, nonzero through
order twelve, while every share gap at `R` vanishes.
"""

from fractions import Fraction

import scfg

CHARGE = {("R", 0): 1.0, ("R", 1): 1.0, ("G", 0): 3.0, ("G", 1): 1.0, ("N", 0): 2.0, ("N", 1): 6 / 5}
SOURCES = {4: Fraction(27, 100), 5: Fraction(27, 25), 6: Fraction(27, 50), 7: Fraction(-86373, 6250),
           8: Fraction(-7347753, 125000)}


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        R -> G | N
        G -> "g1" | "g2"
        N -> "n1" | "n2"
    ''')


def priced():
    return grammar().price(charge=CHARGE)
