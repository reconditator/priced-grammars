"""II.53's witness W5, a supercritical table inside the domain: `S → ⟨S⟩⟨S⟩ | ε` at the rows `(3/5, 2/5)`
(radius `6/5`): `ln P` is interior, its tree total is the finishing probability `2/3`, and it names the
conditioned rows `(2/5, 3/5)`, not `P` (II.53-W5).
"""

from fractions import Fraction

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text("S -> S S | ε")


ROWS = [Fraction(3, 5), Fraction(2, 5)]
