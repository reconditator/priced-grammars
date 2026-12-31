"""II.53(e)'s first witness: `A → ⟨B⟩⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩⟨A⟩ | b`.

The mean matrix of the rows `(a, 1 − a)` at `A` and `(b, 1 − b)` at `B` (the branching production first)
is `[[0, 3a], [3b, 0]]`, radius `3√(ab)`: the rows `(0.9, 0.1)/(0.1, 0.9)` and `(0.1, 0.9)/(0.9, 0.1)` are safe
with radius `0.9`; their row midpoint `(0.5, 0.5)/(0.5, 0.5)` has radius `1.5` (II.53(e), rows).
"""

from fractions import Fraction

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        A -> B B B | "a"
        B -> A A A | "b"
    ''')


def rows(a, b) -> list:
    """The row table: `a` on `A`'s branching production, `b` on `B`'s (exact when given as fractions)."""
    a, b = Fraction(a), Fraction(b)
    return [a, 1 - a, b, 1 - b]


FIRST = (Fraction(9, 10), Fraction(1, 10))
SECOND = (Fraction(1, 10), Fraction(9, 10))
MIDPOINT = (Fraction(1, 2), Fraction(1, 2))
