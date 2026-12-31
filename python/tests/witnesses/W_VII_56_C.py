"""VII.56(b), witness C: `S → ⟨S⟩⟨S⟩ | a` at `P = (1/4, 3/4)` with the one-state weighting `w(SS) = 4/3`, `w(a) = 1`.

`Z = Z²/3 + 3/4` has the double root `3/2`, so `Z = 3/2` is finite; the image's rows are `(1/3)·(3/2)²/(3/2) = 1/2`
and `(3/4)/(3/2) = 1/2`: proper and critical, so the size-weighted total `Σ|τ|·P(τ)·W(τ)` is infinite (a finite
total does not give a subcritical image). `P` is a pricing output (the import of a subcritical law, mean 1/2). The
grammar and law are also witness U's.
"""

from fractions import Fraction

import scfg
from scfg.structure import Weighting

LAW = (0.25, 0.75)
Z = Fraction(3, 2)
ROWS = (Fraction(1, 2), Fraction(1, 2))


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S S | "a"')


def priced():
    return grammar().import_probabilities(list(LAW))


def weighting() -> Weighting:
    return Weighting((0,), (1.0,), lambda q, p, c: 4 / 3 if p.index == 0 else 1.0, name="witness C")
