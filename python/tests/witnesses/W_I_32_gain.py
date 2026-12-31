"""I.32's witness "the gain is bounded, and from a small charge arbitrarily small" (`PricedGrammars.Book.ChapterI.witness_selfPair_formula`,
`PricedGrammars.Book.ChapterI.witness_selfPair_values`).

`R → ⟨S⟩ | ⟨R⟩⟨R⟩`, `S → ε`, start `R`, charge `1` on `R → ⟨S⟩` and `S → ε`, `a > 0` on `p = R → ⟨R⟩⟨R⟩`, equal shares:
`Γ̄(S) = 1`, `Γ̄(R → ⟨S⟩) = 2`, `Γ̄(R) = ((6 − a) + √((a + 2)(a + 18)))/4`, `P(p|R) = Γ̄(R)/(2(a + 2Γ̄(R))) < 1/4`.
"""

import math

import numpy as np

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> S | R R\nS -> ""')


def priced(a: float):
    return grammar().price(charge=np.array([1.0, a, 1.0]))


def gbar_r(a: float) -> float:
    """The closed form of `Γ̄(R)`, the positive root of `2Γ̄² − (6 − a)Γ̄ − 4a = 0`."""
    return ((6 - a) + math.sqrt((a + 2) * (a + 18))) / 4
