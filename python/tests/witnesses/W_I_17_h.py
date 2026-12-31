"""W-I.17(h): `R → t | ⟨R⟩⟨R⟩` — at every `r ≥ 0` the rung operator has no nonnegative fixed point (I.17(h)).

With production charges `a = γ(t)` and `b + 2x`, the rung value at `r ≥ 0` is at least the arithmetic mean
`(a + b)/2 + x > x`.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> "t" | R R')
