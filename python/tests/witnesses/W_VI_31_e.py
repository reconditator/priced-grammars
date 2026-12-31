"""W-VI.31(e): `s → a | a′` at the unit charge, the equal-share pricing as the base law, and the condition
"expected uses of `a` at most `1/4`" listed twice.

`P⋆` has row `(1/4, 3/4)` (shares `(1/2, 3/2)`), the row identity reads `ln(1/2) = −(ζ₀ + ζ₁) − π` and
`ln(3/2) = −π`, so the doubled condition's multipliers sum to `ln 3 > 0`: they split between the copies in more
than one way (the multiplier is not unique).
"""

import scfg
from scfg.target import Expect


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> "a" | "a2"')


def base():
    return grammar().price(charge=scfg.UnitCharge())


def condition():
    return Expect(("s", 0)) <= 0.25


def doubled():
    return [condition(), condition()]
