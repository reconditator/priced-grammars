"""II.20(a)'s asymptotic-slope witness: one linear rule with stay outputs `(0.6, 0.3)` and exit `0.1`
(II.20, slope witness): `𝒫(β) = ln(0.6^β + 0.3^β)`, `b_∞ = ln 0.6`, `𝒫(1) − b_∞ ≈ 0.405` but `h(3) ≈ 0.349`."""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> "a" A | "b" A | "e"')


def priced():
    return grammar().import_probabilities({"A": [0.6, 0.3, 0.1]}, charge=scfg.UnitCharge())
