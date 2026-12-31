"""II.20(c)′: one linear rule with two stays and one exit (II.20(c), pointwise witness).

At the pricing (I.21(a)) whose row is `(a, δ, ε)`, `δ = e^{−1/ε²}`, `a = 1 − ε − δ`, `ε ∈ (0, 1/2)`:
`𝒫(β) = ln(a^β + δ^β)`, `r = −ln(1 − ε)`, `h_− = H((a, δ)/(1 − ε)) > 0`, `b = ln 2`, `√a + √δ < 1` so `β* ≤ 1/2`; as
`ε ↓ 0`, `r → 0`, `h_− → 0` and `β* → 0`: a pointwise positive entropy `h` does not force linear discovery.
The row enters by the chart (`import_probabilities`), never as an edit.
"""

import math

import scfg

EPSILONS = (0.45, 0.4, 0.3, 0.25, 0.2)


def row(eps: float) -> tuple[float, float, float]:
    delta = math.exp(-1 / eps**2)
    return 1 - eps - delta, delta, eps


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> "a" A | "b" A | "e"')


def priced(eps: float, charge=None):
    return grammar().import_probabilities({"A": list(row(eps))},
                                          charge=scfg.UnitCharge() if charge is None else charge)
