"""W-II.60(f): `S → ⟨A⟩ | b`, `A → c` with the exponents `a(S → ⟨A⟩) = 2`, `a(A → c) = 2`, `a(S → b) = 3`: the
production `S → ⟨A⟩` has dearest step `2` and total `4`, `S → b` dearest step `3` and total `3`. At equal shares and the
charge `e^{θa}`, `P(S → ⟨A⟩ | S) = 1/(1 + 2e^{−θ}) → 1` (the pricing avoids the dearest step), while the
maximum-entropy law at the charge `a` has `Q_θ(S → b | S) = 1/(1 + e^{−θ}) → 1` (it avoids the dearest total)
(`PricedGrammars.Book.ChapterII.witness_stepTotal_bottleneck_ne_cheapest`; the skeleton `stepTotal`, the exponents
`stepTotalExponents`). By hand: `Γ̄(A) = e^{2θ}`, `Γ̄(S → ⟨A⟩) = 2e^{2θ}`, `Γ̄(S → b) = e^{3θ}`; `Z_θ(A) = e^{−2θ}`,
`Z_θ(S) = e^{−4θ} + e^{−3θ}`.
"""

import math

import numpy as np

import scfg

EXPONENTS = np.array([2.0, 3.0, 2.0])  # production order: (S, 0) S → ⟨A⟩, (S, 1) S → b, (A, 0) A → c
THROUGH = {("S", 0): 2.0, ("S", 1): 3.0, ("A", 0): 2.0}  # bt_a(p)
CHEAPEST = {("S", 0): False, ("S", 1): True, ("A", 0): True}


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> A | "b"\nA -> "c"')


def pricing_row(theta: float) -> float:
    """`P_{e^{θa},𝟙}(S → ⟨A⟩ | S)`."""
    return 1.0 / (1.0 + 2.0 * math.exp(-theta))


def max_entropy_row(theta: float) -> float:
    """`Q_θ(S → b | S)`."""
    return 1.0 / (1.0 + math.exp(-theta))
