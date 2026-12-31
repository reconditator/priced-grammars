"""I.25(b)'s witness: `R₁ → ⟨R₂⟩⟨R₂⟩ | ε`, `R₂ → ⟨R₁⟩ | ε` (I.25(b)).

The closed share vector with support `{R₁ → ⟨R₂⟩⟨R₂⟩, R₂ → ε}` is `(2, 0; 0, 2)`; the share vectors
`(2 − t, t; t, 2 − t)` approach it as `t → 0`. Every one of them prices subcritically, at any charge, while `R₁`'s row
sum `2·P(⟨R₂⟩⟨R₂⟩|R₁)` tends to `2`: in a branching component a row sum above one is compatible with safety.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R1 -> R2 R2 | ""\nR2 -> R1 | ""')


def shares(t: float) -> dict:
    """The share vector at distance `t` from the closed face (rows sum to `n_R = 2`)."""
    return {"R1": [2.0 - t, t], "R2": [t, 2.0 - t]}


def priced(t: float, charge=None):
    return grammar().price(charge=scfg.UnitCharge() if charge is None else charge, shares=shares(t))
