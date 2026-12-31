"""VI.20(b)'s witness: `R₁ → ⟨R₂⟩⟨R₂⟩ | ε`, `R₂ → ⟨R₁⟩⟨R₁⟩ | ε` at the unit charge and equal shares, from `R₁`.

`Γ̄ = (1 + √5)/2` at both rules; the Fisher information pulled back to shares, `DχᵀF_outDχ`, has a nonzero
entry between the coordinates of the two rules: it couples rules (it is not block-diagonal).
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R1 -> R2 R2 | ""\nR2 -> R1 R1 | ""')


def priced(shares=None):
    return grammar().price(charge=scfg.UnitCharge(), shares=shares)
