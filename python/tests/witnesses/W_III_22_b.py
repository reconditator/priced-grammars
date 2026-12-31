"""W-III.22(b): `A → ⟨A⟩⟨B⟩ | ε`, `B → ⟨B⟩ | ε` at the output rows `(4/5, 1/5; 1/2, 1/2)` (a pricing output, I.21).

Branching and reducible: the gap `𝒫(β) − ln ρ(M_β)` is `≈ +0.151` at `β = 1` and `≈ −0.162` at `β = 2`.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> A B | ""\nB -> B | ""')


def priced():
    return grammar().import_probabilities({"A": [0.8, 0.2], "B": [0.5, 0.5]}, charge=scfg.UnitCharge())
