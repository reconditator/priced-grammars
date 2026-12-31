"""W-II.22: `S → ⟨A⟩ | ⟨B⟩`, `A → a₁⟨A⟩ | a₂⟨A⟩ | e`, `B → b₁⟨B⟩⟨T⟩ | b₂⟨B⟩⟨T⟩ | f`, `T → t` (II.22(c), witness).

Every stay of `A` and of `B` at output `τ/2` (rows `(τ/2, τ/2, 1 − τ)`; the row of `S` free, `(1/2, 1/2)` here):
`𝒫_A(β) = ln 2 + β ln(τ/2)`, `𝒫_B = 𝒫_A/2` (each stay of `B` carries one extra node: span `2`), the common root
`β* = ln 2/ln(2/τ)` and a corner there, left slope `ln(τ/2)`, right slope `ln(τ/2)/2`;
`−β*𝒫′_−(β*) = ln 2 = b` and `−β*𝒫′_+(β*) = (ln 2)/2`.
"""

import scfg

TAU = 0.5


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        S -> A | B
        A -> "a1" A | "a2" A | "e"
        B -> "b1" B T | "b2" B T | "f"
        T -> "t"
    ''')


def priced(tau: float = TAU):
    row = [tau / 2, tau / 2, 1 - tau]
    return grammar().import_probabilities({"S": [0.5, 0.5], "A": row, "B": row, "T": [1.0]},
                                          charge=scfg.UnitCharge())
