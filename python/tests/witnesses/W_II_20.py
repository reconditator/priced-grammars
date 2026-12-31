"""W-II.20: `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b_1⟨B⟩ | b_2⟨B⟩ | e_1 | e_2 | e_3` (II.20, witness).

At the share vector whose rows are `(θ_A, 1 − θ_A)` and `(θ_B/2, θ_B/2, (1 − θ_B)/3 ×3)`, `θ_A > θ_B` (the row of
`S` is free; `(1/2, 1/2)` here): `𝒫(β) = max(β ln θ_A, ln 2 + β ln(θ_B/2))`, `b = ln 2 > 0`, `𝒫` is affine near `1`
and `h(1) = 0`: the curvature hypothesis of II.20(a) cannot be dropped.
"""

import scfg

THETA_A, THETA_B = 0.6, 0.4


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        S -> A | B
        A -> A | ""
        B -> "b1" B | "b2" B | "e1" | "e2" | "e3"
    ''')


def priced(theta_a: float = THETA_A, theta_b: float = THETA_B):
    rows = {"S": [0.5, 0.5], "A": [theta_a, 1 - theta_a], "B": [theta_b / 2, theta_b / 2] + [(1 - theta_b) / 3] * 3}
    return grammar().import_probabilities(rows, charge=scfg.UnitCharge())
