"""VI.23's factor witnesses at the unit charge, each a curve of output rows (pricing outputs, entered by the
chart) as `ε → 0`; rows list the reference production first, the terminal `t(R)` second.

- `W1` (`s_Γ̄` diverges alone): `S → ⟨A⟩⟨B⟩|ε, A → ⟨A⟩|ε, B → ⟨B⟩|ε` at `(1/2, 1/2), (1/2, 1/2), (ε, 1 − ε)`;
  `Γ̄(A) = 2`, `Γ̄(B) = 1/(1 − ε)`.
- `W2` (`s_P` diverges alone): `S → ⟨A⟩|ε, A → ⟨B⟩|ε, B → ⟨B⟩|ε` at `(1/2, 1/2), (1 − ε, ε), (1/2, 1/2)`;
  `Γ̄(B) = 2`, `Γ̄(A) = 3 − 2ε`, `Γ̄(S) = 1 + Γ̄(A)/2`.
- `KAPPA` (`κ_res` diverges alone): `A → ⟨B⟩|ε, B → ⟨A⟩|ε` at `(1 − ε, ε)` at both rules; `κ_res² = ε⁻²`.
- `CANCEL` (two factors cancel): `A → ⟨A⟩⟨B⟩|ε, B → ⟨B⟩|ε` at `(1/2, 1/2)`, `(1 − ε, ε)`; `s_P` and `κ_res`
  diverge together, `cond(J_res)` stays bounded.
- `RANK1` (the full `cond(K)` fails on the lower side): `A → ⟨B⟩ | a`, `B → ⟨A⟩` at `A`'s output `(1 − ε, ε)`;
  `J_res` has rank one and `cond(J_res) = 1` on its nonzero singular values, while `cond((I − J)⁻¹)` diverges.
"""

import scfg

W1 = 'S -> A B | ""\nA -> A | ""\nB -> B | ""'
W2 = 'S -> A | ""\nA -> B | ""\nB -> B | ""'
KAPPA = 'A -> B | ""\nB -> A | ""'
CANCEL = 'A -> A B | ""\nB -> B | ""'
RANK1 = 'A -> B | "a"\nB -> A'


def rows(name: str, e: float) -> dict:
    return {
        "W1": {"S": [0.5, 0.5], "A": [0.5, 0.5], "B": [e, 1 - e]},
        "W2": {"S": [0.5, 0.5], "A": [1 - e, e], "B": [0.5, 0.5]},
        "KAPPA": {"A": [1 - e, e], "B": [1 - e, e]},
        "CANCEL": {"A": [0.5, 0.5], "B": [1 - e, e]},
        "RANK1": {"A": [1 - e, e], "B": [1.0]},
    }[name]


def priced(name: str, e: float):
    g = scfg.Grammar.from_text(globals()[name])
    return g.import_probabilities(rows(name, e), charge=scfg.UnitCharge())
