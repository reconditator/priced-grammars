"""W-I.54: `A → ⟨A⟩ | ⟨B⟩ | a` at `(1/2, 1/4, 1/4)`, `B → ⟨B⟩ | b` at `(β, 1 − β)` (I.54, a reducible subcritical law:
the two-sided bound fails; `PricedGrammars.Book.ChapterI.witness_chainPair_not_twoSided`).

`ρ = 1/2` for `β ≤ 1/2`. At `β = 1/2`: `Q_A(a node at depth n) = (1/2)^n (1 + n/2)` (the upper side fails). At
`β = 1/4`: `Q_B(a node at depth n) = (1/4)^n` and `Q_A(a node at depth n) = 2(1/2)^n − (1/4)^n` (the lower side
fails at `B`).
"""

import numpy as np

import scfg


def law(beta: float) -> np.ndarray:
    return np.array([0.5, 0.25, 0.25, beta, 1 - beta])


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> A | B | "a"\nB -> B | "b"')
