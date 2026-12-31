"""W-I.55: `s → ⟨A⟩ | ⟨B⟩` at `(1/2, 1/2)`, `A → ⟨A⟩⟨A⟩ | a` at `(3/5, 2/5)`, `B → ⟨B⟩⟨B⟩ | b` at `(β, 1 − β)`,
rules in the order `(s, A, B)` (I.55, a reducible supercritical law: (b) fails;
`PricedGrammars.Book.ChapterI.witness_twoBranch_extra_fixedPoint`,
`PricedGrammars.Book.ChapterI.witness_twoBranch_limit_zero_beyond_finishing`).

At `β = 3/5`: `ρ = 6/5` with the strictly positive right eigenvector `(5/6, 1, 1)`, and `(5/6, 1, 2/3)` is a fixed
point of `T_Q` in `[0, 1]^V` that is neither `q` nor `𝟙`. At `β = 4/5`: `ρ = 8/5`, `v = (5/16, 0, 1)`, `q_s = 11/24`,
and `Q_s(W = 0) ≥ 1/2` (a root production `s → ⟨A⟩` gives `W = 0`).
"""

import numpy as np

import scfg

THIRD_FIXED_POINT = np.array([5 / 6, 1.0, 2 / 3])
V_AT_THREE_FIFTHS = np.array([5 / 6, 1.0, 1.0])
V_AT_FOUR_FIFTHS = np.array([5 / 16, 0.0, 1.0])


def law(beta: float) -> np.ndarray:
    return np.array([0.5, 0.5, 0.6, 0.4, beta, 1 - beta])


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> A | B\nA -> A A | "a"\nB -> B B | "b"')
