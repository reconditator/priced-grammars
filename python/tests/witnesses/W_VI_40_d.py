"""VI.40(d): share mixing is not the average of fitted grammars (two witnesses).

(i) VI.15(c)'s grammar `R₁ → ⟨R₂⟩⟨R₂⟩ | ε`, `R₂ → ⟨R₁⟩⟨R₁⟩ | ε` with the two laws `P_A = (0.9, 0.1; 0.2, 0.8)` (the
shares `(1.98, 0.02; 1.68, 0.32)` at the unit charge) and its mirror `P_B`, held fixed and read off at each charge: the
midpoint of their share vectors prices `P(R₁ → ⟨R₂⟩⟨R₂⟩ | R₁) ≈ 0.426` at the unit charge and `≈ 0.587` at the charges
`(1, 3; 1, 0.5)`, while VI.40(c)(iv)'s average at equal proportions, the visitation taken from `R₁`, gives `11/20` at both
(`PricedGrammars.Book.ChapterVI.witness_shareMixingGrammar_midpoint_ne_average`).

(ii) `S → ⟨S⟩⟨A⟩ | ε`, `A → ⟨A⟩⟨A⟩ | ε` at the unit charge, share vectors `(1.6, 0.4; 1.9, 0.1)` and
`(1.8, 0.2; 0.1, 1.9)`: `Γ̄(S) ≈ 3.996` and `≈ 4.023` at the ends and `≈ 3.446` at the share midpoint, below both; the
average's `Γ̄(S)` is the mean of the two ends
(`PricedGrammars.Book.ChapterVI.witness_shareAverageChain_chargedLfp_midpoint_lt`).
"""

import numpy as np

import scfg

SHARES_A = {"R1": [1.98, 0.02], "R2": [1.68, 0.32]}
SHARES_B = {"R1": [1.68, 0.32], "R2": [1.98, 0.02]}
ROWS_A = (0.9, 0.1, 0.2, 0.8)
ROWS_B = (0.2, 0.8, 0.9, 0.1)
CHARGE_I = (1.0, 3.0, 1.0, 0.5)  # (1, 3; 1, 0.5), the reference production first at each rule
AVERAGE_I = 11 / 20
MIDPOINT_UNIT_I = 0.426
MIDPOINT_CHARGE_I = 0.587

SHARES_FIRST = {"S": [1.6, 0.4], "A": [1.9, 0.1]}
SHARES_SECOND = {"S": [1.8, 0.2], "A": [0.1, 1.9]}
ENDS_II = (3.996, 4.023)
MIDPOINT_II = 3.446


def share_mixing() -> scfg.Grammar:
    """(i): VI.15(c)'s grammar, start `R₁`."""
    return scfg.Grammar.from_text('R1 -> R2 R2 | ""\nR2 -> R1 R1 | ""')


def share_average_chain() -> scfg.Grammar:
    """(ii): `S → ⟨S⟩⟨A⟩ | ε`, `A → ⟨A⟩⟨A⟩ | ε`."""
    return scfg.Grammar.from_text('S -> S A | ""\nA -> A A | ""')


def charge_i() -> np.ndarray:
    return np.array(CHARGE_I)
