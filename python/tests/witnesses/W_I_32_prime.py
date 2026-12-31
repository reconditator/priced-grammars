"""W-I.32′: a set re-charge is not monotone concentration (I.32″; `PricedGrammars.Book.ChapterI.witness_rechargedSetGrammar_not_forall_uses`, `_logSum`, `_fall`).

`R0 → ε 1.09 | ⟨R0⟩⟨R1⟩ 5.97 | ⟨R3⟩⟨R3⟩ 0.64`; `R1 → ⟨R0⟩ 3.01 | ⟨R2⟩⟨R1⟩ 4.53 | ε 1.25`;
`R2 → ⟨R1⟩ 0.175 | ⟨R3⟩ 0.52 | ⟨R0⟩⟨R3⟩ 0.17 | ⟨R2⟩ 5.6`; `R3 → ⟨R0⟩⟨R1⟩ 0.51 | ⟨R3⟩⟨R1⟩ 0.49 | ⟨R1⟩ 1.56` (the
charges), one component, equal shares. The set `{R0:⟨R0⟩⟨R1⟩, R1:ε, R2:⟨R3⟩, R3:⟨R0⟩⟨R1⟩}` is re-charged by `e^{−z}`.
"""

import numpy as np

import scfg

CHARGE = np.array([1.09, 5.97, 0.64, 3.01, 4.53, 1.25, 0.175, 0.52, 0.17, 5.6, 0.51, 0.49, 1.56])
SET = (("R0", 1), ("R1", 2), ("R2", 1), ("R3", 0))


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        R0 -> "" | R0 R1 | R3 R3
        R1 -> R0 | R2 R1 | ""
        R2 -> R1 | R3 | R0 R3 | R2
        R3 -> R0 R1 | R3 R1 | R1
    ''')


def priced():
    return grammar().price(charge=CHARGE)


def at(z: float):
    """The pricing with the set re-charged by `e^{−z}` (RE-CHARGE, the emphasis `h = −z` on the set)."""
    return priced().recharge(dict.fromkeys(SET, -z))
