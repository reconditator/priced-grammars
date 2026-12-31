"""W-V.20: `S → e | ⟨T⟩`, `T → ⟨T⟩ | c` (V.20(c), witness `PricedGrammars.Book.ChapterV.witness_selfLoopTailGrammar_strength_dip`; the skeleton of V.25's first witness).

The statement's base has output rows `(9/10, 1/10)` at `S` and `(1 − u, u)` at `T`, `u = 10^{−30}`, at the exact measure
with `δ = 1/20`, `ε_tr = 10^{−3}` and the geometric clock from `N_0 = 1` (`N_1 = 3`, `N_2 = 9`): the frontier is `2`
at stages `0` and `1`, and `λ_0 > 8.23 > 6.63 > λ_1`. A double cannot hold the row `(1 − 10^{−30}, 10^{−30})`, so
`priced(u)` takes `u` as a parameter (a safe table read by the chart, I.21); the statement's numbers are the `u → 0`
limit, which the two-class model of its Lean docstring computes exactly.
"""

import scfg

U_PIN = 1e-30
DELTA, ETA, N0 = 1 / 20, 1e-3, 1


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        S -> "e" | T
        T -> T | "c"
    ''')


def priced(u: float = 1e-3, charge=None):
    """The base with output rows `(9/10, 1/10)`, `(1 − u, u)`, entered by IMPORT (the chart; never a row edit)."""
    return grammar().import_probabilities({"S": [0.9, 0.1], "T": [1 - u, u]},
                                          charge=scfg.UnitCharge() if charge is None else charge)
