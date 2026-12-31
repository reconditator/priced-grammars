"""II.41(c)'s grammar: `s → e | ⟨A⟩`, `A → a`, at the unit charge and equal shares.

`Γ̄(A) = 1`, `Γ̄(s) = 4/3`, `P(⟨A⟩|s) = 1/3`; visits from `s` are `(1, 1/3)`. The witness of II.51(b):
the spine occupies `s` with expectation `1` and `A` with `1/4` but stops at `s` with probability `3/4`
and at `A` with `1/4` (spine kernel `K(s, A) = 1/4`, killing `3/4` at `s` and `1` at `A`).
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        s -> "e" | A
        A -> "a"
    ''')


def priced():
    return grammar().price(charge=scfg.UnitCharge())
