"""V.25's first witness skeleton `s → a | ⟨A⟩`, `A → ⟨A⟩ | b` (V.25(c) witness, V.25(e); `witness_V_25_tail`).

One derivation per size (`a` at size 1, `s → ⟨A⟩` over `A^k b` at size `k + 2`) and a reachable cyclic component
`{A}`: at the frontier `2` every size through `{A}` is in the saturated class, so the truncated ramp's factor is
constant along them and the stage law is the pricing of `G` at a share vector, at every positive charge.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        s -> "a" | A
        A -> A | "b"
    ''')


def priced(charge=None):
    """The unit base (equal shares at `charge`, the unit charge by default): the base the tests ramp from."""
    return grammar().price(charge=scfg.UnitCharge() if charge is None else charge)
