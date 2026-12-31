"""VI.9(f)'s reading of (b): `S → ⟨S⟩⟨S⟩ | ε` read with bodies `S → S S | a`, the data the string `a`.

The only derivation yielding `a` is the one-node one, so the string observation is (b)'s observation and EM's
step from every fed share vector is `(0, 2)`: the binary production is masked.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S S | "a"')


def priced(shares=(1.0, 1.0)):
    return grammar().price(charge=scfg.UnitCharge(), shares={"S": list(shares)})
