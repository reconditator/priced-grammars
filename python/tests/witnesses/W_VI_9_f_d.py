"""VI.9(f)'s reading of (d): `S → ⟨S⟩ | ε` read with bodies `S → S | a`, the data the string `a`.

Every derivation (a chain of `⟨S⟩` ending in `ε`; infinitely many) yields `a`, so the string observation is
everything and every strictly positive share vector is a fixed point of EM: a ridge of fixed points.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S | "a"')


def priced(shares=(1.0, 1.0)):
    return grammar().price(charge=scfg.UnitCharge(), shares={"S": list(shares)})
