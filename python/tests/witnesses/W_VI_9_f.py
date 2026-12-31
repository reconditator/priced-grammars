"""W-VI.9(f): `s → a | a` — two productions with the same one-token body (VI.9(f), strings).

Every derivation yields `a`, and `a` has two derivations (the grammar is ambiguous; a witness grammar only). At
every positive charge every share vector gives `a` probability one, so every two share vectors give every word
the same probability, while distinct share vectors give distinct derivation laws: shares are not identifiable
from strings.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> "a" | "a"')


def priced(shares=(1.0, 1.0), charge=None):
    return grammar().price(charge=scfg.UnitCharge() if charge is None else charge, shares={"s": list(shares)})
