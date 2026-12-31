"""IV.19(d)'s witness (the Diversity charge is not data): `R → c | ⟨S⟩`, `S → s_1 | s_2` (IV.19(d)).

The base's charge on `R → ⟨S⟩` is `1/eff(S) = 1/2`; masking `S` to `s_1` gives the masked skeleton a base whose charge
there is `1`.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> "c" | S\nS -> "s1" | "s2"')


MASK = [("S", 1)]  # the production removed: `S` keeps `s_1`
