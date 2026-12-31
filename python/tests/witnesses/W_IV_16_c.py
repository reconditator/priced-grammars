"""IV.16(c)'s witness (normalised shares instead): `R → ⟨A⟩ | ⟨B⟩`, `A → a_1 | a_2`, `B → ⟨C⟩`, `C → c_1 | c_2`
(IV.16(c)).

`below(⟨A⟩) = below(⟨B⟩) = 2`, so the normalised shares `n_R below(p)/Σ below` are equal; at the unit charge the
solved charges through the exits are `2` and `3`, and the exit ratio is `3/2`, not the variety ratio `1`: exit balancing
is lost.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        R -> A | B
        A -> "a1" | "a2"
        B -> C
        C -> "c1" | "c2"
    ''')
