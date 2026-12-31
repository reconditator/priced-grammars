"""An outside-uniform component for IV.15(d): `A → ⟨X⟩⟨A⟩ | ⟨X⟩ b | ⟨X⟩⟨A⟩⟨A⟩`, `X → x_1 | x_2 | x_3 | ⟨Y⟩`,
`Y → y_1 | y_2` (IV.15(d)).

Every production of `A` references exactly one rule outside its component (`X`, once), so `below` is the same on
`out(A)` at every export vector: the Diversity pricing has the unit-charge pricing's rows on `{A}`, whatever lies
below (the solved charges differ by one scale, IV.15(b)).
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        A -> X A | X "b" | X A A
        X -> "x1" | "x2" | "x3" | Y
        Y -> "y1" | "y2"
    ''')
