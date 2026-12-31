"""IV.8(b)'s witness: `R → e | ⟨X⟩⟨R⟩ | ⟨Y⟩⟨R⟩ | ⟨Z⟩⟨R⟩`, `X → x_1 | x_2`, `Y → y_1 | y_2 | y_3`, `Z → z_1 | z_2`
(IV.8(b)).

The three stays reference `R` once each, so they have one in-component sum `I = Γ̄(R)`; their `below`-values are
`eff(X) = 2`, `eff(Y) = 3`, `eff(Z) = 2` at the Diversity export vector. Two stays stand in the ratio
`(m₁/m₂)·B₁(1 + B₂I)/(B₂(1 + B₁I)) < (m₁/m₂)(1 + B₂I)/(B₂I)`; the stays through `X` and `Z` (equal `below`) stand in
their share ratio. Also IV.15(a)'s witness (larger `below`, equal `inSum`: smaller solved charge through it, larger probability).
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        R -> "e" | X R | Y R | Z R
        X -> "x1" | "x2"
        Y -> "y1" | "y2" | "y3"
        Z -> "z1" | "z2"
    ''')
