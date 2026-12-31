"""W-I.52: `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨A⟩ | a`, `B → ⟨B⟩⟨B⟩⟨B⟩ | b` at `(1/2, 1/2)` at `s` and `A` and `(1/3, 2/3)`
at `B`, rules in the order `(s, A, B)` (I.52, two critical components that cannot reach each other;
`PricedGrammars.Book.ChapterI.witness_twoCritical_not_isIrreducible`).

`ρ(M_Q) = 1`, `M_Q 𝟙 = 𝟙`, `M_Q` reducible (no production references `s`, so no strictly positive left Perron
vector exists). Given a node at depth `n` the root applies `s → ⟨A⟩` with probability tending to `2/3`; (e)'s law at
`s → ⟨A⟩` is `1/2` at `v = 𝟙` and `2/3` at `v = (3/2, 2, 1)`. At the unit charge the read-off `m′(𝔰)` at `s` is
`(1, 1)` at every `𝔰 > 1`; at a charge with `d(A) = 2 d(B)` its limit at `s → ⟨A⟩` is `4/3`.
"""

import numpy as np

import scfg

LAW = np.array([0.5, 0.5, 0.5, 0.5, 1 / 3, 2 / 3])
DEEP_ROOT_A = 2 / 3
V_ONE = np.array([1.0, 1.0, 1.0])
V_DEEP = np.array([1.5, 2.0, 1.0])


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> A | B\nA -> A A | "a"\nB -> B B B | "b"')
