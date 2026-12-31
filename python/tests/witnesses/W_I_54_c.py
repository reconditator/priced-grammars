"""W-I.54(c): `A → ⟨B⟩ | a` at `(1/2, 1/2)`, `B → ⟨A⟩ | b` at `(1/8, 7/8)` (I.54(c), primitivity is needed;
`PricedGrammars.Book.ChapterI.witness_swapGrammar_survival_periodic`, `PricedGrammars.Book.ChapterI.witness_swapGrammar_survival`).

`ρ = 1/4`, `M_Q` irreducible with period two: `Q_A(a node at depth n) / ρ^n` alternates between `1` and `2`. The
clause's Kind witness is the same skeleton at `(1/2, 1/2)` in both rows: `ρ = 1/2`, `Q_A(a node at depth n) = 2^{−n}`.
"""

import numpy as np

import scfg

LAW = np.array([0.5, 0.5, 1 / 8, 7 / 8])
KIND_LAW = np.array([0.5, 0.5, 0.5, 0.5])


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> B | "a"\nB -> A | "b"')
