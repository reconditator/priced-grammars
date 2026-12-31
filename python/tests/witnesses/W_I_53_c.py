"""W-I.53(c): `A → ⟨B⟩⟨B⟩ | a` at `(1, 0)`, `B → ⟨A⟩ | b` at `(1/2, 1/2)` (I.53(c), periodicity;
`PricedGrammars.Book.ChapterI.witness_alternatingPair_not_tendsto_cond_derivCensus`).

`M_Q = [[0, 2], [1/2, 0]]`: irreducible, critical, period two. A node at depth `n` from `A` is labelled `A` when `n`
is even and `B` when `n` is odd, so `gen_n / n` alternates between the two axes and has no limit direction, while
I.53(a) holds.
"""

import numpy as np

import scfg

LAW = np.array([1.0, 0.0, 0.5, 0.5])


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> B B | "a"\nB -> A | "b"')
