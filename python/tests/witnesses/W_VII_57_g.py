"""VII.57(g)'s witness (PricedGrammars.Book.ChapterVII.witness_postGraph_best_derivation_yield_not_best_sentence): the
most probable derivation need not print the most probable word.

On `s → ⟨A⟩ | ⟨B⟩ | c`, `A → a`, `B → a` at the unit charge and the share vector `(9/8, 9/8, 3/4)` at `s` (`1` at `A`
and `B`), the pricing output at `s` is `(3/10, 3/10, 2/5)`: the most probable derivation is `s → c`, of probability
`2/5`, and its word `c` has probability `2/5`, while the word `a`, with two parses, has probability `3/5`.
"""

import scfg

SHARES = {"s": [9 / 8, 9 / 8, 3 / 4], "A": [1.0], "B": [1.0]}
ROWS_S = (3 / 10, 3 / 10, 2 / 5)


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> A | B | "c"\nA -> "a"\nB -> "a"')


def priced():
    return grammar().price(charge=scfg.UnitCharge(), shares=SHARES)
