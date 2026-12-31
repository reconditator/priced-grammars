"""VII.57(f)'s second witness (PricedGrammars.Book.ChapterVII.witness_yieldGraph_string_partial_identification): `s → ⟨B⟩ | ⟨A⟩`, `B → a | b`, `A → a` (the statement's `T` is `B`,
its `U` is `A`; `s → ⟨B⟩` is production 0 of `s`). The string law fixes `P(b) = P(s → ⟨B⟩)·P(B → b)` (the drawn
rows) and nothing else: two share vectors give the same string law iff they give the same product.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> B | A\nB -> "a" | "b"\nA -> "a"')
