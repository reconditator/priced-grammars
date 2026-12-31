"""II.37(f)'s illustration: `A → a⟨A⟩ | ⟨B⟩ | e`, `B → b⟨B⟩ | ⟨A⟩ | e`, from `A`.

The zero and the value `ln 20` at `r = 1/2` are proved (II.37(f)); the tie of two laws at `r* = 0.73426…` is numerical and not claimed.

At the whole-grammar radius target `r = 1/2` the law of greatest entropy is `A: (1/2, 2/5, 1/10)`,
`B: (1/2, 0, 1/2)`, entropy `ln 20`: the back-production `B → ⟨A⟩` is dropped, so the maximiser is the pricing of
the masked grammar. At `r = 0` every reachable cycle loses a production (II.37(f)-not-positive).
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        A -> "a" A | B | "e"
        B -> "b" B | A | "e"
    ''')
