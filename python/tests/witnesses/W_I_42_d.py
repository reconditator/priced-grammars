"""W-I.42(d): `s → a`, `B → ⟨B⟩⟨B⟩ | b` at `Q(B → ⟨B⟩⟨B⟩) = 0.6` (I.42(d), every rule reached is needed;
`PricedGrammars.Book.ChapterI.witness_unreachedRuleGrammar_extinctionVector_realRadius`).

The package preconditions every grammar it builds (rules the start does not reach are pruned, I.D2), so the
skeleton is carried in the form I.42(f) reads: `s → a | ⟨B⟩` with `Q(s → ⟨B⟩) = 0`, which leaves `B` unreached on
the law's support. `q_s = 1`, `q_B = 2/3`, and `ρ(M_Q) = 1.2` on every rule, carried by the unreached `B`.
"""

import numpy as np

import scfg

LAW = np.array([1.0, 0.0, 0.6, 0.4])  # s → a, s → ⟨B⟩, B → ⟨B⟩⟨B⟩, B → b


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> "a" | B\nB -> B B | "b"')
