"""IV.22(c)'s first witness: `R → ⟨A⟩ | ⟨B⟩`, `A → a | a′`, `B → b` (IV.22(c, equal sizes)).

Every derivation from `R` has size `2`; the totals are `T(⟨A⟩) = 4`, `T(⟨B⟩) = 2`; the Diversity base puts `2/3` on
`⟨A⟩`, the unit charge's equal-share pricing `1/2`: the accountings disagree.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> A | B\nA -> "a" | "a2"\nB -> "b"')
