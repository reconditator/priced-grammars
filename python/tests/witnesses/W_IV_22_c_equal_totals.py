"""IV.22(c)'s second witness: `R → ⟨A⟩ | ⟨B⟩`, `A → ⟨C⟩`, `C → ⟨D⟩`, `D → d`, `B → b | b′`
(IV.22(c, equal totals)).

Derivations through `⟨A⟩` have size `4`, through `⟨B⟩` size `2`; the totals are `4` and `4`; both accountings put
`1/3` on `⟨A⟩`: they agree.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> A | B\nA -> C\nC -> D\nD -> "d"\nB -> "b" | "b2"')
