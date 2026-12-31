"""IV.15(c)'s witness: `R → ⟨S⟩ | t`, `S → s` (IV.15(c, witness)).

The outside multiplicity `ext` is `1` at `⟨S⟩` and `0` at `t`, so multiplying every export by `c ≠ 1` multiplies the
charge of `⟨S⟩` by `c^{−1}` and leaves `t` alone: no common factor on the row of `R`, exports are not a gauge.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> S | "t"\nS -> "s"')
