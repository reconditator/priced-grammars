"""W-VI.15(d): a share vector drawn, then a derivation — the expected size need not be finite.

On `S → ⟨S⟩⟨S⟩ | ε` at the unit charge, on either arm, the share vector `(u, 2 − u)` (`u` on `⟨S⟩⟨S⟩`, `0 < u < 2`)
prices a law whose expected size from `S` is `Γ̄(S) = (1 + √(9 − 4u))/(2(2 − u))`, finite and at least `1/(2 − u)`
(`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_chargedLfp_branchShares`). For a law on `u` at least `c` times the
length measure on `(a, 2)`, the two-stage law (draw `u`, then a derivation from the pricing of `(u, 2 − u)`) has infinite
expected size (`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_lintegral_nodeCount_bind_eq_top`); the uniform law on
`(0, 2)` is among them, and its two-stage law is the law of a derivation drawn from the pricing of no share vector at
any charge (`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_not_hasFiniteMeanSize_bind`,
`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_uniformSegmentLaw_bind_ne_shareLaw`). By hand: the fixed point of
`Γ̄ = 2/(u/(1 + 2Γ̄) + (2 − u))` is the positive root of `2(2 − u)Γ̄² − Γ̄ − 1 = 0`; near `u = 2` it is `1/(2 − u) + O(1)`,
so `∫_0^{2−δ} Γ̄(u) du/2 = (1/2) ln(1/δ) + O(1)`.
"""

import math

import scfg

TEXT = "S -> S S | ε"


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text(TEXT)


def expected_size(u: float) -> float:
    """`Γ̄(S) = (1 + √(9 − 4u))/(2(2 − u))` at the shares `(u, 2 − u)` and the unit charge."""
    return (1 + math.sqrt(9 - 4 * u)) / (2 * (2 - u))
