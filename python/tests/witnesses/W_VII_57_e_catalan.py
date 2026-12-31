"""VII.57(e)'s second witness: finitely many parses of every word do not bound their mean
(PricedGrammars.Book.ChapterVII.witness_spanFormGrammar_catalan_parseCount,
PricedGrammars.Book.ChapterVII.witness_spanFormGrammar_tsum_shareLaw_mul_parseCount,
PricedGrammars.Book.ChapterVII.witness_spanFormGrammar_catalan_parseCount_finite_mean).

On `S → ⟨S⟩⟨S⟩ | a` at the unit charge the word of `k + 1` tokens has the `k`-th Catalan number of parses and every
other word none; the expected number of parses of the word of a drawn derivation is `Σ_k C_k² P(⟨S⟩⟨S⟩)^k P(a)^{k+1}`.
At the share vector `(5/4, 3/4)` the pricing output is `(1/4, 3/4)` and that mean is infinite (its terms grow like
`3^k`, `16·(1/4)·(3/4) = 3`); at `(29/100, 171/100)` the output is `(1/20, 19/20)` and the mean is finite
(`16·(1/20)·(19/20) = 0.76`). The mean is finite exactly when the share of `⟨S⟩⟨S⟩` is at most `(5 − 2√3)/4 ≈ 0.384`
(PricedGrammars.Book.ChapterVII.witness_spanFormGrammar_mean_parseCount_ne_top_iff).
"""

import scfg

INFINITE_SHARES = (5 / 4, 3 / 4)
INFINITE_ROWS = (1 / 4, 3 / 4)
FINITE_SHARES = (29 / 100, 171 / 100)
FINITE_ROWS = (1 / 20, 19 / 20)


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S S | "a"')


def priced(shares):
    return grammar().price(charge=scfg.UnitCharge(), shares={"S": list(shares)})
