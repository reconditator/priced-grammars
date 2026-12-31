"""W-V.24′: `A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` at both stay outputs `3/5` (`witness_V_24_prime`; V.24′).

Two rigid cyclic components in series, both turning at the rate `ln(3/5)`: the order-one gap is zero, and size `n`
has exactly `n − 1` derivations, each of mass `(3/5)^{n−2}(2/5)²` (`PricedGrammars.Book.ChapterV.witness_rigidSeriesGrammar_orderOneGap_eq_zero`;
the size counts the start node). No derivation is heavy. At equal stays, as here, the
stage laws' expected size at the checkpoints is proved to be of order `√N`
(`PricedGrammars.Book.ChapterV.witness_rigidSeriesGrammar_size_floor`,
`PricedGrammars.Book.ChapterV.witness_rigidSeriesGrammar_size_upper_tie`).
"""

import scfg

STAY = 0.6


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> "x" A | B\nB -> "x" B | "e"')


def priced():
    return grammar().import_probabilities({("A", 0): STAY, ("A", 1): 1 - STAY, ("B", 0): STAY, ("B", 1): 1 - STAY})
