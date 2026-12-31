"""VII.57(f)'s first witness (PricedGrammars.Book.ChapterVII.witness_divGraph_strings_not_identifiable; VI.9(f)'s): `s → a | a`, two productions with one body. Every
derivation yields `a`; at every positive charge every share vector gives `a` probability one, so every two share
vectors give every word the same probability, while distinct share vectors give distinct derivation laws.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> "a" | "a"')
