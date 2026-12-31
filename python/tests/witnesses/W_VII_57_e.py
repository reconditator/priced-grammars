"""VII.57(e)'s witness (PricedGrammars.Book.ChapterVII.witness_cycleGraph_parseCount_eq_top): `s → ⟨s⟩ | a`. The word `a` has infinitely many parses, `s` lies on a
yield-neutral cycle (the step `s → ⟨s⟩` spells nothing besides its reference), and the forest grammar of `a` has no
acyclic reach.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> s | "a"')


def priced():
    return grammar().price(charge=scfg.UnitCharge())
