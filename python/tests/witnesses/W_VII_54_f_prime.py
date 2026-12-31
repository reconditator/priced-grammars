"""VII.54(f)′'s witness (PricedGrammars.Book.ChapterVII.witness_yieldGraph_letter_tempered): the tempered law and the best parse at the sentence `a`.

On VII.25(e)'s grammar `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a`, at equal shares and the unit charge, the sentence `a`
has two parses, `s → ⟨U⟩ → a` at mass `1/2` and `s → ⟨T⟩ → a` at mass `1/4`. At `θ = 2` their powered mass is
`1/4 + 1/16 = 5/16`, so the tempered law gives them `4/5` and `1/5` (the posterior gave `2/3` and `1/3`); the best
parse is the `1/2` one.
"""

import scfg

SENTENCE = ("a",)
THETA = 2.0
MASSES = {"U": 1 / 2, "T": 1 / 4}  # the parse through `s → ⟨U⟩` and the one through `s → ⟨T⟩`
POWERED_MASS = 5 / 16
TEMPERED = {"U": 4 / 5, "T": 1 / 5}
POSTERIOR = {"U": 2 / 3, "T": 1 / 3}
BEST = "U"


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> T | U\nT -> "a" | "b"\nU -> "a"')


def priced():
    """Equal shares at the unit charge."""
    return grammar().price(charge=scfg.UnitCharge())
