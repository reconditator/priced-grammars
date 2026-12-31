"""VII.3(c)'s witness, read by VII.28(b) (PricedGrammars.Book.ChapterVII.diversity_local_emphasis_eq_zero): the emphasis can be nonzero strictly above an
altered component.

`s → ⟨T⟩ | c`, `T → ⟨R⟩ | b`, `R → a | a′` under the Diversity family; annotating `R` by two values raises
`eff_D(T)` from 3 to 5, so the charge `1/eff_D(T)` of `s → ⟨T⟩` moves from `1/3` to `1/5`: the emphasis of the
change at that pair is `ln(3/5)`, although `s` lies above the altered component `{R}`.
"""

import math

import scfg
from scfg.families import DiversityCharge
from scfg.structure import Annotate

EMPHASIS = math.log(3 / 5)
EXPORT_BEFORE, EXPORT_AFTER = 3.0, 5.0


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> T | "c"\nT -> R | "b"\nR -> "a" | "a2"')


def priced():
    """The Diversity base (equal shares at the Diversity charge)."""
    return grammar().price(charge=DiversityCharge())


def change():
    """The annotation of `R` by two values, at equal shares."""
    return Annotate({"R": 2}).apply(priced(), scfg.structure.Equal())
