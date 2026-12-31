"""W-V.43′: `X → ⟨X⟩⟨Y⟩ | ⟨Y⟩` at `(3/10, 7/10)`, `Y → ⟨X⟩ | e` at `(1/2, 1/2)` (V.43 W2; V.43(e) lower bound).

One cyclic component `{X, Y}` entered once (the entry bound `K = 1`), base exponent `0.9692…`: forcing it never
lowers the exponent (V.43(e), `PricedGrammars.Book.ChapterV.lawCriticalOrder_derivationMeasure_le_forcedLaw`) and, at a large minimum, raises it.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('X -> X Y | Y\nY -> X | "e"')


def priced():
    return grammar().import_probabilities({"X": [0.3, 0.7], "Y": [0.5, 0.5]})
