"""VII.56(b), witness N: `s → ⟨A⟩⟨A⟩ | b`, `A → a` at `P = (1/2, 1/2; 1)` with the weighting "mark one child".

States `Bool` (`True` marked), start weight the point mass at `True`; at `s → ⟨A⟩⟨A⟩` weight `1` when exactly one
child is marked, `0` otherwise; weight `1` at every other production. The derivation through `⟨A⟩⟨A⟩` has two runs,
`(True, False)` and `(False, True)`, so `W = 2` there and `W = 1` on `b`; `Z = 3/2`; the image gives the two
derivations the masses `2/3` and `1/3`: two runs on one derivation add.
"""

import scfg
from scfg.structure import Weighting

LAW = (0.5, 0.5, 1.0)


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> A A | "b"\nA -> "a"')


def priced():
    return grammar().import_probabilities(list(LAW))


def weight(q, p, c) -> float:
    if p.rule == "s" and p.index == 0:
        return 1.0 if sum(bool(x) for x in c) == 1 else 0.0
    return 1.0


def weighting() -> Weighting:
    return Weighting((False, True), lambda q: 1.0 if q else 0.0, weight, name="witness N")
