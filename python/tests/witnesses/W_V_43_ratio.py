"""V.43‴'s ratio witness `S → ⟨S⟩⟨A⟩ | b`, `A → c⟨A⟩ | a` (`witness_V_43`; V.43‴).

At minimum one and width one on `{A}` (switch off), every derivation the forced law charges has forced mass
`q^{−k}` times its base mass, `k` its entries into `A` and `q = P(c⟨A⟩ | A)`; a derivation whose `A`-piece takes
no stay has forced mass `0`; for every `k` the derivation with `k` stays of `S`, each `A`-piece `c a`, is charged;
so the largest density ratio is infinite (`PricedGrammars.Book.ChapterV.witness_forcedDensityGrammar_maxDensityRatio_eq_top`). The base is
any proper, strictly positive, subcritical one; `Q` is the stay probability read here.
"""

import scfg
from scfg.derivation import Derivation

Q = 0.3


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S A | "b"\nA -> "c" A | "a"')


def priced(q: float = Q, s: float = 0.4):
    return grammar().import_probabilities({"S": [s, 1 - s], "A": [q, 1 - q]})


def chain(k: int) -> Derivation:
    """The derivation with `k` stays of `S`, each `A`-piece `c a`: `k` entries into `A`, charged."""
    g = grammar()
    pick = {p.key: p for p in g.productions}
    piece = Derivation(pick[("A", 0)], (Derivation(pick[("A", 1)]),))
    d = Derivation(pick[("S", 1)])
    for _ in range(k):
        d = Derivation(pick[("S", 0)], (d, piece))
    return d
