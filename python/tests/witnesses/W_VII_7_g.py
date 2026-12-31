"""VII.7(g)'s witness (PricedGrammars.Book.ChapterVII.witness_shortcutGrammar_diversityFrozen_lift): the accumulated charge is not the charge.

`R → c | ⟨S⟩`, `S → s_1 | s_2` under the Diversity family: `γ_D = 1/2` on `R → ⟨S⟩` and `1` elsewhere. Lifting the
block `{R → ⟨S⟩, S → s_1}` adds `R → s_1`, charged `1` on the re-based lifted skeleton (it commits variety one, like
`R → c`) and priced like `R → c` at equal shares; at the expansion-neutral emphasis (VII.D3(c)) its charge would be
the node sum `3/2`, and the two exits `R → c`, `R → s_1` priced `3/2 : 1`.
"""

import math

import scfg
from scfg.families import DiversityCharge
from scfg.structure import Block, Equal, Lift

LIFTED_CHARGE = 1.0
NODE_SUM = 1.5
NEUTRAL_EMPHASIS = math.log(1.5)
EXIT_RATIO = 1.5  # P(R → c) : P(R → s_1) at the expansion-neutral emphasis, equal shares


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> "c" | S\nS -> "s1" | "s2"')


def priced():
    return grammar().price(charge=DiversityCharge())


def block() -> Block:
    return Block(("R", 1), {0: Block(("S", 0))})


def lift():
    """The lift of the block, at equal shares."""
    return Lift(block()).apply(priced(), Equal())
