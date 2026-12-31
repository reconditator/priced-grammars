"""VII.57(d)'s witness (PricedGrammars.Book.ChapterVII.witness_idGraph_ambiguous_identified): `s → ⟨U⟩⟨V⟩ | ⟨U⟩m | m⟨V⟩`, `U → x | xy`, `V → yz | z`.

The word `xyz` has two parses (the grammar is ambiguous), yet at every admissible charge, on either arm, two
share vectors giving the same string law are equal: `P(xm)`, `P(xym)`, `P(myz)`, `P(mz)` recover the rows of `s`,
`U`, `V`, and the rows with the charge fix the shares.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> U V | U "m" | "m" V\nU -> "x" | "x" "y"\nV -> "y" "z" | "z"')


def priced():
    return grammar().price(charge=scfg.UnitCharge())
