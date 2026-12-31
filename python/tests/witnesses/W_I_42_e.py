"""W-I.42(e): `S → ⟨S⟩ | a` at `(1, 0)`: the tree system at `Q` has a FINAL component (I.D26; I.42(e), the
hypothesis "no final component";
`PricedGrammars.Book.ChapterI.witness_linearStay_mass_eq_zero`; I.52(a)'s "a linear critical component keeps `q < 1`").

Every `S`-node has exactly one child in `{S}`: `ρ(M_Q) = 1`, yet the least solution is `q_S = 0`, not `1`. The
support `{S → ⟨S⟩}` is not productive, so I.42(a)–(b) do not apply to it either.
"""

import numpy as np

import scfg

LAW = np.array([1.0, 0.0])


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S | "a"')
