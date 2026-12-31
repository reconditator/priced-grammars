"""W-VI.28(e): `R → ⟨A⟩ | ⟨B⟩`, `A → a`, `B → b` at the unit charge, start `R`.

`R` is not lexical (its productions reference different rules), yet at every share vector, on either arm, both
productions of `R` carry the same solved charge through them (`1 + 1` on the full arm, `1` on the cut arm) and the residual
Jacobian has rank zero: the constant-rank hypothesis of VI.28 holds where its kind condition (d) fails.
"""

import numpy as np

import scfg
from scfg.charge import Resolved
from scfg.priced import price


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> A | B\nA -> "a"\nB -> "b"')


def priced(shares=None, cut: bool = False):
    g = grammar()
    return price(g, Resolved(np.ones(len(g.productions)), cut=cut), shares=shares)
