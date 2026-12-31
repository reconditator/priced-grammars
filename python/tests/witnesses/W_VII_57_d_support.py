"""VII.57(d)'s support witness (PricedGrammars.Book.ChapterVII.witness_postGraph_support_injective_not_identified): on VII.57(c)'s grammar `s → ⟨A⟩ | ⟨B⟩ | c`, `A → a`,
`B → a` at the unit charge, the two gated closed share vectors `(3/2, 0, 3/2)` and `(0, 3/2, 3/2)` at `s` (one at
`A`, `B`) each give a law unambiguous on its support (rows `(1/3, 0, 2/3)` and `(0, 1/3, 2/3)`, `Γ̄(s) = 4/3`),
the same string law (`a` at `1/3`, `c` at `2/3`), and differ at the start rule, which both visit: injectivity on
the support alone does not identify across laws.
"""

import numpy as np

import scfg
from scfg.estimation import install

from . import W_VII_57_c

FIRST = (3 / 2, 0.0, 3 / 2, 1.0, 1.0)  # over the productions s0, s1, s2, A0, B0
SECOND = (0.0, 3 / 2, 3 / 2, 1.0, 1.0)
FIRST_ROWS_S = (1 / 3, 0.0, 2 / 3)
SECOND_ROWS_S = (0.0, 1 / 3, 2 / 3)
EXPECTED_CHARGE_S = 4 / 3
STRING_LAW = {("a",): 1 / 3, ("c",): 2 / 3}


def grammar() -> scfg.Grammar:
    return W_VII_57_c.grammar()


def first():
    """The `Estimate` of `(3/2, 0, 3/2)` at `s`, priced on its support mask (`.priced`)."""
    return install(W_VII_57_c.priced(), np.array(FIRST))


def second():
    """The `Estimate` of `(0, 3/2, 3/2)` at `s`, priced on its support mask (`.priced`)."""
    return install(W_VII_57_c.priced(), np.array(SECOND))
