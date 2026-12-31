"""V.22's grammar `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃` (`witness_V_22`; V.22, V.24(c), (i)).

The skeleton is W-II.20's (`witnesses.W_II_20`); here it is read at the named bases: the unit base (`a = 1 − 1/√2 > b`)
and the Diversity base (IV.D5), whose rows at `A` and `B` are the unit base's (V.24(i), the Diversity witness).
"""

import scfg
from scfg.bases import DiversityBase

from . import W_II_20


def grammar() -> scfg.Grammar:
    return W_II_20.grammar()


def unit_base():
    return grammar().unit_base()


def diversity_base():
    return DiversityBase().build(grammar())
