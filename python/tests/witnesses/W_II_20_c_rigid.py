"""II.20(c)'s complement witness: the rigid cyclic component `A → ⟨A⟩ | ε` (II.20(c), complement witness).

Along any priced grammars on it whose stay output tends to `1` (charges and shares varying), `𝒫_k(β) = β ln P_k(stay)`
is affine: `r_k = −ln P_k(stay) → 0` while `h_{−,k} = 0` and `β*_k = 0` at every `k` (II.16(b)): the uniform bound of
II.20(c) cannot be dropped entirely. Each law enters by the chart at the charge given.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> A | ""')


def priced(stay: float, charge=None):
    return grammar().import_probabilities({"A": [stay, 1 - stay]}, charge=charge)
