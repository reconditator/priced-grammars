"""W-I.51(b): `S → ⟨S⟩⟨S⟩ | ε` at `(1/2, 1/2)` — irreducible and critical but PERIODIC (I.51(b), the hypothesis
"aperiodic"): every derivation has an odd number of nodes, so `Q(|τ| = n) = 0` at every even `n` and the size law
`c n^{−3/2}` holds along the odd sizes only (there with the constant doubled).
"""

import numpy as np

import scfg

LAW = np.array([0.5, 0.5])


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text("S -> S S | ε")
