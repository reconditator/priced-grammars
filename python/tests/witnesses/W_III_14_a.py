"""W-III.14(a): the two-cluster root `Z_K` — no certificate of bounded depth certifies one bit (III.14(a)).

Three rules at the scale `V = 1000·61K`: `Z` with `700` productions `⟨Y₁⟩`, `300` productions `⟨Y₂⟩` and one
exit; `Y₁`, `Y₂` each with `61K` self-references and one exit. Recursive productions carry the unit charge; the
exit charges are set so that `Γ̄ ≡ V` is the exact fixed point at equal shares. The state is
`x = (1 + ξ^rel)·Γ̄`, `ξ^rel = (17/20, 1, 1/2)`, a strict supersolution with `ξ^rel_∞ = 1`, and at `Z` every
depth-`≤ K` test fails by at least `0.011·Γ̄` (III.14(a); the Lean family `famGraph (61(K − 1))`).
"""

import numpy as np

import scfg

RELATIVE_ERROR = (17 / 20, 1.0, 1 / 2)


def two_cluster_root(K: int):
    """`(grammar, charge, Γ̄, x)` of the member `Z_K` (rules in the order `Z, Y1, Y2`)."""
    block = 61 * K
    V = 1000.0 * block
    text = ("Z -> " + " | ".join(["Y1"] * 700 + ["Y2"] * 300 + ['"z"']) + "\n"
            + "Y1 -> " + " | ".join(["Y1"] * block + ['"a"']) + "\n"
            + "Y2 -> " + " | ".join(["Y2"] * block + ['"b"']))
    g = scfg.Grammar.from_text(text)
    inv_root = 1001 / V - 1000 / (V + 1)                 # the escapes' reciprocal charges (Lean invEscRoot,
    inv_block = (block + 1) / V - block / (V + 1)        # invEscBlock): Γ̄ ≡ V solves exactly
    gamma = np.ones(len(g.productions))
    gamma[1000] = 1 / inv_root
    gamma[1001 + block] = 1 / inv_block
    gamma[-1] = 1 / inv_block
    gbar = np.full(3, V)
    x = (1.0 + np.array(RELATIVE_ERROR)) * gbar
    return g, gamma, gbar, x
