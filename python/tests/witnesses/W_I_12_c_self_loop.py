"""I.12(c)'s first witness: `R → ⟨R⟩` at the unnormalised share `m = 2` (I.12(c), `PricedGrammars.Book.ChapterI.witness_selfLoop_tendsto_chargedIter_not_productive`).

The skeleton is not productive, so it is no grammar the gate admits: the witness is the hand-built fixed-point system
`Φ(x) = 1/(2/(γ + x)) = (γ + x)/2`, a contraction whose fixed point is `γ`. Normalisation violated (`Σ_p m_p = 2 > 1`),
every fair iteration from `0` converges.
"""

import numpy as np

from scfg import solve


def system(gamma: float = 1.0) -> solve.System:
    """The one-rule, one-production system: `C = [[1]]`, shares `(2)`, `n_R = 1`."""
    return solve.System(np.array([gamma]), np.array([[1.0]]), np.array([2.0]), np.array([1.0]), np.array([0]))
