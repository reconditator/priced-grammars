"""I.12(c)'s second witness: `R → ε | ⟨R⟩⟨R⟩` at the unnormalised shares `m = (1, 4)`, `γ ≡ 1`
(I.12(c), `PricedGrammars.Book.ChapterI.witness_overweight_not_isSubcriticalLaw`).

`Σ_p m_p = 5 > 2 = n_R`. The fixed point solves `2x² + x − 2 = 0`, `Γ̄ = (√17 − 1)/4 ≈ 0.7808`, and the output
`P = m_p Γ̄/(n_R Γ̄(p))` has mean offspring `4Γ̄/(1 + 2Γ̄) ≈ 1.219 > 1`: a supercritical output at positive shares.
Unnormalised shares are no share vector, so they reach only the hand-built system (`solve.global_system`).
"""

import numpy as np

import scfg
from scfg import solve

SHARES = (1.0, 4.0)


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> "" | R R')


def system(shares=SHARES) -> solve.System:
    """The fixed-point system at the unit charge and the given (unnormalised) shares."""
    return solve.global_system(grammar(), np.ones(2), np.asarray(shares, dtype=float))
