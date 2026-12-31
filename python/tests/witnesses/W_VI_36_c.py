"""VI.36(c)'s witness (the wall; share zero is not probability zero): `S → ⟨S⟩⟨S⟩ | a` at the unit charge.

The closed share vector `(2, 0)` has support `{⟨S⟩⟨S⟩}`, which is not productive on the whole skeleton
(I.24(c)). Along share vectors `(2 − ε, ε)`, `ε → 0`, the solved charge of `S` diverges (VI.36(a); here
`ε Γ̄(S) → 1`) and the rows converge to `(1/2, 1/2)`: the vanished production `a` keeps probability `1/2`.
That limit table is proper and critical, `ρ(M_Q) = 2 · 1/2 = 1`, so it is the pricing output of no share
vector (VI.36(b)). Lean: `PricedGrammars.Book.ChapterVI.witness_doubleStayExitGraph_critical_limit` (the skeleton is
`PricedGrammars.DiversityDivergence.doubleStayExitGraph`, the closed vector `doubleStayShares 0`).
"""

import numpy as np

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S S | "a"')


def face() -> np.ndarray:
    """The closed share vector `(2, 0)`: its support `{⟨S⟩⟨S⟩}` cannot finish."""
    return np.array([2.0, 0.0])


def shares(eps: float) -> np.ndarray:
    """The interior share vector `(2 − ε, ε)`, converging to `face()` as `ε → 0`."""
    return np.array([2.0 - eps, eps])


def priced(eps: float):
    return grammar().price(charge=scfg.UnitCharge(), shares=shares(eps))


LIMIT_ROWS = np.array([0.5, 0.5])  # (P(⟨S⟩⟨S⟩|S), P(a|S)) in the limit: the critical table
