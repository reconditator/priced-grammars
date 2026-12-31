"""VI.35-SN1: `s → ⟨A⟩`, `A → ⟨A⟩ | a`, with `A` copied whole by its occurrences into `A₀ → ⟨A₁⟩ | a` (the
occurrence in `s`) and `A₁ → ⟨A₁⟩ | a`.

On the full arm the copies carrying the same share row agree; on the cut arm they do not: `A₀`'s reference to
`A₁` leaves its component and is cut, `A₁`'s to itself is kept, so the rows are `∝ (m_p/γ_p, m_a/γ_a)` at `A₀`
and `∝ (m_p/(γ_p + Γ̄), m_a/γ_a)` at `A₁`, `Γ̄` the cut pricing's solved charge at `A₁`.
"""

import numpy as np

import scfg
from scfg.charge import Resolved
from scfg.priced import price

CHARGE = np.array([1.0, 2.0, 0.5])  # γ(s → A), γ(A → A), γ(A → a): a positive charge of G
SHARES = {"s": [1.0], "A": [1.3, 0.7]}


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> A\nA -> A | "a"')


def priced(cut: bool, charge=CHARGE, shares=SHARES):
    return price(grammar(), Resolved(np.asarray(charge, dtype=float), cut=cut), shares=shares)
