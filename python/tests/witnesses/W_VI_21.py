"""VI.21's witness: `A → ⟨A⟩⟨A⟩ | ε` at the unit charge; the achievable range of `Γ̄(A)` over all share
logits is `(1, ∞)`.

`Γ̄ = 2/(m_ε + m_{⟨A⟩⟨A⟩}/(1 + 2Γ̄))`, so the share vector `m_ε = (1 + y)/y²` (`m_{⟨A⟩⟨A⟩} = 2 − m_ε`) prices
to `Γ̄(A) = y` for every `y > 1`, and no share vector prices to `y ≤ 1`.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> A A | ""')


def shares_for(y: float) -> dict:
    """The share vector at which `Γ̄(A) = y` (`y > 1`)."""
    m_eps = (1.0 + y) / (y * y)
    return {"A": [2.0 - m_eps, m_eps]}


def priced(shares=None):
    return grammar().price(charge=scfg.UnitCharge(), shares=shares)
