"""II.40(d): the one-rule stay `s → ⟨s⟩ | ε` — not only sibling references (II.40(d), witness).

No production has two references, yet the arithmetic mixture `λP + (1 − λ)Q` of the derivation laws of two distinct
pricing outputs is the law of no proper assignment: under a proper row `(q, 1 − q)` the stay count is geometric,
`P(τ_1)² = P(τ_0)P(τ_2)`, while the mixture has `mix(τ_0)mix(τ_2) − mix(τ_1)² = λ(1 − λ)(1 − q_P)(1 − q_Q)(q_P − q_Q)²
> 0`. The two pricings are read at different share vectors; nothing is edited or installed.
"""

import scfg


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> s | ""')


def pricing_p():
    """Equal shares at the step charge (the equal-share pricing): stay output `1 − 1/√2`."""
    return grammar().price()


def pricing_q():
    """Shares `(3/2, 1/2)` at the unit charge: the stay output `1/2`."""
    return grammar().price(charge=scfg.UnitCharge(), shares={"s": [1.5, 0.5]})
