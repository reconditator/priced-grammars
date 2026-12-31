"""W-II.4: `S → a⟨S⟩ | ε` at the unit charge and shares `(3/2, 1/2)` (II.4, witness).

Pricing output `(1/2, 1/2)`, `Γ̄ = 2`; the size law is `P(|τ| = n) = 2^{−n}` (`n ≥ 1`). Over the `S`-nodes whose
subtree has at least two applications the expected total subtree size is `3`, while the expected count of those nodes
(`1`) times the expected derivation size (`2`) is `2`: the node set of the fringe decomposition must be chosen by
ancestry.
"""

import scfg

SHARES = (3 / 2, 1 / 2)


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> "a" S | ""')


def priced():
    return grammar().price(charge=scfg.UnitCharge(), shares={"S": list(SHARES)})
