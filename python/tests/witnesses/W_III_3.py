"""W-III.3: the hub — `R` with `k` self-references `⟨R⟩` and one terminal production, at the unit charge and equal
shares (III.6(e)).

`Φ(0) = 1`, `Γ̄ = √(k + 1)`, so the rate constant `υ_min = γ_min/Γ̄_max = 1/√(k + 1)` is attained and `Γ̄_max/γ_min`
is arbitrarily large.
"""

import scfg


def grammar(k: int) -> scfg.Grammar:
    return scfg.Grammar.from_text("R -> " + " | ".join(["R"] * k + ['"t"']))


def priced(k: int):
    return grammar(k).price(charge=scfg.UnitCharge())
