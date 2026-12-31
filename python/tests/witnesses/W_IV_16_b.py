"""IV.16(b)'s and IV.19(e)'s witness: `A → a | ⟨T⟩⟨A⟩⟨A⟩`, `T → t_1 | … | t_4` (IV.16(b, witness), IV.19(e)).

At the unit charge with the unnormalised shares `m_p = below(p)` (below at the frozen export vector `eff_D`,
`below(⟨T⟩⟨A⟩⟨A⟩) = 4`): `ρ = (9 − √17)/4 > 1` on the cut skeleton, `ρ = 1` exactly on `G`; the Diversity base has
`ρ = (21 − √185)/16`, `Γ̄_D(A) = (11 + √185)/16 ≈ 1.5376`, stay probability `≈ 0.2312`; the priced-in solve at `γ_D` has
`Γ̄(A) = (7 + √369)/16 ≈ 1.6381`, stay probability `≈ 0.1810`.
"""

import scfg
from scfg.families import DiversityCharge


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')


def base():
    return grammar().price(charge=DiversityCharge())
