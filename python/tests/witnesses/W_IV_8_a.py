"""IV.8(a)'s witness: `R → e | ⟨T⟩⟨R⟩^k`, `T → t_1 | … | t_j` (IV.8(a)).

The exit `e` has `below = 1`; the stay references `R` itself `k ≥ 2` times and has `below = eff(T) = j = B`. A proper
row with stay/exit ratio `B` has `M(R,R) = kB/(B + 1) ≥ 1`, so no pricing output has that ratio: at `k = 2`, `B = 4`
the ratio-priced row would have `M(R,R) = 8/5`. At the defaults this is IV.16(b)'s grammar (`W_IV_16_b`).
"""

import scfg


def grammar(k: int = 2, j: int = 4) -> scfg.Grammar:
    stay = " ".join(["T"] + ["R"] * k)
    terms = " | ".join(f'"t{i}"' for i in range(1, j + 1))
    return scfg.Grammar.from_text(f'R -> "e" | {stay}\nT -> {terms}')
