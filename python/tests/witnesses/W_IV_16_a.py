"""IV.16(a)'s witness family "size, not variety" (IV.16(a)): for `L ≥ 1`,
`R → ⟨S1_1⟩ | ⟨S2_1⟩`; `S1_i → ⟨S1_{i+1}⟩`, `S1_L → s` (one derivation);
`S2_i → x⟨S2_{i+1}⟩ | y⟨S2_{i+1}⟩`, `S2_L → s` (`2^{L−1}` derivations).

Both exits have unit-charge solved charge `L` (every derivation has size `L`): the unit charge at equal shares splits
`R` evenly, the Diversity base in the ratio `1 : 2^{L−1}`.
"""

import scfg


def grammar(L: int = 4) -> scfg.Grammar:
    if L < 1:
        raise ValueError("L >= 1")
    lines = ["R -> S1_1 | S2_1"]
    for i in range(1, L):
        lines.append(f"S1_{i} -> S1_{i + 1}")
        lines.append(f'S2_{i} -> "x" S2_{i + 1} | "y" S2_{i + 1}')
    lines.append(f'S1_{L} -> "s"')
    lines.append(f'S2_{L} -> "s"')
    return scfg.Grammar.from_text("\n".join(lines))
