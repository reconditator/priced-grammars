"""W-II.60(a): `R → ⟨R⟩ | a` at the charges `(1, 5)` (the stay `1`, the exit `5`): every `y(R) ∈ [1, 5]` solves the
minimax system `y(R) = min_p max(γ(p), max_{S∈dest(p)} y(S))`, and `bt(R) = 5` (every derivation ends with the exit), so
the bottleneck charge is the greatest solution and the least can be smaller
(`PricedGrammars.Book.ChapterII.witness_loopExit_fixedPoint_lt_bottleneckCharge`; the skeleton `loopExit`, the charge
`loopExitCharge`).
"""

import scfg

CHARGE = [1.0, 5.0]  # production order: (R, 0) the stay R → ⟨R⟩, (R, 1) the exit R → a
BOTTLENECK = 5.0
LEAST, GREATEST = 1.0, 5.0  # the solutions are exactly the y(R) ∈ [1, 5]


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('R -> R | "a"')
