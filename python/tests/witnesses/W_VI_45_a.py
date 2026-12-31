"""W-VI.45(a): convexity depends on the coordinate.

(i) `A → ⟨A⟩⟨B⟩ | ⟨B⟩ | a`, `B → ⟨A⟩ | b` at the unit charge, share vectors `A (0.2, 2.7, 0.1), B (0.1, 1.9)` and
`A (1.8, 0.1, 1.1), B (1.9, 0.1)`: `Γ̄(A) ≈ 2.0323` and `≈ 2.0957` at the ends, `≈ 2.1949` at the share midpoint
(`PricedGrammars.Book.ChapterVI.witness_wallTwoTablesGrammar_chargedLfp_not_quasiconvex`; the book's decimals).
(ii) VI.15(c)'s grammar `R1 → ⟨R2⟩⟨R2⟩ | ε`, `R2 → ⟨R1⟩⟨R1⟩ | ε` at the unit charge, `m = (1.98, 0.02; 1.68, 0.32)` and its
mirror: radius `√0.72` at both ends, `(15 − √42)/10` at the midpoint
(`PricedGrammars.Book.ChapterVI.witness_shareMixingGrammar_radius_not_quasiconvex`).
(iii) `s → ⟨s⟩ | e` at the unit charge, the laws of stay `1/5` and `4/5` (shares `(18/25, 32/25)`, `(48/25, 2/25)`): the
share midpoint has stay `1 − √0.34`, the geometric mixture of order `1/2` stay `2/5`, the midpoint of the expected uses
stay `17/25` (`PricedGrammars.Book.ChapterVI.witness_chainTruncationGrammar_three_segments`). By hand: `Γ̄ = 1/(1 − q)`,
shares `(2q(2 − q), 2(1 − q)²)`; a derivation's law is `q^k (1 − q)`, so the geometric mixture has stay `√(q₁q₂)`; the
expected uses are `(q/(1 − q), 1)`.
"""

import math

import scfg

TWO_RULES = 'A -> A B | B | "a"\nB -> A | "b"'
FIRST = {"A": [0.2, 2.7, 0.1], "B": [0.1, 1.9]}
SECOND = {"A": [1.8, 0.1, 1.1], "B": [1.9, 0.1]}
DECIMALS = (2.0323, 2.0957, 2.1949)  # Γ̄(A) at FIRST, SECOND, the midpoint (to four places)

MIXING = 'R1 -> R2 R2 | ε\nR2 -> R1 R1 | ε'
MIXING_A = {"R1": [1.98, 0.02], "R2": [1.68, 0.32]}
MIXING_B = {"R1": [1.68, 0.32], "R2": [1.98, 0.02]}
END_RADIUS = math.sqrt(0.72)
MID_RADIUS = (15 - math.sqrt(42)) / 10

STAY = 's -> s | "e"'
STAYS = (1 / 5, 4 / 5)
SHARES = ((18 / 25, 32 / 25), (48 / 25, 2 / 25))
SHARE_MIDPOINT_STAY = 1 - math.sqrt(0.34)
GEOMETRIC_STAY = 2 / 5
USES_MIDPOINT_STAY = 17 / 25


def grammar(text: str) -> scfg.Grammar:
    return scfg.Grammar.from_text(text)


def stay_shares(q: float) -> tuple[float, float]:
    """The shares of the law of stay `q` on `s → ⟨s⟩ | e` at the unit charge."""
    return 2 * q * (2 - q), 2 * (1 - q) ** 2
