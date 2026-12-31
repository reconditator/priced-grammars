"""Exact-size tables (a package of five modules): the size strata of a grammar, at orders 0, 1 and 2, and their sums.

The *size* `|τ|` of a derivation is its number of production applications (I.D18). The size stratum of rule
`R` at size `n` and order `β` is `S^R_n(β) := Σ_{τ∈Der(R), |τ|=n} P(τ)^β` (II.D8) — the size strata are
the coefficients `[zⁿ]` of the size series `Σ_τ P(τ)^β z^{|τ|}` — given by the recursion (II.24)

    S^R_n(β) = Σ_{p∈R} P(p|R)^β · Σ_{n_1+…+n_k = n−1} Π_i S^{S_i}_{n_i}(β),

over the references `S_1, …, S_k` of `p` with multiplicity, `S^R_1(β) = Σ_{p terminal} P(p|R)^β`.
Every production adds one node, so size `n` reads sizes below `n` only: the tables are filled
size by size, every rule at once, and a suffix product of the children's series per production
turns the inner sum into one convolution coefficient. The same recursion with another coefficient
per production gives every table here:
- order 0, coefficient `1`: the counting sequence `|Der_n(R)|`, the number of derivations (the counting
  sequence of the grammar's derivations by size; exact integers on
  demand, `counting_sequence` and the exact mode of `SizeStrata`; the sweep reads `ln |Der_n(R)|`);
- order 1, coefficient `P(p|R)`: the size law `p^R_n = P_R(|τ| = n)`;
- order 2, coefficient `P(p|R)²`: the collision size strata `S^R_n(2)`;
- a cross table, coefficient `P_a(p|R) P_b(p|R)`: `Σ_{|τ|=n} P_a(τ) P_b(τ)` for two laws on one skeleton.

The float tables are kept as logarithms and filled vectorised over every (production, child) pair
at once — one `logaddexp` reduction per size over a `pairs × n` array — so a grammar of
thousands of rules fills a horizon of a few hundred sizes in seconds and a mass of `e^{-10000}`
keeps its digits. The *sum* of a table over every size is the least fixed point of its
generating system, `y_R = Σ_{p∈R} a_p Π_S y_S^{c_p(S)}` (I.D18, II.11(a)), from the one engine
(`systems.log_least_solution`, in logs, component by component). The *tail* of a table beyond the
horizon `H` is bounded by a size tilt (I.D18): for `y > 1` below the tilt's radius of convergence,
`Σ_{n>H} T_n ≤ y^{−H} Σ_n T_n y^n = y^{−H} Z(y)`; or read as the difference from the table's total
(`1` at order one, `Y_2` at order two), raised by a `1e-13` margin of the total where a stopping test reads
it (`Tail`; a margin checked against the floats, not an a-priori bound); a
tail from `n ≤ H` is the tabulated sum `Σ_{m=n}^{H} T_m` plus the smaller of the two.

| module | contents |
|---|---|
| `size_strata` | `SizeStrata` (the recursion in the exact, log and min-plus semirings), `counting_sequence` |
| `sums` | `log_least_fixed_point`, `least_fixed_point`, `largest_sizes`, `longest_per_rule`, `CRITICAL_SLACK` |
| `tail` | `Tail` (the tilt bound and the difference form), `ROUNDING`, `PLAIN_ROUNDING` |
| `tables` | `SizeTables`: the counting sequence, the size law and the collision size strata of a law; the heavy mass (V.D19) |
| `blocks` | `BlockTables`: the size strata split into blocks of equal mass, exact counts per block |

## Implements
II.47 (the size tables at orders 0 and 1), II.24 (the recursion), II.D8 (size strata), the order-two
size strata and `Y_2` that V.31 reads, the least-fixed-point sums of I.D18 / II.11(a); V.D19's heavy mass
(`SizeTables.heavy_mass`, V.24(h), V.36) and the size strata in blocks of equal mass (`BlockTables`).

## Scope
Counts are exact Python integers only in `counting_sequence` and `SizeStrata(exact=True)` (the enumeration's
tables); the sweep's `SizeTables` hold `ln |Der_n(R)|` as floats. Masses are logarithms (float64), so
a size stratum of `e^{-10000}` is represented, and the float views `mass`, `mass2` underflow to zero
below `1e-308`. The tilt parameter `y` of the tail bound is the largest of `16, 8, 4, 2, 1.5, …,
1 + 2^{-10}` at which the tilted system solves (a binary search over that ladder, about four solves
per table); when none does only the difference form remains. The least-solution engine's
finite/infinite verdicts are certified under outward rounding (`systems.py`; see `sums.py`).
"""

from .blocks import BlockTables
from .size_strata import SizeStrata, counting_sequence
from .sums import (
    CRITICAL_SLACK,
    largest_sizes,
    least_fixed_point,
    log_least_fixed_point,
    longest_per_rule,
)
from .tables import SizeTables
from .tail import PLAIN_ROUNDING, ROUNDING, Tail

__all__ = [
    "SizeStrata", "counting_sequence", "CRITICAL_SLACK", "least_fixed_point", "log_least_fixed_point", "largest_sizes",
    "longest_per_rule", "PLAIN_ROUNDING", "ROUNDING", "Tail", "SizeTables",
    "BlockTables",
]
