"""W-V.36: V.22's grammar at the tie `a = b` with start row `(π_A, π_B)` (V.36: the heavy mass, linear cost below
the threshold, the sharp threshold at the exact measure, its absence at the collision measure).

`S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b_1⟨B⟩ | b_2⟨B⟩ | e_1 | e_2 | e_3`, at the base whose rows are `(π_A, 1 − π_A)` at
`S`, `(a, 1 − a)` at `A` and `(a/2, a/2, (1 − a)/3 ×3)` at `B` (V.22's form with `b = a`), entered by the chart
(`import_probabilities`). At every size `n ≥ 2` (the start node counts) `A`'s one derivation carries
`π_A a^{n−2}(1 − a)` and the `3·2^{n−2}` derivations through `B` carry `(1 − π_A) a^{n−2}(1 − a)` in all, each the same
mass: two blocks per size, `A`'s the share `π_A` of the size.
"""

import scfg

PI_A, A = 0.3, 0.5


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('''
        S -> A | B
        A -> A | ""
        B -> "b1" B | "b2" B | "e1" | "e2" | "e3"
    ''')


def priced(pi_a: float = PI_A, a: float = A):
    rows = {"S": [pi_a, 1 - pi_a], "A": [a, 1 - a], "B": [a / 2, a / 2] + [(1 - a) / 3] * 3}
    return grammar().import_probabilities(rows)


def a_size_stratum(n: int, pi_a: float = PI_A, a: float = A) -> float:
    """`A`'s derivation of size `n`: `π_A a^{n−2}(1 − a)` (`n ≥ 2`)."""
    return pi_a * a ** (n - 2) * (1 - a) if n >= 2 else 0.0


def b_size_stratum(n: int, pi_a: float = PI_A, a: float = A) -> float:
    """The derivations through `B` of size `n`, in all: `(1 − π_A) a^{n−2}(1 − a)` (`n ≥ 2`)."""
    return (1 - pi_a) * a ** (n - 2) * (1 - a) if n >= 2 else 0.0


def b_count(n: int) -> int:
    """How many derivations through `B` have size `n`: `3·2^{n−2}`."""
    return 3 * 2 ** (n - 2) if n >= 2 else 0
