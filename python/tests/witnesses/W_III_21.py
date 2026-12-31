"""W-III.21: the square-root prime chain (III.21, `PricedGrammars.Book.ChapterIII.sqrtPrimeChainWitness_exists_degree_two_pow`).

`X_0 → ε | ε` at shares `(1, 1)`; `X_i → ⟨X_i⟩⟨X_{i−1}⟩ | ⟨X_{i−1}⟩` at shares `(2 − 2/q_i, 2/q_i)`, `q_i` the `i`-th
prime; start `X_n`, unit charge. `Γ̄(X_i) = √q_i·(1 + Γ̄(X_{i−1}))`: the solved charges generate
`ℚ(√q_1, …, √q_n)`, of degree `2^n`, with `n + 1` rules, `2n + 2` productions and shares of `O(n)` bits each.
"""

from fractions import Fraction

import scfg

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def grammar(n: int) -> scfg.Grammar:
    lines = [f"X{i} -> X{i} X{i - 1} | X{i - 1}" for i in range(n, 0, -1)]
    return scfg.Grammar.from_text("\n".join(lines + ['X0 -> "" | ""']))


def shares(n: int) -> dict:
    """The exact rational shares, `{rule: [Fraction, Fraction]}`."""
    out = {"X0": [Fraction(1), Fraction(1)]}
    for i in range(1, n + 1):
        q = PRIMES[i - 1]
        out[f"X{i}"] = [2 - Fraction(2, q), Fraction(2, q)]
    return out


def priced(n: int):
    return grammar(n).price(charge=scfg.UnitCharge(),
                            shares={r: [float(v) for v in row] for r, row in shares(n).items()})
