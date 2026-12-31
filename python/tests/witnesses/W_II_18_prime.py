"""W-II.18′: the one rule `A → a⟨A⟩ | b⟨A⟩ | e` at the unit charge and shares `(9/8, 9/8, 3/4)`.

`Γ̄ = 2`, outputs `(1/4, 1/4, 1/2)`: a derivation with `j` stays has probability `½·4^{−j}` and there are
`2^j` of them, so `β* = 1/2`. Read with bodies (II.54, witness): when both stays yield the same word
`a⟨A⟩` (`same_word=True`), the yield of a derivation with `j` stays is `a^j e`, its fibre has `2^j`
derivations of mass `2^{−j−1}` in all, and the string exponent is `0` against `β* = 1/2`.
"""

import scfg

SHARES = (9 / 8, 9 / 8, 3 / 4)


def grammar(same_word: bool = False) -> scfg.Grammar:
    second = '"a"' if same_word else '"b"'
    return scfg.Grammar.from_text(f'A -> "a" A | {second} A | "e"')


def priced(same_word: bool = False):
    return grammar(same_word).price(charge=scfg.UnitCharge(), shares={"A": list(SHARES)})
