"""II.38(e)'s margin witness: `A → ⟨A⟩⟨A⟩ | a` at `P = ((2 − √3)/4, (2 + √3)/4)` (II.38(e), witness margin).

`P(stay)·P(exit) = 1/16`, so `β* = 1/2`; at `β = 1/2` the powered sum is finite, `Y = 1/(2√P(stay))`, a plain
supersolution (margin `x = 1`) of the weights `P^{1/2}`, yet the escort is the critical law `(1/2, 1/2)`: not
subcritical, no share vector at any positive charge prices to it. The margin `x > 1` cannot be dropped. The law enters
by the chart at the unit charge.
"""

import math

import scfg

STAY = (2 - math.sqrt(3)) / 4
EXIT = (2 + math.sqrt(3)) / 4


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('A -> A A | "a"')


def priced():
    return grammar().import_probabilities({"A": [STAY, EXIT]}, charge=scfg.UnitCharge())
