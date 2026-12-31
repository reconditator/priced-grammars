"""II.54's one-token witness: over a one-token alphabet every string exponent is `0`.

The instance used: `S → S S | x` at the unit charge and the share vector whose output is
`P(S S) = a`, `P(x) = 1 − a` (read in by the chart), a branching grammar with `β* > 0`; its yield is
`x^k`, of mass `C_{k−1} a^{k−1} (1 − a)^k` (`C` the Catalan numbers), whose powered sum is finite at
every positive order.
"""

import scfg

BRANCH = 0.3


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> S S | "x"')


def priced(branch: float = BRANCH):
    return grammar().import_probabilities({"S": [branch, 1 - branch]})
