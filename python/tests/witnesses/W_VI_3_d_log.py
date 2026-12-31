"""VI.3(d)'s block-weight witness: on a cyclic grammar an effective sample size growing faster than `ln n`
is not enough.

The grammar is `S → ε | ⟨S⟩⟨S⟩` at the unit charge with `m_true = (0.56, 1.44)` (output `(0.7, 0.3)`,
`Γ̄ = 2.5`). The block weights at a constant `C > 0`: an initial weight `1`; block `l = 1, 2, …` is one spike of
weight `T_l/L_l` (`T_l` the total weight before it, `L_l = C ln(l + 1)`) followed by `⌈L_l²⌉` equal weights
adding `T_l`. Their effective sample size `(Σ ω)²/Σ ω²` is of order `(ln n)²`; the spike of block `l` carries
the fraction `1/(L_l + 1)` of the weight up to it.
"""

import math

import numpy as np

import scfg

M_TRUE = (0.56, 1.44)


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('S -> "" | S S')


def priced():
    return grammar().price(charge=scfg.UnitCharge(), shares={"S": list(M_TRUE)})


def block_log_weights(C: float, blocks: int) -> tuple[np.ndarray, list[int]]:
    """The logarithms of the block weights through block `blocks` (the weights double block by block, so they
    are kept in logs), and the position of each block's spike."""
    out, spikes, log_total = [0.0], [], 0.0
    for l in range(1, blocks + 1):
        L = C * math.log(l + 1)
        k = math.ceil(L * L)
        spikes.append(len(out))
        out.append(log_total - math.log(L))
        out.extend([log_total - math.log(k)] * k)
        log_total += math.log(2.0 + 1.0 / L)
    return np.array(out), spikes
