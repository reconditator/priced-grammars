"""W-III.14(b): depth two is already defeated on a two-rule grammar at equal shares (III.14(b)).

`X` with twenty `⟨X⟩`, ten `⟨Y⟩` and one exit; `Y` with a hundred `⟨Y⟩` and one exit; recursive charge one, the
exit charges set so that `Γ̄ ≡ 10⁶`; the supersolution `x = (3, 2)·10⁶` has `ξ^rel = (2, 1)`, and at `X` both
the depth-one and the depth-two tests fail.
"""

import numpy as np

import scfg

SCALE = 1e6


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text("X -> " + " | ".join(["X"] * 20 + ["Y"] * 10 + ['"x"']) + "\n"
                                  + "Y -> " + " | ".join(["Y"] * 100 + ['"y"']))


def instance():
    """`(grammar, charge, Γ̄, x)`."""
    g = grammar()
    inv_x, inv_y = 31 / SCALE - 30 / (SCALE + 1), 101 / SCALE - 100 / (SCALE + 1)
    gamma = np.ones(len(g.productions))
    gamma[30], gamma[-1] = 1 / inv_x, 1 / inv_y
    return g, gamma, np.full(2, SCALE), np.array([3 * SCALE, 2 * SCALE])
