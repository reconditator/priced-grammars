"""G6 — the charge ceiling, through the ceiling constant itself (`moves.charge_ceiling`).

Guarantee G6 (quoted):

    "Charge ceiling: at every fixed share vector, over all positive charges, the spectral radius of the pricing of a
    productive skeleton is bounded by a constant of the skeleton and the shares strictly below one. Charges alone
    cannot approach criticality."

I.D15: `κ(G, m) = sup_{γ>0} ρ(M_{γ,m})`; I.19(a), (b): `ρ(M) ≤ κ ≤ ρ_sel < 1`; (d): `κ` reads the multiplicities,
`ρ_sel` only the referenced sets (Lean: PricedGrammars.Book.ChapterI.chargeCeiling_equalShares, PricedGrammars.Book.ChapterI.chargeCeiling, PricedGrammars.Book.ChapterI.ceiling_reads). The library brackets `κ`: a certified radius at
the best charge its search finds below, the selection bound above. Oracle: the independent radius of `oracle.py` at
random charges (none may exceed the upper end) and at the library's maximiser (it must reach the lower end).
NARROWER than the clause: the supremum is bracketed, not computed.
"""

import numpy as np
import oracle as O
import pytest

from grammars import branching, chain, mutual, mutual_linear, right_linear
from scfg import moves


def _rho(g, gamma):
    """The oracle's radius of the equal-share pricing at `gamma`."""
    m = np.ones(len(g.productions))
    x = O.solve_fixed_point(g, gamma, m)
    return O.rho(O.mean_matrix(g, O.output(g, gamma, m, x)[0]))


@pytest.mark.parametrize("make", [right_linear, branching, mutual, mutual_linear, chain])
def test_the_bracket_holds_every_charge_and_stays_below_one(make):
    g = make()
    c = moves.charge_ceiling(g, starts=1)
    assert c.lower <= c.upper < 1
    best = _rho(g, c.charge.array)
    assert best >= c.lower - 1e-9
    rng = np.random.default_rng(6)
    for _ in range(20):
        gamma = np.exp(rng.uniform(-9, 9, len(g.productions)))
        assert _rho(g, gamma) <= c.upper + 1e-12
