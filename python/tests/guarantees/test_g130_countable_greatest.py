"""G130 on countable skeletons -- the least end and the greatest end, a bracket only under a charge floor.

Guarantee G130 (quoted):

    "The greatest fixed point brackets every fixed point with the least, and is finite on a productive skeleton; there
    they agree under a floor … and without a floor can differ by a continuum of exact fixed points (IX.W3)" "under a
    charge floor, at unnormalised shares of share scale at most one at every rule, they agree on every countable
    skeleton, productive or not"

Clauses: IX.98(a), (b) (IX.98-P1). Lean: `PricedGrammars.Book.ChapterIX.chargedLfp_le_fixedPoint_le_gfp`,
`PricedGrammars.Book.ChapterIX.gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one`,
`PricedGrammars.Book.ChapterIX.witness_passChain_pricingOutput_injective`. Public entry:
`scfg.countable.solved_charge_ends`.
"""

from __future__ import annotations

from fractions import Fraction as F

from scfg import countable as cn


def w3_row(n):
    # IX.W3 at c = 4 (IX.98(b), witness: the greatest fixed point above the least; IX.11(b), witness: the two limits
    # differ): R_n → a | ⟨R_{n+1}⟩, shares 1/2, γ(a) = 1, the pass of R_n charged 4^{-n};
    # 1.2419 < Γ̄(R_0) < 1.2420, 1.3598 < x^⊤(R_0) < 1.3600
    return [(0, 1, F(1, 2)), (1, F(1, 4**n), F(1, 2))]


def test_w3_two_limits_never_a_bracket():
    # the iterates from 0 and from ∞ on IX.W3
    e = cn.solved_charge_ends(cn.CountableGrammar.chain(w3_row), 0, 80)
    assert not e.is_bracket and "not a bracket" in repr(e)
    assert 1.2419 < e.lower < 1.2420
    assert 1.3598 < e.upper < 1.3600


def test_under_a_floor_the_ends_are_a_bracket():
    # W3's skeleton at the unit charge: a floor, share scale one; the two ends close on Γ̄ = √2 at every rule
    # (IX.105(b), witness: equal shares on a chain price a geometric law; x ≡ √2)
    g = cn.CountableGrammar.chain(lambda n: [(0, 1, F(1, 2)), (1, 1, F(1, 2))], charge_floor=1, share_scale="one")
    e = cn.solved_charge_ends(g, 0, 100)
    assert e.is_bracket and e.lower <= 2**0.5 <= e.upper and e.upper - e.lower < 1e-12


def test_a_per_rule_floor_is_not_a_floor():
    # every charge of W3 is positive, but no c > 0 lies below all of them: not declared, not a bracket
    g = cn.CountableGrammar.chain(w3_row, share_scale="one")
    assert not cn.solved_charge_ends(g, 0, 10).is_bracket
