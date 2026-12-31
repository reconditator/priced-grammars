"""G126 on countable skeletons -- the fold of a pricing along a merge onto finitely many classes.

Guarantee G126 (quoted):

    "Along every merge the pricing is pulled back, and a share-consistent profile pulled back along a merge onto
    finitely many rules is exact, and bounded on a productive skeleton, which boundedness needs
    (IX.81; IX.W62)"

Clauses: IX.81(a), (e). Lean: `PricedGrammars.Book.ChapterIX.isBisimulationMerge_pricing_readings`,
`PricedGrammars.Book.ChapterIX.isBisimulationMerge_isExactProfile_of_isPositiveCharge`,
`PricedGrammars.Book.ChapterIX.isBisimulationMerge_mem_boundedChargeProfiles`. Public entry:
`scfg.countable.fold`.
"""

from __future__ import annotations

from fractions import Fraction as F

import pytest

import scfg
from scfg import countable as cn

Q = F(1, 4)


def w12_skeleton(rule):
    # IX.81(e), witness: skeletons with a finite coarsest merge: the skeleton of IX.W12 with a fresh start
    # s → ⟨R_0⟩ merges onto a fresh start over one rule; here at the unit charge and shares 1/4
    if rule == "s":
        return [((0,), 1, 1)]
    n = rule
    return [((), 1, Q), ((n + 1, n + 1), 1, Q), ((n + 1, n - 1), 1, Q), ((n - 1, n - 1), 1, Q)]


def test_w12_skeleton_folds_onto_one_rule_and_pulls_back():
    g = cn.CountableGrammar("s", w12_skeleton, charge_floor=1, share_scale="one")
    f = cn.fold(g, lambda r: "s" if r == "s" else "R", check_rules=range(-4, 5))
    assert f.class_map == "promised" and f.classes == ("s", "R")
    # the folded rule R: x = 2(1 + 2x)/(2 + x), i.e. x² = 2x + 2, x = 1 + √3 = 2.7320508075688772…; the start, one
    # reference to R_0 at the unit charge and share one, is 1 + x
    assert f.solved_charge(17) == f.solved_charge(-3)
    lo, hi = f.solved_charge_bracket(0)
    assert F(lo) ** 2 - 2 * F(lo) - 2 <= 0 <= F(hi) ** 2 - 2 * F(hi) - 2  # the checked bracket encloses the root
    assert F(27320508075, 10**10) <= F(f.solved_charge(0)) <= F(27320508077, 10**10)
    lo, hi = f.solved_charge_bracket("s")
    assert F(lo) <= 1 + F(27320508076, 10**10) and F(hi) >= 1 + F(27320508075, 10**10)
    assert F(37320508075, 10**10) <= F(f.solved_charge("s")) <= F(37320508077, 10**10)


def test_a_merge_keeps_the_start_alone():
    g = cn.CountableGrammar(0, lambda n: w12_skeleton(n), charge_floor=1, share_scale="one")
    with pytest.raises(scfg.Refused, match="alone in its fibre"):
        cn.fold(g, lambda r: "R", check_rules=range(-2, 3))


def test_a_pattern_merge_is_checked():
    half = F(1, 2)
    g = cn.CountableGrammar.one_counter({(0, 0): [((), 1, half), (((1, 0), (1, 0)), 1, half)]},
                                        {0: [((), 1, half), (((1, 0), (1, 0)), 1, half)]}, 1)
    f = cn.fold(g, lambda r: "s" if r == (0, 0) else "i", stable_from=1)
    assert f.class_map == "checked"
