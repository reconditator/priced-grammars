"""G134 on countable skeletons -- the expected charge from below, and the linear one-counter test.

Guarantee G134 (quoted):

    "on linear law-homogeneous one-counter patterns at one rule per level, on a productive skeleton and at a strictly
    positive law with an irreducible mean matrix, finishing reads an interior terminal production or an interior drift
    at most 0, finite expected size an interior terminal production or a negative interior drift;
    with finitely many rules per level and a rational law, none of these three assumed, both are decidable, …
    (IX.118)"
    "non-strict lower bounds graded ones"

Clauses: IX.118 (IX.118-P1), IX.121(a), IX.D5, IX.109(a). Lean:
`PricedGrammars.Book.ChapterIX.isFinishing_and_hasFiniteExpectedSize_iff_of_linear`,
`PricedGrammars.Book.ChapterIX.lfp_apply_le_iff_exists_and_le_iff_exists_graded`. Public entry:
`scfg.countable.expected_charge_lower`, `scfg.countable.linear_one_counter_test`.
"""

from __future__ import annotations

import itertools
from fractions import Fraction as F

import pytest

from scfg import countable as cn

HALF = F(1, 2)
BOTH = (cn.PRODUCTIVE, cn.IRREDUCIBLE)


def test_w1_escape_equation_from_below():
    # IX.12(b), the witness on IX.W1: the priced law is 1/2 each, its expected
    # charge 2 < Γ̄(R_0) = 3; the partial sums y_n climb to 2 from below
    law = cn.CountableLaw.chain(lambda n: [(0, HALF), (1, HALF)])
    y = cn.expected_charge_lower(law, 0, 60).iterates
    assert all(a <= b for a, b in itertools.pairwise(y)) and y[-1] <= 2 and 2 - y[-1] < 1e-12
    assert y[5] <= 2 * (1 - 2.0**-5)


@pytest.mark.parametrize("p, finishes, finite", [(F(1, 3), True, True), (HALF, True, False), (F(2, 3), False, False)])
def test_linear_one_counter_reads_the_drift(p, finishes, finite):
    law = cn.CountableLaw.one_counter({(0, 0): [((), HALF), (((1, 0),), HALF)]},
                                      {0: [(((1, 0),), p), (((-1, 0),), 1 - p)]}, 1)
    r = cn.linear_one_counter_test(law, promised=BOTH)
    assert (r.finishes, r.finite_expected_size) == (finishes, finite) and r.drift == 2 * p - 1


@pytest.mark.parametrize("p, finishes, finite", [(F(1, 3), True, True), (HALF, True, False), (F(2, 3), False, False)])
def test_linear_one_counter_is_decided_with_two_rules_per_level_and_nothing_promised(p, finishes, finite):
    # a turns to b at the same level, b steps up with probability p, else down, and turns to a: the walk above, slowed
    # by one step in two; a row entry of probability zero makes the law not strictly positive
    law = cn.CountableLaw.one_counter({(0, k): [((), 1), (((1, k),), 0)] for k in "ab"},
                                      {"a": [(((0, "b"),), 1)], "b": [(((1, "a"),), p), (((-1, "a"),), 1 - p)]}, 1)
    r = cn.linear_one_counter_test(law)
    assert (r.finishes, r.finite_expected_size, r.promised) == (finishes, finite, ())
    assert [d for _, d in r.closed_classes] == [(2 * p - 1) / 2]
