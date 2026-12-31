"""G133 on countable skeletons -- a read law's finishing probability from below and the fold of a lumpable law.

Guarantee G133 (quoted):

    "the finishing probabilities are the tree system's limit from zero and lie below every supersolution"
    "lumpable laws carry their forms (IX.113)"

Clauses: IX.110(a) (IX.110-P1), IX.113(a), (b), (c). Lean:
`PricedGrammars.Book.ChapterIX.extinctionVector_eq_iSup_iterate_generatingMap`,
`PricedGrammars.Book.ChapterIX.extinctionVector_eq_and_globalRate_eq_of_isLumpable`,
`PricedGrammars.Book.ChapterIX.isLumpable_isFinishing_iff_realRadius_le_one_of_pos`. Public entry:
`scfg.countable.finishing_lower`, `scfg.countable.fold_law`.
"""

from __future__ import annotations

import itertools
from fractions import Fraction as F

import pytest

from scfg import countable as cn


def w12(mw, pw):
    # IX.W12 (IX.41(f), values on the walk family): ρ_glob = mw; at mw = 3/2, pw = 9/10 the quotient's
    # mean is 3/2 while ρ_loc = 9/10 (IX.113(c), witness: the walk family): the local rate is not carried
    def out(n):
        return [((), 1 - mw / 2), ((n + 1, n + 1), mw / 2 * pw**2), ((n + 1, n - 1), mw * pw * (1 - pw)),
                ((n - 1, n - 1), mw / 2 * (1 - pw) ** 2)]

    return cn.CountableLaw(0, out)


def w20():
    # IX.W20 (IX.48(c), witness: two thresholds, two limit rows; IX.113(c), witness: a branching walk): rows
    # (2/5, 1/5, 1/40, 3/8); M_𝔓 = 5/4 = ρ_glob, ρ_loc = 1
    return cn.CountableLaw(0, lambda n: [((n + 1, n + 1), F(2, 5)), ((n + 1, n - 1), F(1, 5)),
                                         ((n - 1, n - 1), F(1, 40)), ((), F(3, 8))])


def test_w20_quotient():
    lf = cn.fold_law(w20(), lambda r: "R", check_rules=range(-3, 4))
    assert lf.mean_matrix == ((F(5, 4),),) and lf.global_rate() == (F(5, 4), F(5, 4))
    assert lf.finishes() is False
    assert cn.finishing_lower(w20(), 0, 60).lower < 1


@pytest.mark.parametrize("mw, finishes", [(F(1, 2), True), (F(1), True), (F(3, 2), False)])
def test_w12_plane_finishing_by_the_quotient(mw, finishes):
    # the finishing verdict mw ≤ 1 at sample points of the plane of IX.W12
    lf = cn.fold_law(w12(mw, F(9, 10)), lambda r: "R", check_rules=range(-3, 4))
    assert lf.mean_matrix == ((mw,),) and lf.finishes() is finishes


def test_finishing_lower_ends_increase_below_q():
    # at mw = 1/2 the law finishes (q = 1); the height masses increase to it from below
    ends = cn.finishing_lower(w12(F(1, 2), F(9, 10)), 0, 40).iterates
    assert all(a <= b for a, b in itertools.pairwise(ends)) and 0.99 < ends[-1] <= 1
