"""G117 on countable skeletons -- the local rate from below through a finite window.

Guarantee G117 (quoted):

    "On a productive
    skeleton, which it needs (IX.W62), at a proper strictly positive law and every rule o, the mean matrix irreducible or
    not, o is met at infinitely many depths from itself with positive probability iff ρ_loc(o) > 1 iff some finite sub-skeleton has local rate above one
    at o; at an irreducible mean matrix this is one answer for every rule and every start (IX.42)"

Clauses: IX.42(a). Lean: `PricedGrammars.Book.ChapterIX.one_lt_localRate_iff_exists_truncation`,
`PricedGrammars.Book.ChapterIX.hasLocalSurvival_iff_one_lt_localRate`. Public entry: `scfg.countable.local_rate_lower`.
"""

from __future__ import annotations

from fractions import Fraction as F

from scfg import countable as cn


def w12(mw, pw):
    # IX.W12 (IX.41(f), values on the walk family): rows (1 − mw/2, (mw/2)pw², mw·pw(1 − pw),
    # (mw/2)(1 − pw)²) on ℤ; ρ_loc = 2·mw·√(pw(1 − pw)); at mw = 3/2, pw = 9/10, ρ_loc = 9/10 (IX.113(c),
    # witness: the walk family)
    def out(n):
        return [((), 1 - mw / 2), ((n + 1, n + 1), mw / 2 * pw**2), ((n + 1, n - 1), mw * pw * (1 - pw)),
                ((n - 1, n - 1), mw / 2 * (1 - pw) ** 2)]

    return cn.CountableLaw(0, out)


def test_w12_window_lower_ends_below_nine_tenths():
    # IX.W12's walk: the truncation's lower end as an oracle for ρ_loc
    law = w12(F(3, 2), F(9, 10))
    ends = [cn.local_rate_lower(law, range(-k, k + 1), promised=(cn.IRREDUCIBLE,)).lower for k in (2, 10, 40)]
    assert ends == sorted(ends) and ends[-1] <= 0.9 and ends[-1] > 0.89


def test_w20_window_lower_ends_below_one():
    # IX.W20 (IX.48(c), witness: two thresholds, two limit rows): rows (2/5, 1/5, 1/40, 3/8), ρ_loc = 1, ρ_glob = 5/4
    law = cn.CountableLaw(0, lambda n: [((n + 1, n + 1), F(2, 5)), ((n + 1, n - 1), F(1, 5)),
                                        ((n - 1, n - 1), F(1, 40)), ((), F(3, 8))])
    r = cn.local_rate_lower(law, range(-40, 41), promised=(cn.IRREDUCIBLE,))
    assert 0.95 < r.lower <= 1 and r.local_survival is None
