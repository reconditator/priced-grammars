"""G121 on countable skeletons -- the finite certificate of local survival.

Guarantee G121 (quoted):

    "Every such law, on a productive skeleton or not, has a sound and complete certificate system for its cell, cells 7s and 7n taken together,
    checked rule by rule (IX.69)"

Clauses: IX.69(a). Lean: `PricedGrammars.Book.ChapterIX.localExtinctionProb_self_lt_one_iff_exists_mem_finset`,
`PricedGrammars.Book.ChapterIX.isIrreducible_lt_convergenceNorm_iff_exists_le_smul`. Public entry:
`scfg.countable.local_rate_lower`.
"""

from __future__ import annotations

from fractions import Fraction as F

import numpy as np

from scfg import countable as cn

BOTH = (cn.IRREDUCIBLE, cn.PRODUCTIVE, cn.POSITIVE)


def w12(mw, pw):
    # IX.W12 (IX.41(f), values on the walk family): ρ_loc = 2·mw·√(pw(1 − pw)); at mw = 3/2, pw = 1/2
    # the rows are (1/4, 3/16, 3/8, 3/16) and ρ_loc = 3/2
    def out(n):
        return [((), 1 - mw / 2), ((n + 1, n + 1), mw / 2 * pw**2), ((n + 1, n - 1), mw * pw * (1 - pw)),
                ((n - 1, n - 1), mw / 2 * (1 - pw) ** 2)]

    return cn.CountableLaw(0, out)


def test_a_window_above_one_is_the_certificate():
    r = cn.local_rate_lower(w12(F(3, 2), F(1, 2)), range(-6, 7), promised=BOTH)
    assert 1 < r.lower <= 1.5
    assert r.local_survival == tuple(range(-6, 7)) and np.all(r.vector > 0)


def test_no_survival_reading_without_its_promises():
    r = cn.local_rate_lower(w12(F(3, 2), F(1, 2)), range(-6, 7), promised=(cn.IRREDUCIBLE,))
    assert r.lower > 1 and r.local_survival is None  # IX.W62: a productive skeleton is needed
