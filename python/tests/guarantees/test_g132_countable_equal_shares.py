"""G132 -- no equal-share default at a rule with infinitely many productions.

Guarantee G132 (quoted):

    "A rule with infinitely many productions has no profile with equal shares: the centre, … and
    the equal-share pricing do not exist there"

Checked: `equal_shares` refuses such a rule and gives `1/n` at a rule with `n` productions. The passage left out names the
bases, which the package builds on finite grammars only.
Clauses: IX.111, IX.105(b). Lean: `PricedGrammars.Book.ChapterIX.not_forall_eq_of_isShareProfile_of_infinite`.
Public entry: `scfg.countable.equal_shares`.
"""

from __future__ import annotations

from fractions import Fraction as F

import pytest

import scfg
from scfg import countable as cn


def test_refused_at_a_rule_with_infinitely_many_productions():
    g = cn.CountableGrammar(0, lambda r: cn.InfiniteRow(lambda k: ((), 1, F(1, 2 ** (k + 1)))))
    with pytest.raises(scfg.Refused, match=r"IX\.111"):
        cn.equal_shares(g, 0)


def test_given_at_a_rule_with_finitely_many_productions():
    g = cn.CountableGrammar.chain(lambda n: [(0, 1), (1, 1), (2, 1)])
    assert cn.equal_shares(g, 4) == (F(1, 3),) * 3
