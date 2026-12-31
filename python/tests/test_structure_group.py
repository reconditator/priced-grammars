"""GROUP (VII.D17, VII.32; G75; `structure/group.py`)."""

import numpy as np
import pytest
from structure_oracle import assert_same, assert_sizes_shift, random_shares, uses

from grammars import BATTERY, expression
from scfg import Grammar, UnitCharge
from scfg.structure import Equal, Group, Law

# -- GROUP (VII.D17, VII.32; G75) ------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_group_adds_one_node_per_grouped_use_and_inlining_undoes_it(make):
    """VII.32(a): never refused, one node added per use of a grouped production; VII.37(a),(b): the
    round trips at KEEP, LAW and EQUAL return the priced grammar (consecutive members: `G` itself)."""
    g = make()
    p = g.price(shares=random_shares(g, 21))
    for R in g.rules:
        n = len(g.rule(R))
        if n < 2:
            continue
        for K in {(0, 1), (n - 2, n - 1), tuple(range(n))}:
            change = p.group(R, K)
            assert_sizes_shift(g, change.priced.grammar, lambda d: sum(uses(d, (R, i)) for i in K), 6)
            assert_same(change.undo().priced, p)
            assert_same(change.undo(Equal()).priced, g.price())
            assert_same(Group(R, K).apply(p, Law()).undo(Law()).priced, p)


def test_group_of_scattered_members_returns_the_grammar_up_to_order():
    """Members that are not consecutive come back consecutive: the same productions, data and law."""
    g = expression()
    p = g.price(shares=random_shares(g, 22))
    back = p.group("Exp", [0, 2, 4]).undo().priced
    old = {(q.rule, q.body, q.cost): p.probabilities[q.key] for q in g.productions}
    new = {(q.rule, q.body, q.cost): back.probabilities[q.key] for q in back.grammar.productions}
    assert old.keys() == new.keys() and back.grammar != g
    for key in old:
        assert new[key] == pytest.approx(old[key], rel=1e-9)


def test_group_witness_equal_shares_move_one_share_vector_keeps():
    """VII.32(b): R → a | b | c at the unit charge and equal shares; grouping {a, b} gives (1/6, 1/6, 2/3)
    at EQUAL; the share vector (8/5, 2/5) at R, equal at X, carries the law exactly (LAW)."""
    p = Grammar.from_text('R -> "a" | "b" | "c"').price(UnitCharge())
    equal = Group("R", [0, 1]).apply(p, Equal()).priced
    assert equal.probability("R", 0) * equal.probability("R_g", 0) == pytest.approx(1 / 6)
    assert equal.probability("R", 1) == pytest.approx(2 / 3)
    law = Group("R", [0, 1]).apply(p, Law()).priced
    np.testing.assert_allclose(law.shares.row("R"), [8 / 5, 2 / 5])
    np.testing.assert_allclose(law.shares.row("R_g"), [1, 1])
    assert law.probability("R", 0) == pytest.approx(2 / 3)
