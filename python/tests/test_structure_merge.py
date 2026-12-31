"""MERGE and UNMERGE (VII.D6, VII.D21; G33, G37, G80; `structure/merge.py`)."""

import pytest
from structure_oracle import assert_same, derivations, probability

from grammars import BATTERY
from scfg import Grammar, Refused
from scfg.structure import Law, Merge, coarsest, tree_map

# -- MERGE (VII.D6, VII.D21; G33, G37, G80) --------------------------------------------------------------

TWINS = '''
    s -> A B
    A -> A "c" | "t"
    B -> B "c" | "t"
'''


def test_merge_preserves_the_derivation_set_node_for_node():
    """VII.12(b): the tree map is a bijection Der(G) → Der(G'), keeping shape and node counts; at
    share-consistent shares the pricing transports (VII.12(a))."""
    g = Grammar.from_text(TWINS)
    for shares in (None, {"A": [1.3, 0.7], "B": [1.3, 0.7]}):
        p = g.price(shares=shares)
        change = p.merge([("A", "B")])
        q = change.priced
        assert q.grammar.rules == ("s", "A")
        for n in range(1, 9):
            old, new = derivations(g, n), derivations(q.grammar, n)
            assert len(old) == len(new)
            images = {tree_map(change, d) for d in old}
            assert images == set(new)
            for d in old:
                assert probability(q, tree_map(change, d)) == pytest.approx(probability(p, d), rel=1e-10)
        assert q.solved_charge["A"] == pytest.approx(p.solved_charge["B"])
        assert_same(change.change.apply(p, Law()).priced, q)


@pytest.mark.parametrize("make", BATTERY)
def test_a_split_and_the_merge_of_its_copies_carry_every_derivation(make):
    """The merge undoing a split is a bijection of derivations from the start (G33), and the
    coarsest merge of the split grammar has at most the original's rules (G80)."""
    g = make()
    p = g.price()
    for A in g.rules[1:]:
        split = p.duplicate(A, "ref")
        back = split.undo()
        for n in range(1, 6):
            images = {tree_map(back, d) for d in derivations(split.priced.grammar, n)}
            assert images == set(derivations(g, n))
        assert len(split.priced.merge().priced.grammar.rules) <= len(g.rules)


def test_merge_refuses_rules_that_are_not_twins():
    """VII.12(d)'s rules: A and B have different productions, so fusing them extends nothing the
    program merges (VII.D6)."""
    g = Grammar.from_text('''
        s -> A B
        A -> D
        B -> E E
        D -> "d"
        E -> "e"
    ''')
    with pytest.raises(Refused, match="not twins"):
        g.price().merge([("A", "B")])
    with pytest.raises(Refused, match="start is a class alone"):
        Grammar.from_text('s -> A | "t"\nA -> s | "t"').price().merge([("s", "A")])


def test_merge_then_unmerge_returns_differing_rows_from_the_record():
    """VII.37(e)'s witness: the members' rows differ, so the merged rule takes equal shares and LAW is
    refused; the duplication from the record returns the original shares anyway (VII.38(d))."""
    g = Grammar.from_text(TWINS)
    p = g.price(shares={"A": [1.5, 0.5], "B": [0.5, 1.5]})
    change = p.merge([("A", "B")])
    assert change.priced.shares.row("A").tolist() == [1.0, 1.0]
    assert_same(change.undo().priced, p)
    with pytest.raises(Refused, match="no law-keeping share vector"):
        change.change.apply(p, Law())


def test_merge_under_a_fixed_charge_needs_the_charge_to_pull_back():
    g = Grammar.from_text(TWINS + '    C -> "t"\n')  # C is unreachable: pruned, harmless
    p = g.price()
    agreeing = p.recharge({("A", 0): 0.4, ("B", 0): 0.4})
    assert agreeing.merge([("A", "B")]).priced.charge[("A", 0)] == pytest.approx(agreeing.charge[("A", 0)])
    with pytest.raises(Refused, match="does not pull back"):
        p.recharge({("A", 0): 0.4}).merge([("A", "B")])
    with pytest.raises(Refused, match="not twins"):
        Grammar.from_text('s -> A B\nA -> "t"\nB -> "t" | "u"').price().merge([("A", "B")])


def test_coarsest_merge_witnesses():
    """VII.36(e): E* fuses A and B across two components, E*_c keeps them apart (and the fused rule is
    branching, VII.8(b)); the start is a class alone."""
    g = Grammar.from_text('''
        s -> A
        A -> A B | "a"
        B -> B B | "a"
    ''')
    assert coarsest(g).classes == (("A", "B"),)
    assert coarsest(g, respect_components=True).classes == ()
    merged = g.price().merge().priced.grammar
    assert merged.rule("A")[0].refs == ("A", "A")
    assert coarsest(Grammar.from_text('s -> A | "t"\nA -> s | "t"')).classes == ()


# -- merges compare tokens ----------------------------------------------------------------------------------


def test_merge_compares_tokens():
    g = Grammar.from_text('s -> A B\nA -> "a"\nB -> "b"')
    assert coarsest(g).classes == ()
    with pytest.raises(Refused, match="not twins"):
        Merge([("A", "B")]).apply(g.price())
