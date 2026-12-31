"""The primitive skeleton operations ADD, GRAFT, RE-ROOT and a word of them (VII.D2), with their
correspondences (VII.D16), records and inverses (VII.D23); VII.28(a) at the primitives and words."""

import numpy as np
import pytest
from structure_oracle import SMALL, assert_same, random_shares

from scfg import Grammar, Ref
from scfg.errors import InvalidArgument, Refused
from scfg.structure import Add, Graft, Mask, Reroot, Word


def grammar():
    return Grammar.from_text('s -> A "k" | "x"\nA -> "a" A | "b"')


def test_add_and_its_inverse():
    """ADD one production at an existing rule; the inverse is the mask of the added production and returns `G`
    with its shares at KEEP. An added copy of a production's body corresponds to that production (VII.D16)."""
    g = grammar()
    p = g.price(shares=random_shares(g, 2))
    change = Add("A", ["c", Ref("A")], cost=0.5).apply(p)
    assert change.priced.grammar.rule("A")[-1].body == ("c", Ref("A"))
    assert change.correspondence[("A", 2)] == ()
    assert change.altered == {"A"}
    assert_same(change.undo().priced, p)
    copy = Add("A", ["b"]).apply(p)
    assert copy.correspondence[("A", 2)] == (("A", 1),)
    assert copy.emphasis().vanishes() and not copy.emphasis().new
    with pytest.raises(InvalidArgument):
        Add("Z", ["z"]).apply(p)


def test_graft_needs_a_reference():
    """GRAFT alone adds unreached rules, which preconditioning prunes (the identity); with an ADD reaching it the
    fresh rules stay; the word's inverse masks and prunes them back to `G` (VII.D2)."""
    g = grammar()
    p = g.price(shares=random_shares(g, 3))
    alone = Graft({"N": [["n"]]}).apply(p)
    assert alone.priced.grammar == g and alone.record.pruned
    word = Word([Graft({"N": [["n", Ref("N")], [Ref("A")]]}), Add("s", [Ref("N")])])
    change = word.apply(p)
    assert "N" in change.priced.grammar.rules
    assert set(change.emphasis().new) == {("s", 2), ("N", 0), ("N", 1)} and change.emphasis().vanishes()
    back = change.undo()
    assert_same(back.priced, p)
    with pytest.raises(InvalidArgument):
        Graft({"A": [["z"]]}).apply(p)


def test_reroot_and_redirect():
    """RE-ROOT makes another rule the start, preconditioning prunes what it no longer reaches, and the inverse
    puts it back (the union as GRAFT then RE-ROOT, VII.D9); redirecting a reference is ADD then MASK."""
    g = grammar()
    p = g.price(shares=random_shares(g, 5))
    rooted = Reroot("A").apply(p)
    assert rooted.priced.grammar.start == "A" and rooted.priced.grammar.rules == ("A",)
    assert_same(rooted.undo().priced, p)
    two = Word([Graft({"u": [[Ref("s")], [Ref("A")]]}), Reroot("u")]).apply(p)
    assert two.priced.grammar.start == "u"
    assert_same(two.undo().priced, p)
    redirect = Word([Add("s", [Ref("A"), "k2"]), Mask([("s", 0)])]).apply(p)
    assert [q.body for q in redirect.priced.grammar.rule("s")] == [("x",), (Ref("A"), "k2")]
    assert redirect.altered == {"s"}
    assert_same(redirect.undo().priced, p)


@pytest.mark.parametrize("make", SMALL, ids=lambda m: m.__name__)
def test_words_round_trip_on_the_battery(make):
    """VII.D2's undo principle on the battery: a word of ADD, MASK, GRAFT and RE-ROOT returns `G` itself, and at
    KEEP its shares and pricing; under the step charge its emphasis vanishes at every pair (VII.28(a))."""
    g = make()
    p = g.price(shares=random_shares(g, 7))
    A = g.rules[-1]
    q = g.rule(A)[0]
    word = Word([Graft({"fresh": [[Ref(A)], ["t"]]}), Add(g.start, [Ref("fresh")]), Add(A, list(q.body), q.cost),
                 Mask([(A, 0)])])
    change = word.apply(p)
    assert change.emphasis().vanishes()
    assert_same(change.undo().priced, p)


def test_new_charge_under_a_fixed_charge():
    """Under a fixed positive charge an added production takes its value from `new_charge`, else refused."""
    g = grammar()
    p = g.price(charge=np.full(len(g.productions), 2.0))
    with pytest.raises(Refused):
        Add("A", ["c"]).apply(p)
    change = Add("A", ["c"]).apply(p, new_charge={("A", 2): 3.0})
    assert float(change.priced.charge[("A", 2)]) == 3.0
    assert np.allclose(change.undo().priced.charge.array, p.charge.array)
