"""DUPLICATE, SPLIT, ANNOTATE and FORGET (VII.D4, VII.D5; G31; `structure/duplicate.py`)."""

import numpy as np
import pytest
from structure_oracle import SMALL, assert_same, random_shares

from grammars import BATTERY, mutual
from scfg import Grammar, Refused, UnitCharge
from scfg.structure import Annotate, Duplicate, Equal, Keep, Law, Split

# -- DUPLICATE and SPLIT (VII.D4; G31) ----------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
@pytest.mark.parametrize("feature", ["parent", "ref"])
def test_split_carries_the_pricing_and_merges_back(make, feature):
    """VII.1: under a data charge at the refined shares, every copy keeps its original's solved
    charge and rows; LAW is the same vector; the merge of the copies returns G itself (VII.37(a))."""
    g = make()
    p = g.price(shares=random_shares(g, 2))
    for A in g.rules:
        if g.start == A:
            continue
        change = p.duplicate(A, feature)
        q = change.priced
        for new, (old,) in change.correspondence.items():
            assert q.probabilities[new] == pytest.approx(p.probabilities[old], rel=1e-10)
            assert q.solved_charge_through[new] == pytest.approx(p.solved_charge_through[old], rel=1e-10)
        law = change.change.apply(p, Law()).priced
        np.testing.assert_allclose(law.shares.array, q.shares.array, rtol=1e-9)
        assert_same(change.undo().priced, p)


def test_duplication_whose_copies_reference_each_other():
    """VII.2(d)'s illustration: one occurrence, two copies both reached through the self-assignment."""
    g = Grammar.from_text('''
        s -> A
        A -> A | "a"
    ''')
    p = g.price(shares={"A": [0.6, 1.4]})
    change = Duplicate("A", lambda o: 0 if o.within is None else 1 - o.within).apply(p)
    q = change.priced
    assert q.grammar.rule("A_0")[0].refs == ("A_1",) and q.grammar.rule("A_1")[0].refs == ("A_0",)
    assert q.solved_charge["A_0"] == pytest.approx(p.solved_charge["A"])
    assert_same(change.undo().priced, p)


def test_duplicating_the_start_is_not_a_duplication():
    with pytest.raises(Refused, match="start"):
        mutual().price().duplicate("A")


# -- ANNOTATE and FORGET (VII.D5; G31) ------------------------------------------------------------------


def test_annotation_witness_and_the_refined_shares():
    """VII.3(b): at the unit charge, equal shares on G^Φ move P(b) from 3/4 to 3/7; the refined
    shares (KEEP) and LAW reproduce the law of G (VII.3(a), G31)."""
    g = Grammar.from_text('''
        s -> R R | "b"
        R -> "a" | "a2"
    ''')
    p = g.price(UnitCharge())
    assert p.probability("s", 1) == pytest.approx(3 / 4)
    annotate = Annotate({"R": 2})
    equal = annotate.apply(p, Equal()).priced
    assert equal.probability("s", 4) == pytest.approx(3 / 7)  # four replicas of R R, then "b"
    for policy in (Keep(), Law()):
        q = annotate.apply(p, policy).priced
        assert q.probability("s", 4) == pytest.approx(3 / 4)
        assert q.probability("R_1", 0) == pytest.approx(1 / 2)


@pytest.mark.parametrize("make", SMALL)
def test_annotate_then_forget_returns_the_priced_grammar(make):
    """VII.37(c): annotation at KEEP (the refined shares), then forgetting at KEEP, returns G, its
    charge, its shares and its pricing; the same at LAW on both legs."""
    g = make()
    p = g.price(shares=random_shares(g, 4))
    for R in g.rules:
        if g.start == R:
            continue
        change = Annotate({R: 2}).apply(p)
        assert_same(change.undo().priced, p)
        law = Annotate({R: 2}).apply(p, Law())
        assert_same(law.undo(Law()).priced, p)


def test_duplication_whose_assignment_never_closes_is_refused_not_a_hang():
    """A copy's own occurrences naming ever-new copies has no finite result: refused."""
    g = Grammar.from_text('S -> A "s"\nA -> "a" A | "b"')
    runaway = Duplicate("A", lambda o: 0 if o.within is None else o.within + 1)
    with pytest.raises(Refused, match="keeps naming new copies"):
        runaway.apply(g.price())


# -- Forget's LAW: sufficient, not necessary ----------------------------------------------------------------


def test_forget_law_condition_is_stated_as_sufficient():
    p = Grammar.from_text('s -> R\nR -> "a" | "b"').price(UnitCharge())
    a = p.annotate({"R": 2})
    moved = a.priced.with_shares({"s": [1, 1], "R_1": [1.8, 0.2], "R_2": [0.2, 1.8]})
    with pytest.raises(Refused, match="sufficient, not necessary"):
        a.inverse().apply(moved, Law())


def test_annotating_the_start_is_refused_and_copy_names_are_writable():
    p = Grammar.from_text('s -> "a" s | "b" | s s').price()
    with pytest.raises(Refused, match="start"):
        p.annotate({"s": 2})
    chain = Grammar.from_text('S -> A A | T\nT -> A "x"\nA -> "a" | "b"').price()
    assert Split("A", "parent").skeleton(chain.grammar).grammar.rules == ("S", "T", "A_in_S", "A_in_T")
    split = chain.duplicate("A", "ref").priced.grammar
    assert split.rules == ("S", "T", "A_at_S_0_0", "A_at_S_0_1", "A_at_T_0_0")
    assert Grammar.from_text(split.to_text()) == split  # the names are writable in the text form
