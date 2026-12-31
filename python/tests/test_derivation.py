"""Derivation: yield, size, picture, accumulated charge, equality, and depth without recursion."""

import pytest

from scfg import Derivation, Grammar, GrammarError


@pytest.fixture
def g():
    return Grammar.from_text('S -> "(" S ")" | S "+" S [cost=1] | "x"')


def leaf(g):
    return Derivation(g.production("S", 2))


def test_yield_size_and_charge(g):
    d = Derivation(g.production("S", 1), (Derivation(g.production("S", 0), (leaf(g),)), leaf(g)))
    assert d.tokens == ("(", "x", ")", "+", "x") and d.text == "(x)+x"
    assert d.size == 4 and d.rule == "S"
    charge = {p.key: 1.0 + p.cost for p in g.productions}
    assert d.accumulated_charge(charge) == 5.0
    assert d.tree().splitlines()[0] == 'S -> S "+" S [cost=1.0]'
    assert d.tree().splitlines()[1].startswith("  S -> ")


def test_children_must_match_references(g):
    with pytest.raises(GrammarError):
        Derivation(g.production("S", 0))


def test_equality_and_hash(g):
    a = Derivation(g.production("S", 0), (leaf(g),))
    b = Derivation(g.production("S", 0), (leaf(g),))
    assert a == b and hash(a) == hash(b) and a != leaf(g)


def test_deep_derivation(g):
    d = leaf(g)
    for _ in range(50_000):
        d = Derivation(g.production("S", 0), (d,))
    assert d.size == 50_001
    assert d.text == "(" * 50_000 + "x" + ")" * 50_000
    assert d == d and len(d.tree().splitlines()) == 50_001
