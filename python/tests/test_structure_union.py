"""UNION, SELECT, COMPOSE and CUT (VII.D9, VII.24; G57; `structure/union.py`): the summands kept, the
mixture honoured or refused, families compared by type and parameters."""

import numpy as np
import pytest
from structure_oracle import assert_same, probability, random_shares, upto

import scfg
from grammars import BATTERY, branching, expression, right_linear
from scfg import FlatBase, Grammar, Refused, UnitCharge
from scfg.structure import Compose, Equal, Given, Law, Select, Union
from scfg.structure.union import union

# -- UNION and COMPOSITION (VII.D9, VII.24; G57) -------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_union_keeps_every_summand_and_selection_returns_it(make):
    """VII.24(a): at KEEP every summand keeps its solved charges and pricing exactly (here a grammar
    with itself, renamed on the collision, and with the expression grammar); VII.37(d): the selection
    of each summand returns it; VII.24(b): the mixture is realised as the start row."""
    g = make()
    p = g.price(shares=random_shares(g, 51))
    p2 = g.price(shares=random_shares(g, 52))
    p3 = expression().price()
    change = Union([p2, p3], mixture=[0.2, 0.3, 0.5]).apply(p)
    q = change.priced
    np.testing.assert_allclose(q.probabilities.row(q.grammar.start), [0.2, 0.3, 0.5], rtol=1e-9)
    for i, summand in enumerate([p, p2, p3]):
        names = change.record.names[i]
        for R in summand.grammar.rules:
            assert q.solved_charge[names[R]] == pytest.approx(summand.solved_charge[R], rel=1e-10)
        assert_same(Select(change.record, i).apply(q).priced, summand)
    assert_same(change.undo().priced, p)
    assert_same(scfg.union(p, p2, p3, start_shares=q.shares.row(q.grammar.start)).priced, q)
    law = Union([p2, p3]).apply(p, Law()).priced
    np.testing.assert_allclose(law.shares.array, Union([p2, p3]).apply(p).priced.shares.array, rtol=1e-9)
    with pytest.raises(Refused, match="mixture or start shares"):  # never ignored
        Union([p2, p3], mixture=[0.2, 0.3, 0.5]).apply(p, Law())


def test_union_law_is_the_mixture():
    """VII.24(c): the law from the fresh start is Σ ν_i (law of G_i), one root node prepended."""
    p1 = right_linear().price(shares={"S": [1.3, 0.7]})
    p2 = branching().price()
    nu = [0.4, 0.6]
    change = Union([p2], mixture=nu).apply(p1)
    q, names = change.priced, change_names(change.record)
    for d in upto(q.grammar, 5):
        i = d.production.index
        summand = (p1, p2)[i]
        inner = [summand.probabilities[(names[i][n.production.rule], n.production.index)]
                 for n in d.children[0].nodes()]
        assert probability(q, d) == pytest.approx(nu[i] * float(np.prod(inner)), rel=1e-9)


def change_names(record):
    """Per summand, the union's rule name → the summand's own."""
    return [{new: old for old, new in m.items()} for m in record.names]


def test_union_refusals():
    p = right_linear().price()
    with pytest.raises(Refused, match="one charge family"):
        scfg.union(p, branching().price(UnitCharge()))
    with pytest.raises(Refused, match="give new_charge"):
        scfg.union(p.recharge({("S", 0): 0.1}), p.recharge({("S", 0): 0.1}))


def test_composition_keeps_the_second_grammar_and_cutting_returns_the_first():
    """VII.24(e): G_1[X := s_2] is admissible, G_2 keeps its pricing, orphans of X are pruned; the cut
    reinstates X and the rules pruned with it at their recorded rows (VII.38(e))."""
    g1 = Grammar.from_text('''
        E -> E "+" T | T
        T -> "(" E ")" | V
        V -> "x" | W
        W -> "w1" | "w2"
    ''')
    p1 = g1.price(shares={"V": [1.5, 0.5], "W": [0.3, 1.7], "E": [0.8, 1.2]})
    p2 = branching().price(shares={"S": [0.9, 1.1]})
    change = scfg.compose(p1, p2, "V")
    q = change.priced
    assert "V" not in q.grammar.rules and "W" not in q.grammar.rules
    assert q.grammar.rule("T")[1].refs == ("S",)
    np.testing.assert_allclose(q.probabilities.row("S"), p2.probabilities.row("S"), rtol=1e-10)
    assert q.solved_charge["S"] == pytest.approx(p2.solved_charge["S"])
    assert_same(change.undo().priced, p1)
    with pytest.raises(Refused, match="no law-keeping"):
        Compose(p2, "V").apply(p1, Law())
    with pytest.raises(Refused, match="must not be the start"):
        scfg.compose(p1, p2, "E")


G1 = 'S -> "a" S | "b"'
G2 = 'T -> T T | "c"'


# -- union: an explicit mixture or start shares is honoured or refused, never ignored -----------------


@pytest.mark.parametrize("mixture", [(0.9, 0.1), (0.1, 0.9)])
def test_union_mixture_is_honoured_at_a_base(mixture):
    p1, p2 = FlatBase().build(Grammar.from_text(G1)), FlatBase().build(Grammar.from_text(G2))
    q = union(p1, p2, mixture=mixture).priced
    np.testing.assert_allclose(q.probabilities.row(q.grammar.start), mixture, rtol=1e-10)
    # the summands' rows follow the base recomputed on the union skeleton
    rebuilt = FlatBase().build(q.grammar)
    np.testing.assert_allclose(q.probabilities.row("S"), rebuilt.probabilities.row("S"), rtol=1e-10)


def test_union_start_shares_are_honoured_at_a_base():
    p1, p2 = FlatBase().build(Grammar.from_text(G1)), FlatBase().build(Grammar.from_text(G2))
    q = union(p1, p2, start_shares=(1.8, 0.2)).priced
    assert q.shares.row(q.grammar.start).tolist() == pytest.approx([1.8, 0.2])


@pytest.mark.parametrize("policy", [Equal(), Law(), Given(lambda g: None)])
def test_union_mixture_or_start_shares_refused_under_other_policies(policy):
    q1, q2 = Grammar.from_text(G1).price(), Grammar.from_text(G2).price()
    with pytest.raises(Refused, match="mixture or start shares"):
        union(q1, q2, mixture=(0.9, 0.1), shares=policy)
    with pytest.raises(Refused, match="mixture or start shares"):
        union(q1, q2, start_shares=(1.8, 0.2), shares=policy)


def test_union_compares_families_by_type_and_parameters():
    """Two instances of one family class (not a dataclass) are one family."""

    class Tokens(scfg.DataCharge):
        def __init__(self, weight):
            self.weight = weight

        def of(self, content):
            return 1.0 + self.weight * len(content.tokens)

    g = Grammar.from_text('S -> S "a" | "b"')
    h = Grammar.from_text('T -> "c" T | "d"')
    joined = scfg.union(g.price(Tokens(0.5)), h.price(Tokens(0.5)))
    assert joined.priced.spectral_radius() < 1
    with pytest.raises(Refused, match="one charge family"):
        scfg.union(g.price(Tokens(0.5)), h.price(Tokens(0.25)))


def test_union_law_under_fixed_charges_is_keeps_vector():
    """VII.D20 (union row) and VII.24(a),(c): LAW for a union is "the same vector" as KEEP's at every charge, under
    fixed positive charges too, the fresh start productions taking the caller's `new_charge` values γ°_i."""
    g1, g2 = right_linear(), expression()
    p1 = g1.price(np.linspace(1.0, 2.0, len(g1.productions)), shares=random_shares(g1, 3))
    p2 = g2.price(np.linspace(0.5, 1.5, len(g2.productions)))
    fresh = {}

    def new_charge(prod):
        return fresh.setdefault(prod.key, 0.7 + 0.4 * len(fresh))

    keep = Union([p2]).apply(p1, new_charge=new_charge)
    law = Union([p2]).apply(p1, Law(), new_charge=new_charge)
    assert keep.charging == law.charging == "fixed"
    np.testing.assert_allclose(law.priced.charge.array, keep.priced.charge.array, rtol=0)
    np.testing.assert_allclose(law.priced.shares.array, keep.priced.shares.array, rtol=1e-9)
    np.testing.assert_allclose(law.priced.probabilities.array, keep.priced.probabilities.array, rtol=1e-9)
