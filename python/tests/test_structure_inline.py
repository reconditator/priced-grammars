"""INLINE, UNINLINE and unit elimination (VII.D18, VII.33, VII.41; G76; `structure/inline.py`)."""

from collections import Counter

import numpy as np
import pytest
from structure_oracle import (
    assert_same,
    bounded_derivations,
    probability,
    productions_with_refs,
    random_shares,
    upto,
    uses,
)

import scfg
from grammars import BATTERY, branching, costs, expression, right_linear
from scfg import Grammar, Refused, UnitCharge
from scfg.enumeration import Canonical
from scfg.structure import Equal, Inline, Keep, Law, eliminate_units

# -- INLINE (VII.D18, VII.33, VII.41; G76) ------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_inline_removes_one_node_per_use_and_its_undo_returns(make):
    """VII.33(a): never refused; for X ≠ R one node fewer per use of p; VII.38(c): unmask then mask at
    KEEP returns the priced grammar; VII.33(b): LAW carries every derivation's probability."""
    g = make()
    p = g.price(shares=random_shares(g, 31))
    for q in productions_with_refs(g):
        for ref, X in enumerate(q.refs):
            change = p.inline(q.key, ref)
            assert_same(change.undo().priced, p)
            assert_same(change.undo(Equal()).priced, g.price())
            if q.rule == X:
                continue
            N = 4
            new = change.priced.grammar
            want = Counter(d.size - uses(d, q.key) for d in upto(g, 2 * N) if d.size - uses(d, q.key) <= N)
            assert Counter(d.size for d in upto(new, N)) == want
            law = Inline(q.key, ref).apply(p, Law()).priced
            for n in range(1, 4):
                want_p = sorted(probability(p, d) for d in upto(g, 2 * n) if d.size - uses(d, q.key) == n)
                got_p = sorted(probability(law, d) for d in bounded_derivations(new, n))
                np.testing.assert_allclose(got_p, want_p, rtol=1e-9)
            break


def test_inline_witnesses():
    """VII.33(b): inlining X in R → ⟨X⟩ | c, X → a | b at the unit charge moves the law from
    (1/6, 1/6, 2/3) to (1/3, 1/3, 1/3) at EQUAL; (1/2, 1/2, 2) carries it. VII.33(a): inlining R at
    R → ⟨R⟩ in R → ⟨R⟩ | e sends p(p(e)), three nodes, to two nodes."""
    p = Grammar.from_text('R -> X | "c"\nX -> "a" | "b"').price(UnitCharge())
    equal = Inline(("R", 0)).apply(p, Equal()).priced
    np.testing.assert_allclose(equal.probabilities.row("R"), [1 / 3] * 3)
    np.testing.assert_allclose(Inline(("R", 0)).apply(p, Law()).priced.shares.row("R"), [1 / 2, 1 / 2, 2])
    g = Grammar.from_text('R -> R | "e"')
    new = g.price().inline(("R", 0)).priced.grammar
    assert [q.refs for q in new.rule("R")] == [("R",), (), ()]
    assert Canonical(g).count(3) == 1 and Canonical(new).count(2) == 2  # p[p](e) and p[e](e) have two nodes


@pytest.mark.parametrize("make", [right_linear, expression, costs])
def test_factor_then_group_then_inline_compose(make):
    """G78's pairs at KEEP compose: factor, group and an inline, undone in reverse order."""
    g = make()
    p = g.price(shares=random_shares(g, 32))
    q = productions_with_refs(g)[0]
    first = p.factor(q.key, [0])
    second = first.priced.inline(q.key, 0)
    assert_same(second.undo().priced, first.priced)
    assert_same(first.undo().priced, p)


def test_unit_elimination_contracts_marked_nodes():
    """VII.41(a),(b): with an acyclic unit relation the iteration ends with no marked production, and
    the derivations correspond with one node fewer per marked node; VII.41(c): LAW at each step carries
    the law (each derivation keeps its probability)."""
    g = Grammar.from_text('''
        S -> A | "s" S
        A -> B | "a"
        B -> "b" A | "c"
    ''')
    marked = [("S", 0), ("A", 0)]
    p = g.price(shares=random_shares(g, 41))
    changes = eliminate_units(p, marked, Law())
    final = changes.steps[-1].priced
    assert all(len(q.refs) != 1 or q.body[0] != scfg.Ref("A") for q in final.grammar.rule("S"))
    N = 6
    def marked_uses(d):
        return sum(uses(d, k) for k in marked)
    want = Counter(d.size - marked_uses(d) for d in upto(g, 3 * N) if d.size - marked_uses(d) <= N)
    assert Counter(d.size for d in upto(final.grammar, N)) == want
    for n in range(1, 5):
        want_p = sorted(probability(p, d) for d in upto(g, 3 * n) if d.size - marked_uses(d) == n)
        got_p = sorted(probability(final, d) for d in bounded_derivations(final.grammar, n))
        np.testing.assert_allclose(got_p, want_p, rtol=1e-9)
    back = final
    for change in reversed(changes.steps):
        back = change.inverse().apply(back, Keep()).priced
    assert back.grammar == g


def test_unit_cycle_is_refused_with_the_witness_reason():
    """VII.41(d): R → ⟨R⟩ | a with the stay marked; and a two-rule unit cycle."""
    with pytest.raises(Refused, match="unit cycle is a stay"):
        eliminate_units(Grammar.from_text('R -> R | "a"'), [("R", 0)])
    with pytest.raises(Refused, match="A ▷ B ▷ A"):
        eliminate_units(Grammar.from_text('S -> A\nA -> B | "a"\nB -> A | "b"'), [("A", 0), ("B", 0)])
    with pytest.raises(scfg.InvalidArgument, match="with one reference"):
        eliminate_units(branching(), [("S", 0)])
