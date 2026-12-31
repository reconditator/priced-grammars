"""The automaton interface and the product skeleton: forgetting inverts lifting node for node, the
classes count the counting sequence, the product's size and refusals (V.30; `structure/automaton_product.py`)."""

import numpy as np
import pytest

from grammars import BATTERY, branching, mutual
from scfg import Grammar, Refused
from scfg.structure import Automaton, NodeCounter, product_skeleton


@pytest.mark.parametrize("make", BATTERY)
def test_forgetting_inverts_lifting_node_for_node(make):
    g = make()
    product = product_skeleton(g, NodeCounter(5))
    p = g.price()
    for d in p.sample(40, seed=2):
        up = product.lift(d)
        assert up.rule == product.grammar.start and up.size == d.size + 1
        assert product.forget(up) == d
        # the start production's class is the size, saturated at the frontier
        assert product.start_state[up.production.key] == min(d.size, 5)


@pytest.mark.parametrize("frontier", [1, 3, 6])
def test_product_classes_count_the_counting_sequence(frontier):
    """The derivations of (s, k) are exactly those of size k (k < 𝒥), or ≥ 𝒥 at the saturated class."""
    from scfg.enumeration import Canonical

    g = mutual()
    product = product_skeleton(g, NodeCounter(frontier))
    c = Canonical(g)
    cp = Canonical(product.grammar)
    for p in product.grammar.rule(product.grammar.start):
        k = product.start_state[p.key]
        name = p.refs[0]
        if k < frontier:
            assert cp.count(k, name) == c.count(k)
        else:
            assert sum(cp.count(n, name) for n in range(frontier, frontier + 6)) == sum(c.count(n) for n in range(frontier, frontier + 6))


def test_product_copies_content_and_renames_references():
    g = Grammar.from_text('S -> S "+" S [cost=0.5, label=plus] | "x"')
    product = product_skeleton(g, NodeCounter(3))
    for q in product.grammar.productions:
        origin = product.origin[q.key]
        if origin is None:
            assert q.refs and q.cost == 0 and all(isinstance(s, type(q.body[0])) for s in q.body)
            continue
        src = g.productions[origin]
        assert q.cost == src.cost and q.label == src.label
        assert [s for s in q.body if isinstance(s, str)] == [s for s in src.body if isinstance(s, str)]
        assert [product.rule_state[s][0] for s in q.refs] == list(src.refs)


def test_restriction_keeps_the_maps_aligned():
    g = branching()
    product = product_skeleton(g, NodeCounter(4))
    keep = np.array([product.origin[q.key] is None or q.rule != "S#4" for q in product.grammar.productions])
    small, positions = product.restricted(keep & np.array([product.start_state.get(q.key) != 4 for q in product.grammar.productions]))
    assert "S#4" not in small.grammar.rules
    for q, pos in zip(small.grammar.productions, positions):
        assert small.origin[q.key] == product.origin[product.grammar.productions[pos].key]


class Parity(Automaton):
    """Accepts derivations with an even number of nodes: a caller-supplied automaton."""

    states = (0, 1)

    def step(self, production, child_states):
        return (1 + sum(child_states)) % 2

    def accepts(self, state):
        return state == 0


def test_caller_supplied_automaton_with_rejecting_states():
    g = mutual()
    product = product_skeleton(g, Parity())
    assert [product.start_state[p.key] for p in product.grammar.rule(product.grammar.start)] == [0]
    priced = product.grammar.price()
    assert all(product.forget(d).size % 2 == 0 for d in priced.sample(30, seed=1))


def test_wide_production_count_is_states_to_the_references():
    g = Grammar.from_text('E -> E E E | "a"')
    product = product_skeleton(g, NodeCounter(4))
    # attainable states of E: 1, 4 (size 4 = 1 + 3 leaves) and the saturated class
    assert len(product.grammar.rule("E#4")) == 2 ** 3  # tuples over {1, 4} with 1 + Σ ≥ 4


def test_product_refuses_past_the_production_limit_with_the_count():
    g = Grammar.from_text('E -> E E E | "a"')
    with pytest.raises(Refused) as err:
        product_skeleton(g, NodeCounter(40), max_productions=1000)
    assert "productions" in str(err.value) and "limit 1000" in str(err.value)
    assert product_skeleton(g, NodeCounter(40), max_productions=None).grammar is not None
