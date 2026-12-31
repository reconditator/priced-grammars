"""CONSTRAIN and its reinstatement (VII.D10, VII.25, VII.29; G49; `structure/constrain.py`): the
conditional law, the acceptance probability, the keep rule over the declared state set."""

import numpy as np
import pytest
from structure_oracle import assert_same, probability, random_shares, upto

from grammars import BATTERY, acyclic, branching
from scfg import Grammar, Refused, UnitCharge
from scfg.structure import (
    Automaton,
    Constrain,
    Equal,
    HeightAutomaton,
    Keep,
    Law,
    NodeCounter,
    SizeWindow,
    acceptance_probability,
    rejection_sampler,
)
from scfg.structure.automaton import run

# -- CONSTRAIN (VII.D10, VII.25, VII.29; G49) ------------------------------------------------------------


class Yield(Automaton):
    """The yield as the state while it can still grow into "a" (a substring of it), else a dead state: a finite
    automaton accepting the yield "a"."""

    states = ("", "a", "~")

    def step(self, production, child_states):
        if "~" in child_states:
            return "~"
        kids = iter(child_states)
        y = "".join(s if isinstance(s, str) else next(kids) for s in production.body)
        return y if y in "a" else "~"

    def accepts(self, state):
        return state == "a"


def test_constrain_witness():
    """VII.25(e): s → ⟨T⟩ | ⟨U⟩, T → a | b, U → a at the unit charge, "yield = a": equal shares give
    (1/2, 1/2); the conditional is (1/3, 2/3), m_𝒜 = (2/3, 4/3)."""
    p = Grammar.from_text('s -> T | U\nT -> "a" | "b"\nU -> "a"').price(UnitCharge())
    keep = p.constrain(Yield(), shares=Equal()).priced
    np.testing.assert_allclose(keep.probabilities.row("s#a"), [1 / 2, 1 / 2])
    law = p.constrain(Yield(), shares=Law()).priced
    np.testing.assert_allclose(law.probabilities.row("s#a"), [1 / 3, 2 / 3])
    np.testing.assert_allclose(law.shares.row("s#a"), [2 / 3, 4 / 3])
    assert acceptance_probability(p, Yield()) == pytest.approx(3 / 4)


@pytest.mark.parametrize("make", BATTERY)
def test_constrain_by_a_size_window_is_the_conditional_law(make):
    """VII.25(b): forgetting states below the fresh root is a bijection onto the accepted derivations;
    VII.25(d): at LAW each has its base probability over P(accepted); VII.38(e): undone at KEEP."""
    g = make()
    p = g.price(shares=random_shares(g, 71))
    window = SizeWindow(2, 5)
    change = Constrain(window).apply(p, Law())
    q, product = change.priced, change.record.product
    accepted = [d for d in upto(g, 5) if d.size >= 2]
    mass = acceptance_probability(p, window)
    assert mass == pytest.approx(sum(probability(p, d) for d in accepted), rel=1e-9)
    images = upto(q.grammar, 6)
    assert sorted(product.forget(d).size for d in images) == sorted(d.size for d in accepted)
    assert {product.forget(d) for d in images} == set(accepted)
    for d in images:
        assert probability(q, d) == pytest.approx(probability(p, product.forget(d)) / mass, rel=1e-8)
    assert_same(Constrain(window).apply(p).undo().priced, p)


def test_constrain_refused_when_nothing_is_accepted():
    with pytest.raises(Refused, match="no derivation is accepted"):
        acyclic().price().constrain(SizeWindow(2, 2))
    with pytest.raises(Refused, match="no derivation is accepted"):
        Grammar.from_text('S -> A\nA -> "a"').price().constrain(HeightAutomaton(1))


def test_rejection_draws_one_over_the_acceptance_probability():
    """VII.29: the base draws to acceptance are geometric with mean 1/P(accepted)."""
    p = branching().price()
    window = SizeWindow(5, 9)
    mass = acceptance_probability(p, window)
    draw = rejection_sampler(p, window, seed=3)
    results = [draw() for _ in range(3000)]
    draws = np.array([r.draws for r in results])
    sd = np.sqrt((1 - mass) / mass ** 2 / len(draws))
    assert abs(draws.mean() - 1 / mass) < 5 * sd
    assert all(window.accepts(run(window, r.derivation)) for r in results)


# -- CONSTRAIN's keep reads a declared state set ---------------------------------------------------------


class Height(Automaton):
    """The height automaton with its state set given by the caller (None: not declared)."""

    def __init__(self, bound, states):
        self.inner = HeightAutomaton(bound)
        self._states = states

    @property
    def states(self):
        return self._states

    def step(self, production, child_states):
        return self.inner.step(production, child_states)

    def accepts(self, state):
        return self.inner.accepts(state)


class Listed(HeightAutomaton):
    """The height automaton declaring two states no derivation's height maps to."""

    @property
    def states(self):
        return (1, 2, "saturated", "unused", "unused2")


def test_constrain_keep_uses_the_declared_state_set():
    assert NodeCounter(3).states == range(1, 4)
    assert HeightAutomaton(2).states == (1, 2, "saturated") and SizeWindow(1, 3).states == range(1, 5)
    p = Grammar.from_text('s -> "a" | s | s s').price(shares={"s": [1.5, 0.5, 1.0]})
    declared = Constrain(HeightAutomaton(2)).apply(p).priced
    assert declared.shares.row("s#2").tolist() == pytest.approx([1.2, 0.8])  # 0.5/3 : 1/9, |𝒬| = 3
    listed = Constrain(Listed(2)).apply(p).priced   # declared |𝒬| = 5: 0.5/5 : 1/25
    assert listed.shares.row("s#2").tolist() == pytest.approx([2 * 0.1 / 0.14, 2 * 0.04 / 0.14])


def test_an_automaton_must_declare_its_states():
    """VII.D10: `𝒜 = (𝒬, δ_𝒜, F_𝒜)` with `𝒬` finite; KEEP reads `|𝒬|`, so `states` is required: an Automaton
    without it cannot be built, and one declaring None, a non-collection or too few states is refused."""

    class Bare(Automaton):
        def step(self, production, child_states):
            return 0

        def accepts(self, state):
            return True

    with pytest.raises(TypeError, match="states"):
        Bare()
    p = Grammar.from_text('s -> "a" | s | s s').price()
    with pytest.raises(Refused, match="declares no state set"):
        p.constrain(Height(2, None))
    with pytest.raises(Refused, match="not a finite collection"):
        p.constrain(Height(2, 3))
    with pytest.raises(Refused, match="reaches state 'saturated'"):
        p.constrain(Height(2, (1, 2)))
    same = Constrain(Height(2, (1, 2, "saturated"))).apply(p).priced.shares.array
    np.testing.assert_allclose(same, Constrain(HeightAutomaton(2)).apply(p).priced.shares.array)


# -- the constraint's reinstatement reads the current shares at KEEP -------------------------------------


def test_reinstating_a_constraint_reads_the_current_shares():
    p = Grammar.from_text('s -> "a" | s | s s').price(shares={"s": [1.5, 0.5, 1.0]})
    c = p.constrain(HeightAutomaton(3))
    np.testing.assert_allclose(c.undo().priced.shares.array, p.shares.array, rtol=1e-12)
    equal = c.priced.with_shares(np.ones(len(c.priced.grammar.productions)))
    back = c.inverse().apply(equal, Keep()).priced
    assert back.shares.array.tolist() == pytest.approx([1.0, 1.0, 1.0])  # copies differ: equal shares
    scaled = c.priced.with_shares({R: list(c.priced.shares.row(R)) for R in c.priced.grammar.rules})
    np.testing.assert_allclose(c.inverse().apply(scaled).priced.shares.array, p.shares.array, rtol=1e-12)
    d = p.depth_limit(3)
    moved = d.priced.with_shares(np.ones(len(d.priced.grammar.productions)))
    np.testing.assert_allclose(d.inverse().apply(moved).priced.shares.array, p.shares.array)  # recorded rows


def test_constrain_refused_when_a_window_holds_no_size():
    with pytest.raises(Refused, match="no derivation is accepted"):
        Grammar.from_text('s -> "a" | s s').price().constrain(SizeWindow(2, 2))  # odd sizes only


def test_constrain_twice_reads_the_second_automaton_on_the_constrained_grammar():
    """VII.D25 / VII.44: `Constrain(B)` applied to the Change of a constraint by A reads B on G_A (`read_on`), so it
    equals CONSTRAIN by `read_on(B, change)` on the bare priced grammar, and its acceptance probability is
    P(A and B) / P(A) (the product automaton's over A's), not the naive reading that counts the fresh root."""
    from scfg.structure import Constrain, HeightAutomaton, Law, ProductAutomaton, ReadOn, SizeWindow, read_on
    p = Grammar.from_text('s -> "a" | s "b" s').price()
    a, b = SizeWindow(1, 7), HeightAutomaton(3)
    first = p.constrain(a, shares=Law())
    auto = Constrain(b).apply(first, Law())
    explicit = first.priced.constrain(read_on(b, first), shares=Law())
    assert isinstance(auto.change.automaton, ReadOn)
    assert auto.priced.grammar == explicit.priced.grammar
    np.testing.assert_allclose(auto.priced.shares.array, explicit.priced.shares.array, rtol=1e-12)
    both = p.acceptance_probability(ProductAutomaton(a, b)) / p.acceptance_probability(a)
    assert first.priced.acceptance_probability(read_on(b, first)) == pytest.approx(both, rel=1e-10)
    from scfg import InvalidArgument
    with pytest.raises(InvalidArgument):
        read_on(read_on(b, first), first)


def test_priced_constrain_twice_is_constrain_by_the_product_automaton():
    """VII.44, VII.44(c): "CONSTRAIN twice is CONSTRAIN by the product automaton"; (a) "a derivation of `G_𝒜` from `s_𝒜` or from a
    copy `(R, q)` evaluates under `ℬ^𝒜` to the state its forgotten derivation ... takes under `ℬ`". On the bare priced
    grammar of a constraint made by `PricedGrammar.constrain`, `.constrain(ℬ)` reads ℬ on G_𝒜 (`read_on`): it equals
    `Constrain(ℬ).apply(change)` exactly, and at `Law()` its law is the product automaton's law pushed through the
    forgetting bijection (same entropy, one more fresh node in expectation); a re-pricing of the same skeleton reads
    the same way, as does the priced grammar of `Constrain(𝒜).apply(p)`; `literal=True` reads ℬ on G_𝒜's own
    productions (the fresh root counted)."""
    from scfg import measure
    from scfg.structure import ProductAutomaton, read_on
    p = Grammar.from_text('s -> "a" | s "b" s').price()
    a, b = SizeWindow(1, 7), HeightAutomaton(3)
    first = p.constrain(a, shares=Law())
    priced_route = first.priced.constrain(b, shares=Law())
    structure_route = Constrain(b).apply(first, Law())
    assert priced_route.priced.grammar == structure_route.priced.grammar
    np.testing.assert_allclose(priced_route.priced.shares.array, structure_route.priced.shares.array, rtol=1e-12)
    np.testing.assert_allclose(priced_route.priced.probabilities.array,
                               structure_route.priced.probabilities.array, rtol=1e-12)
    product = p.constrain(ProductAutomaton(a, b), shares=Law())
    assert measure.entropy(priced_route.priced) == pytest.approx(measure.entropy(product.priced), rel=1e-10)
    assert measure.expected_size(priced_route.priced) == pytest.approx(measure.expected_size(product.priced) + 1,
                                                                       rel=1e-10)
    both = p.acceptance_probability(ProductAutomaton(a, b)) / p.acceptance_probability(a)
    assert priced_route.priced.grammar == first.priced.constrain(read_on(b, first), shares=Law()).priced.grammar
    moved = first.priced.with_shares(np.ones(len(first.priced.grammar.productions)))
    assert moved.constrain(b).priced.grammar == structure_route.priced.grammar  # same skeleton, same reading
    literal = first.priced.constrain(b, shares=Law(), literal=True)
    assert literal.priced.grammar != structure_route.priced.grammar
    assert first.priced.acceptance_probability(read_on(b, first)) == pytest.approx(both, rel=1e-10)
    assert first.priced.acceptance_probability(b) != pytest.approx(both, rel=1e-6)  # the literal reading differs
    bare = Constrain(a).apply(p, Law()).priced  # made by `Constrain.apply`: composes the same way
    assert bare.constrain(b).priced.grammar == structure_route.priced.grammar
