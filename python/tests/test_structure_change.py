"""The shared act of a structure change (`structure/change.py`): a grammar at a base, the share
policies, the warm-started re-solve, how the new grammar is charged, `new_charge` under a fixed charge
(VII.D2, VII.D3, VII.D16; G32, G36, G78)."""

import numpy as np
import pytest
from structure_oracle import assert_same, attempt, random_shares

import scfg
from grammars import chain, costs, expression, mutual
from scfg import Grammar, Refused
from scfg.structure import Annotate, Block, Equal, Given, HeightAutomaton, Mask
from scfg.structure.product import product
from scfg.structure.union import union

# -- the shared act: policies, bases, refusals, warm start (G32, G36, G78) ---------------------------------


def test_a_grammar_at_a_base_is_handed_that_base_recomputed():
    g = costs()
    base = g.flat_base()
    change = base.mask([("F", 2)])
    rebuilt = scfg.FlatBase().build(change.priced.grammar)
    assert change.priced.base == scfg.FlatBase()
    assert_same(change.priced, rebuilt)
    assert_same(change.undo().priced, base)
    equal = Mask([("F", 2)]).apply(base, Equal()).priced
    assert equal.base is None and np.all(equal.shares.array == 1)


def test_given_shares_are_checked():
    p = costs().price()
    mask = Mask([("F", 2)])
    q = mask.apply(p, Given({"F": [1.5, 0.5]})).priced
    assert q.shares.row("F").tolist() == [1.5, 0.5]
    with pytest.raises(Refused, match="not a share vector"):
        mask.apply(p, Given({"F": [1.5, 1.5]}))


@pytest.mark.parametrize("make", [chain, costs, expression, mutual])
def test_warm_started_resolve_converges_to_the_new_fixed_point(make):
    """G36: each change's re-solve, warm-started from the carried solved charges, lands on the
    fixed point a cold solve finds."""
    g = make()
    p = g.price(shares=random_shares(g, 6))
    d = next(d for d in p.sample(50, seed=3) if d.children)
    changes = [p.duplicate(g.rules[-1], "ref"), Annotate({g.rules[-1]: 2}).apply(p),
               p.lift(Block.from_derivation(d, depth=1))]
    changes += [c for c in (attempt(lambda: p.mask([q.key])) for q in g.productions) if c is not None][:2]
    for change in changes:
        q = change.priced
        cold = q.grammar.price(q.family, q.shares.array)
        np.testing.assert_allclose(q.solved_charge.array, cold.solved_charge.array, rtol=1e-11)
        assert q.solution.residual < 1e-12


def test_apply_records_how_the_new_grammar_was_charged():
    """`Change.charging` is the family's `law_at_change`, or "fixed" for a carried fixed charge."""
    from scfg.families import DiversityCharge

    g = Grammar.from_text('S -> S S | "a" | "b"')
    assert g.price().mask([("S", 2)]).charging == "carried"
    assert g.price().recharge({("S", 0): 0.3}).mask([("S", 2)]).charging == "fixed"
    cut = g.price(DiversityCharge()).mask([("S", 2)])
    assert cut.charging == "re-based" and cut.priced.cut


G1 = 'S -> "a" S | "b"'
G2 = 'T -> T T | "c"'


# -- fixed charges: new productions take `new_charge` or the change is refused ----------------------------


def test_new_charge_under_a_fixed_charge():
    pf = Grammar.from_text('s -> "a" s | "b" | s s').price(np.array([1.0, 2.0, 1.5]))
    block = Block(("s", 0), {0: Block(("s", 1))})
    with pytest.raises(Refused, match="give new_charge"):
        pf.lift(block)
    lifted = pf.lift(block, new_charge={("s", 3): 2.5}).priced
    assert lifted.charge.array.tolist() == [1.0, 2.0, 1.5, 2.5]
    with pytest.raises(Refused, match="give new_charge"):
        pf.constrain(HeightAutomaton(3))
    c = pf.constrain(HeightAutomaton(3), new_charge=lambda q: 1.0).priced
    assert c.charge[(c.grammar.start, 0)] == 1.0
    f = pf.factor(("s", 2), [0], new_charge=lambda q: 1.0).priced
    assert np.all(f.charge.array > 0)
    with pytest.raises(Refused, match="no positive value"):
        pf.lift(block, new_charge={("s", 3): 0.0})
    q1, q2 = (Grammar.from_text(t).price(np.ones(2)) for t in (G1, G2))
    u = union(q1, q2, new_charge={("union*", 0): 1.0, ("union*", 1): 1.0}).priced
    assert u.charge.array.tolist() == [1.0, 1.0, 1.0, 1.0, 1.0, 1.0]
    assert product(pf, pf).priced.charge.array.tolist() == [2.0, 4.0, 3.0]  # G77: the charges add


def _factor_then_group():
    from scfg.structure import Factor, Group, Steps
    g = Grammar.from_text('s -> a b | a | b\na -> "x" | "y"\nb -> "z" | "w"')
    return g.price(shares={"s": [1.5, 1.0, 0.5]}), Steps((Factor(("s", 0), [0]), Group("s", [1, 2])))


def test_a_composite_at_given_hands_on_the_callers_vector_on_the_final_skeleton():
    """VII.42(a): "GIVEN hands on the caller's vector exactly when it is a share vector and is refused otherwise";
    VII.D23: a composite is a recorded change "whose KEEP hands the first change's KEEP vector to the second". The
    composite at GIVEN runs Factor at KEEP and Group at the caller's vector on the final skeleton."""
    from scfg.structure import Keep
    p, st = _factor_then_group()
    kept = st.apply(p, Keep())
    g2 = kept.priced.grammar
    m = random_shares(g2, 3)
    got = st.apply(p, Given(m))
    assert got.priced.grammar == g2
    np.testing.assert_allclose(got.priced.shares.array, m, rtol=1e-12)
    # the intermediate step ran at KEEP: its result is the KEEP composite's first step
    assert_same(got.steps[0].priced, kept.steps[0].priced)
    with pytest.raises(Refused):
        st.apply(p, Given(np.ones(len(g2.productions) + 1)))
    eq = st.apply(p, Equal())
    np.testing.assert_allclose(eq.priced.shares.array, 1.0)
    assert_same(eq.steps[0].priced, kept.steps[0].priced)


def test_a_composite_at_law_offers_the_second_legs_law_vector_and_round_trips():
    """VII.42′: "when both legs offer a law vector, the composite offers one — the second leg's law vector taken at
    the first leg's — and a round trip at LAW that returns m on each leg returns m for the composite"
    (`RecordedChange.compLaw`, `compLaw_roundTrip_law`). The composite's law is the old law carried twice."""
    from scfg.structure import Law
    p, st = _factor_then_group()
    c = st.apply(p, Law())
    two = st.changes[1].apply(st.changes[0].apply(p, Law()), Law())
    assert_same(c.priced, two.priced)
    np.testing.assert_allclose(c.undo(Law()).priced.shares.array, p.shares.array, rtol=1e-9)
