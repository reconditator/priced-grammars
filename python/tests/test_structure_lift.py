"""LIFT (VII.D7; G32, G84; `structure/lift.py`): blocks, chain lifts, the ceiling."""

import pytest
from structure_oracle import assert_same, random_shares

from grammars import BATTERY, costs
from scfg import Grammar, Refused
from scfg.structure import Block, Law, Lift, equal_share_radius

# -- LIFT (VII.D7; G32, G84) -----------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_lift_carries_its_block_and_is_undone_by_masking(make):
    g = make()
    p = g.price(shares=random_shares(g, 5))
    d = next(d for d in p.sample(50, seed=7) if d.children)
    block = Block.from_derivation(d, depth=1)
    change = p.lift(block)
    q = change.priced
    (key,) = change.record.lifted
    lifted = q.grammar.production(*key)
    assert change.correspondence[key] == ()
    frontier, ref = [], 0
    for symbol in d.production.body:
        if isinstance(symbol, str):
            frontier.append(symbol)
        else:
            frontier += list(d.children[ref].production.body)
            ref += 1
    assert list(lifted.body) == frontier
    assert lifted.cost == pytest.approx(d.production.cost + sum(c.production.cost for c in d.children))
    assert q.charge[key] == pytest.approx(1 + lifted.cost)  # the step charge on its own content
    # admitted at share one; the old row keeps its shares (it sums to n_R, so the rescale is one)
    assert q.shares[key] == pytest.approx(1.0)
    for r in g.rule(block.rule):
        assert q.shares[r.key] == pytest.approx(p.shares[r.key])
    assert_same(change.undo().priced, p)
    assert equal_share_radius(q) < 1
    with pytest.raises(Refused, match="no law-keeping share vector"):
        change.change.apply(p, Law())


def test_lift_is_refused_under_a_fixed_charge():
    p = costs().price().recharge({("E", 0): 0.2})
    d = next(d for d in p.sample(50, seed=1) if d.children)
    with pytest.raises(Refused, match="is new"):
        p.lift(Block.from_derivation(d, depth=1))


def test_lift_ceiling_witness():
    """VII.40(c): lifting the chain blocks of orders 2..L on s → s | e adds L − 1 stays; the radius at
    equal shares stays below one but rises with L (no equal_share_radius across all lifts)."""
    g = Grammar.from_text('s -> s | "e"')
    p = g.price()
    def stays(order):
        block = Block(("s", 0))
        for _ in range(order - 1):
            block = Block(("s", 0), {0: block})
        return block

    radii = [equal_share_radius(Lift([stays(k) for k in range(2, L + 1)]).apply(p).priced) for L in (2, 4, 8)]
    assert all(r < 1 for r in radii) and radii == sorted(radii)


# -- chain lifts reduce to their base fragment (VII.7(d)) ---------------------------------------------


def test_chain_blocks_with_one_expansion_are_one_production():
    p = Grammar.from_text('s -> "a" s | "b"').price()
    first = p.lift(Block(("s", 0), {0: Block(("s", 1))}))           # s -> a b
    chain = Block(("s", 0), {0: Block(("s", 2))})                     # a, then the lifted "a b"
    base = Block(("s", 0), {0: Block(("s", 0), {0: Block(("s", 1))})})  # the base fragment a a b
    second = first.priced.lift([chain, base], through=first)
    bodies = [q.body for q in second.priced.grammar.rule("s")]
    assert bodies.count(("a", "a", "b")) == 1 and second.record.lifted == (("s", 3),)
    assert first.priced.lift(Block(("s", 0), {0: Block(("s", 1))}), through=first).record.lifted == ()
    third = second.priced.lift(Block(("s", 0), {0: Block(("s", 3))}), through=second)
    assert third.priced.grammar.rule("s")[-1].body == ("a", "a", "a", "b")
    assert second.undo().priced.grammar == first.priced.grammar


def test_equal_share_radius_is_the_radius_at_equal_shares():
    p = Grammar.from_text('s -> "a" s | "b" | s s').price()
    assert equal_share_radius(p) == pytest.approx(p.with_shares(None).spectral_radius())


@pytest.mark.parametrize("L", [2, 3, 4, 8])
def test_selection_radius_is_the_selection_bound(L):
    """VII.40′(a): `ρ(M) ≤ κ(G[ℬ], m) ≤ ρ_sel(G[ℬ], m) < 1`; `selection_radius` is `ρ_sel` (I.D15), the charge not
    read. On W-VII.40(c) (`s → ⟨s⟩ | e`, the chain blocks of orders 2..L) at equal shares `ρ_sel = L/(L + 1)`, above
    the radius `ρ(M)` at the unit charge; at a share vector given it agrees with the policy-iteration route."""
    import numpy as np
    from witnesses import W_VII_40_c

    from scfg import UnitCharge
    from scfg.moves.mixing import selection_bound
    from scfg.structure import Equal, selection_radius

    for charge in (None, UnitCharge()):
        q = W_VII_40_c.grammar().price(charge=charge).lift(W_VII_40_c.blocks(L), shares=Equal()).priced
        rho_sel = selection_radius(q)
        assert rho_sel == pytest.approx(W_VII_40_c.selection_bound(L), rel=1e-12)
        assert q.spectral_radius() <= rho_sel + 1e-12 and rho_sel < 1
    m = q.grammar.n[q.grammar.prod_rule] * np.linspace(1.0, 2.0, len(q.grammar.productions))
    m = m / np.bincount(q.grammar.prod_rule, m)[q.grammar.prod_rule] * q.grammar.n[q.grammar.prod_rule]
    assert selection_radius(q, m) == pytest.approx(selection_bound(q.grammar, m).value, rel=1e-9)
    assert q.with_shares(m).spectral_radius() <= selection_radius(q, m) + 1e-12
