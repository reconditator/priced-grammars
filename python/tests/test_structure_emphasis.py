"""The emphasis of a change (VII.D16; VII.28(a)–(c), VII.7(e), the expansion-neutral emphasis)."""

import math

import numpy as np
import pytest
from structure_oracle import SMALL, attempt, productions_with_refs
from witnesses import W_VII_3_c, W_VII_7_g

import scfg
from grammars import BATTERY
from scfg import Grammar
from scfg.errors import Refused
from scfg.structure import Annotate, Block, Equal, Lift, expand, expansion_neutral_emphasis, recharge_emphasis


def _changes(p):
    g = p.grammar
    out = []
    for A in g.rules[1:]:
        out.append(attempt(lambda: p.duplicate(A, "parent")))
        out.append(attempt(lambda: Annotate({A: 2}).apply(p)))
    for q in productions_with_refs(g)[:2]:
        out.append(attempt(lambda: p.factor(q.key, [0])))
        out.append(attempt(lambda: p.inline(q.key, 0)))
    for R in g.rules:
        if len(g.rule(R)) >= 2:
            out.append(attempt(lambda: p.group(R, [0, 1])))
    for q in g.productions:
        out.append(attempt(lambda: p.mask([q.key])))
    out.append(attempt(lambda: p.constrain(scfg.structure.HeightAutomaton(4))))
    out.append(attempt(lambda: p.depth_limit(3)))
    return [c for c in out if c is not None]


@pytest.mark.parametrize("make", SMALL, ids=lambda m: m.__name__)
def test_data_charge_emphasis_vanishes(make):
    """VII.28(a): under a data-charge family `h ≡ 0` at every corresponding pair, for every change; the new
    productions report their charges."""
    p = make().price()
    changes = _changes(p)
    assert changes
    for change in changes:
        e = change.emphasis()
        assert e.vanishes(), (change, e.values)
        for key, value in e.new.items():
            assert value == pytest.approx(float(change.priced.charge[key]))
        assert set(e.values) | set(e.new) == set(change.correspondence)


def test_merge_image_reports_per_member_readings():
    """VII.D16: at a merge image the emphasis is one value when the members share a charge, else the per-member
    readings are reported (here under a fixed charge that differs between the members' productions)."""
    g = Grammar.from_text('s -> A B\nA -> "a" | "b"\nB -> "a" | "b"')
    p = g.price(charge=scfg.UnitCharge())
    e = p.merge().emphasis()
    assert e.vanishes() and not e.new
    fixed = g.price(charge=[1.0, 1.0, 2.0, 1.0, 2.0])
    change = scfg.structure.Merge([("A", "B")]).apply(fixed)
    e = change.emphasis()
    assert e.vanishes()  # the members' charges agree production by production
    reading = scfg.structure.change.emphasis_along({("X", 0): (("A", 0), ("A", 1))}, fixed.charge, {("X", 0): 2.0})
    assert reading.readings[("X", 0)] == pytest.approx((math.log(2.0), 0.0))
    with pytest.raises(Refused):
        reading[("X", 0)]


def test_recharge_instance_is_h():
    """VII.28(c): at the re-charge instance the emphasis is `h` itself, the unique `h` with `γ′ = γ·e^h`."""
    p = BATTERY[0]().price()
    rng = np.random.default_rng(3)
    h = {q.key: float(rng.normal()) for q in p.grammar.productions}
    q = p.recharge(h)
    e = recharge_emphasis(p, q)
    for key, value in h.items():
        assert e[key] == pytest.approx(value, abs=1e-12)
    assert np.allclose(p.charge.array * np.exp([e[k.key] for k in p.grammar.productions]), q.charge.array)


def test_locality_under_the_diversity_family():
    """VII.28(b), the Diversity family: the emphasis vanishes at every rule from which no altered rule is
    reachable; and the witness of VII.3(c): it is `ln(3/5)` at the replica of `s → ⟨T⟩`, above the altered
    component."""
    change = W_VII_3_c.change()
    e = change.emphasis()
    assert e[("s", 0)] == pytest.approx(W_VII_3_c.EMPHASIS, rel=1e-12)
    assert change.altered == {"R"}
    from scfg.families import DiversityCharge
    g = Grammar.from_text('s -> A B | "c"\nA -> "a" A | "x"\nB -> "b" | "d"\nC -> "k"')
    p = g.price(charge=DiversityCharge())
    change = Annotate({"B": 2}).apply(p, Equal())
    e = change.emphasis()
    for R in change.unaltered_rules():
        for q in change.priced.grammar.rule(R):
            assert e[q.key] == pytest.approx(0.0, abs=1e-12)
    assert "A" in change.unaltered_rules()


def test_lift_reports_the_new_charge_and_the_neutral_emphasis():
    """VII.28(c), the lift; VII.7(e), the expansion-neutral emphasis: the lifted production's charge is
    reported, the neutral emphasis is zero on inherited productions and puts the node sum on the lifted one,
    and re-charged by it every derivation's accumulated charge is its expansion's."""
    for make in SMALL:
        p = make().price()
        d = next((d for d in p.sample(80, seed=5) if d.size >= 3), None)
        if d is None:
            continue
        change = Lift(Block.from_derivation(d, depth=1)).apply(p)
        e = change.emphasis()
        (lifted,) = change.record.lifted
        assert e.new[lifted] == pytest.approx(float(change.priced.charge[lifted]))
        h = expansion_neutral_emphasis(change)
        gamma = {q.key: float(change.priced.charge[q.key]) for q in change.priced.grammar.productions}
        block_sum = sum(gamma[k] for k in scfg.structure.lift._block_nodes(change.record.fragments[lifted]))
        assert gamma[lifted] * math.exp(h[lifted]) == pytest.approx(block_sum)
        assert all(v == 0.0 for k, v in h.items() if k != lifted)
        neutral = {k: gamma[k] * math.exp(h[k]) for k in gamma}
        for t in change.priced.sample(40, seed=7):
            base = expand(change, t)
            assert t.accumulated_charge(neutral) == pytest.approx(base.accumulated_charge(gamma), rel=1e-12)
            if any(n.production.key == lifted for n in t.nodes()):
                assert t.accumulated_charge(gamma) < base.accumulated_charge(gamma)  # the step charge


def test_node_summed_charge_witness():
    """VII.7(g), witness: the lifted exit is charged 1 on the re-based skeleton; at the expansion-neutral
    emphasis it would be charged the node sum 3/2 and the two exits priced 3/2 : 1."""
    change = W_VII_7_g.lift()
    key = change.record.lifted[0]
    assert float(change.priced.charge[key]) == pytest.approx(W_VII_7_g.LIFTED_CHARGE)
    h = expansion_neutral_emphasis(change)
    assert h[key] == pytest.approx(W_VII_7_g.NEUTRAL_EMPHASIS, rel=1e-12)
    neutral = change.priced.recharge({key: h[key]})
    assert float(neutral.charge[key]) == pytest.approx(W_VII_7_g.NODE_SUM)
    row = neutral.probabilities.row("R")
    assert row[0] / row[2] == pytest.approx(W_VII_7_g.EXIT_RATIO, rel=1e-9)
