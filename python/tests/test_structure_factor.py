"""FACTOR (VII.D15, VII.27; G60; `structure/factor.py`)."""

import numpy as np
import pytest
from structure_oracle import (
    assert_same,
    assert_sizes_shift,
    bounded_derivations,
    probability,
    productions_with_refs,
    random_shares,
    upto,
    uses,
)

import scfg
from grammars import BATTERY, acyclic, costs, expression
from scfg import DataCharge, Grammar, Refused
from scfg.structure import Equal, Factor, Law

# -- FACTOR (VII.D15, VII.27; G60) ---------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_factor_adds_one_node_per_use_and_inlining_undoes_it(make):
    """VII.27(a): never refused, one node added per use of the factored production; VII.37(a),(b):
    the round trip at KEEP and at LAW returns the priced grammar, at EQUAL the grammar at equal shares."""
    g = make()
    p = g.price(shares=random_shares(g, 11))
    for q in productions_with_refs(g):
        for moved in {(0,), tuple(range(len(q.refs)))}:
            change = p.factor(q.key, moved)
            new = change.priced.grammar
            assert len(new.rules) == len(g.rules) + 1
            assert_sizes_shift(g, new, lambda d: uses(d, q.key), 6)
            assert_same(change.undo().priced, p)
            assert_same(change.undo(Equal()).priced, g.price())
            law = Factor(q.key, moved).apply(p, Law())
            assert_same(law.undo(Law()).priced, p)


@pytest.mark.parametrize("make", [acyclic, costs, expression])
def test_factor_at_law_carries_every_derivation(make):
    """LAW: each derivation keeps its probability across the bijection (sizes shifted by the uses)."""
    g = make()
    p = g.price(shares=random_shares(g, 12))
    q = productions_with_refs(g)[0]
    new = Factor(q.key, [0]).apply(p, Law()).priced
    for n in range(1, 6):
        want = sorted(probability(p, d) for d in upto(g, 6) if d.size + uses(d, q.key) == n)
        got = sorted(probability(new, d) for d in bounded_derivations(new.grammar, n))
        np.testing.assert_allclose(got, want, rtol=1e-9)


def test_factor_keep_rule_and_charges():
    """VII.D20: the factored production keeps the share, the fresh one has share one; VII.27(b): under
    the step charge the factored production keeps its charge, the fresh one is charged one step."""
    g = costs()
    p = g.price(shares=random_shares(g, 13))
    change = p.factor(("E", 0), [0, 1])
    q = change.priced
    assert q.grammar.rule("E")[0].refs == ("E_f",) and q.grammar.rule("E_f")[0].refs == ("E", "T")
    assert q.charge[("E", 0)] == pytest.approx(p.charge[("E", 0)])
    assert q.charge[("E_f", 0)] == pytest.approx(1.0)
    assert q.shares[("E_f", 0)] == 1.0
    assert q.shares[("E", 0)] == pytest.approx(p.shares[("E", 0)])
    assert change.correspondence[("E", 0)] == () and change.correspondence[("E", 1)] == (("E", 1),)


class RefCountCharge(DataCharge):
    """A data charge reading the number of references: `1 + cost + ref_count` (VII.27(b)'s witness family)."""

    def of(self, content):
        return 1.0 + content.cost + content.ref_count


def test_factor_ref_count_witness():
    """VII.27(b): on L → L L | ℓ, moving both references, the charge 1 + surcharge + number of references is 3 at
    p and 2 at the factored production (the hypothesis cannot be dropped)."""
    p = Grammar.from_text('L -> L L | "l"').price(RefCountCharge())
    q = p.factor(("L", 0), [0, 1]).priced
    assert p.charge[("L", 0)] == 3.0 and q.charge[("L", 0)] == 2.0


def test_factor_refused_under_a_fixed_charge_and_bad_refs():
    p = costs().price().recharge({("E", 0): 0.2})
    with pytest.raises(Refused, match="is new"):
        p.factor(("E", 0), [0])
    with pytest.raises(scfg.InvalidArgument):
        costs().price().factor(("F", 1), [0])
