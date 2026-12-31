"""PRODUCT of two grammars (VII.D19, VII.34; G77; `structure/product.py`)."""

from dataclasses import dataclass

import numpy as np
import pytest
from structure_oracle import assert_same, bounded_derivations, probability, random_shares

import scfg
from grammars import BATTERY
from scfg import Grammar, Refused, UnitCharge
from scfg.charge import DataCharge, StepCharge
from scfg.enumeration import Canonical
from scfg.structure import Given, GrammarProduct, Law, Synchronisation, synchronisation_probability

# -- PRODUCT (VII.D19, VII.34; G77) ------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
@pytest.mark.parametrize("family", [None, UnitCharge()])
def test_product_with_itself_prices_as_the_grammar(make, family):
    """VII.34(b) witness: along the identity the product of G with itself is G up to renaming, with
    twice the charge (the charges add, G5), so it prices exactly as G at every share vector under a data-charge family;
    the derivations are the synchronised pairs (one per derivation of G); re-rooting returns G."""
    g = make()
    m = random_shares(g, 61)
    p = g.price(family, m)
    change = scfg.product(p, p, shares=Given(m))
    q = change.priced
    assert len(q.grammar.productions) == len(g.productions)
    np.testing.assert_allclose(q.probabilities.array, p.probabilities.array, rtol=1e-9)
    np.testing.assert_allclose(q.charge.array, 2 * p.charge.array, rtol=1e-12)
    for n in range(1, 6):
        assert Canonical(q.grammar).count(n) == Canonical(g).count(n)
    assert_same(change.undo().priced, p)


SYNC_1 = Grammar.from_text('S -> "a" S | S S | "b"')


SYNC_2 = Grammar.from_text('T -> "c" T | T T | "d" | "e"')


SYNC = Synchronisation([(("S", 0), ("T", 0)), (("S", 1), ("T", 1), (1, 0)), (("S", 2), ("T", 2)),
                        (("S", 2), ("T", 3))])


def test_product_projections_and_the_product_of_experts():
    """VII.34(a): the product's derivations are the synchronised pairs; VII.34(c): at LAW every product
    derivation has probability P₁(τ₁) P₂(τ₂) / Z, Z the synchronisation probability."""
    p1 = SYNC_1.price(shares={"S": [1.2, 0.5, 1.3]})
    p2 = SYNC_2.price(shares={"T": [0.7, 1.1, 1.6, 0.6]})
    change = GrammarProduct(p2, SYNC)
    law = change.apply(p1, Law()).priced
    _, pairs = change.build(SYNC_1)
    Z = synchronisation_probability(p1, p2, SYNC)
    for n in range(1, 6):
        pair_count = sum(2 ** uses_of_leaves(d) for d in bounded_derivations(SYNC_1, n))
        got = bounded_derivations(law.grammar, n)
        assert len(got) == pair_count
        for d in got:
            P1 = np.prod([p1.probabilities.array[pairs[law.grammar.production_positions[x.production.key]][0]]
                          for x in d.nodes()])
            P2 = np.prod([p2.probabilities.array[pairs[law.grammar.production_positions[x.production.key]][1]]
                          for x in d.nodes()])
            assert probability(law, d) == pytest.approx(P1 * P2 / Z, rel=1e-9)
    assert law.charge[(law.grammar.start, 2)] == pytest.approx(p1.charge[("S", 2)] + p2.charge[("T", 2)])


def uses_of_leaves(d) -> int:
    return sum(1 for node in d.nodes() if node.production.key == ("S", 2))


def test_product_refused_when_no_synchronised_pair_exists():
    p1 = SYNC_1.price()
    with pytest.raises(Refused, match="no synchronised pair"):
        GrammarProduct(SYNC_2.price(), Synchronisation([(("S", 0), ("T", 0))])).apply(p1)
    with pytest.raises(scfg.InvalidArgument, match="not synchronised"):
        GrammarProduct(SYNC_2.price(), Synchronisation([(("S", 0), ("T", 2))])).apply(p1)


@dataclass(frozen=True)
class SquaredCost(DataCharge):
    """A data family that is not the step charge: `φ = 1 + cost²`."""

    def of(self, content):
        return 1.0 + content.cost ** 2


def test_product_charge_is_the_sum_at_the_step_charge():
    """VII.34(b)/D24 (i): at the step charge the sum equals the step charge of the pair data."""
    p1, p2 = SYNC_1.price(shares={"S": [1.2, 0.5, 1.3]}), SYNC_2.price(shares={"T": [0.7, 1.1, 1.6, 0.6]})
    q = GrammarProduct(p2, SYNC).apply(p1).priced
    _, pairs = GrammarProduct(p2, SYNC).build(SYNC_1)
    assert isinstance(q.family, StepCharge)
    np.testing.assert_allclose(q.charge.array, [p1.charge.array[a] + p2.charge.array[b] for a, b in pairs])
    np.testing.assert_allclose(q.charge.array, [1.0 + p.cost for p in q.grammar.productions])


def test_product_charge_is_the_sum_under_a_non_step_data_family():
    """VII.34(b)/D24 (ii): under a data family phi the pair is charged phi1(p1) + phi2(p2), not phi(1 + c1 + c2);
    the two factors may sit at different families."""
    S, T = scfg.Ref("S"), scfg.Ref("T")
    g1 = Grammar({"S": [(["a", S], {"cost": 2.0}), ([S, S], {"cost": 1.0}), (["b"], {"cost": 3.0})]})
    g2 = Grammar({"T": [(["c", T], {"cost": 1.0}), ([T, T], {"cost": 2.0}), (["d"], {"cost": 5.0}),
                        (["e"], {"cost": 4.0})]})
    phi = SquaredCost()
    for fam1, fam2 in [(phi, phi), (phi, StepCharge()), (UnitCharge(), phi)]:
        p1, p2 = g1.price(fam1), g2.price(fam2)
        change = GrammarProduct(p2, SYNC)
        q = change.apply(p1).priced
        _, pairs = change.build(g1)
        np.testing.assert_allclose(q.charge.array, [p1.charge.array[a] + p2.charge.array[b] for a, b in pairs])
        if fam1 == fam2 == phi:
            data = [phi.of(p.content) for p in q.grammar.productions]  # phi(1 + c1 + c2) on the pair data
            assert not np.allclose(q.charge.array, data)


def test_self_product_prices_as_the_grammar_under_a_non_step_family():
    """VII.34(b)/G5 (iii): along the identity the product of G with itself prices as G (same rows), charge 2 gamma."""
    for make in BATTERY:
        g = make()
        m = random_shares(g, 67)
        p = g.price(SquaredCost(), m)
        q = scfg.product(p, p, shares=Given(m)).priced
        np.testing.assert_allclose(q.probabilities.array, p.probabilities.array, rtol=1e-9)
        np.testing.assert_allclose(q.charge.array, 2 * p.charge.array, rtol=1e-12)


def test_a_fixed_charge_on_a_cut_pricing_is_priced_on_the_products_cut():
    """VII.D3 / VII.D32: a fixed positive charge on a cut pricing (a re-charged Diversity base) is carried as the sum
    of the factors' charges and, like every change's fixed charge (`StructureChange.charge_plan` keeps `cut`), the
    product is priced on its cut."""
    from scfg.families import DiversityCharge
    from scfg.structure import Equal
    from scfg.structure.product import product
    g = Grammar.from_text('S -> S S | "a" | "b"')
    pc = g.price(DiversityCharge()).recharge({("S", 0): 0.3})
    assert pc.cut and pc.family is None
    c = product(pc, pc, shares=Equal())
    assert c.charging == "fixed" and c.priced.cut
    assert sorted(c.priced.charge.array) == pytest.approx(sorted(2 * pc.charge.array), rel=1e-12)
