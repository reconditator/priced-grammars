"""The caller's surface of MEASURE: thin methods on PricedGrammar, name-keyed results, records."""

import dataclasses

import numpy as np
import pytest

import scfg
from grammars import BATTERY, costs, mutual
from scfg import measure


@pytest.mark.parametrize("make", BATTERY)
def test_methods_delegate_to_the_functions(make):
    g = make()
    p = g.price()
    q = g.price(charge=scfg.UnitCharge())
    assert p.visits() == measure.visits(p)
    assert p.expected_size() == measure.expected_size(p)
    assert np.array_equal(p.charge_mean().array, measure.charge_mean(p).array)
    assert np.array_equal(p.charge_variance().array, measure.charge_variance(p).array)
    assert p.entropy() == measure.entropy(p)
    assert p.diversity() == measure.diversity(p)
    assert p.collision_probability() == measure.collision_probability(p)
    assert p.discovery_exponent() == measure.discovery_exponent(p)
    assert p.divergence(q) == measure.divergence(p, q)
    unit = scfg.UnitCharge()
    assert p.cross_read(unit).total_residual == measure.cross_read(p, unit).total_residual


def test_results_are_keyed_by_names():
    p = costs().price()
    assert set(p.visits()) == {"E", "T", "F"}
    assert p.visits()["E"] >= 1.0  # the start, plus its re-entries
    t = measure.production_visits(p)
    assert set(t) == {q.key for q in p.grammar.productions}
    assert t.row("F").shape == (3,)
    assert isinstance(p.entropy(), float) and isinstance(p.discovery_exponent(), float)
    with pytest.raises(scfg.UnknownName):
        p.visits("nope")


def test_any_rule_is_a_start():
    p = mutual().price()
    assert p.visits("B")["B"] >= 1.0 and p.visits("B")["A"] > 0
    assert p.entropy("B") == pytest.approx(measure.entropy_ledger(p)["B"])
    assert p.expected_size("B") == pytest.approx(measure.statistic_mean(p, "size")["B"])


def test_records_are_frozen():
    p = costs().price()
    reading = p.cross_read(scfg.UnitCharge())
    with pytest.raises(dataclasses.FrozenInstanceError):
        reading.start = "T"
    for record in (measure.divergence_criterion(p), measure.infer_charge(p),
                   measure.max_entropy(p.grammar, 10.0)):
        with pytest.raises(dataclasses.FrozenInstanceError):
            setattr(record, dataclasses.fields(record)[0].name, None)
