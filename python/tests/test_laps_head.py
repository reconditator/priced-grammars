"""The head-exact repeat measure (V.D22, V.31(c)): the heavy head against the probability order and the enumerated
law, and the measure between the exact repeat fraction and the collision measure."""

import pathlib

import numpy as np
import pytest
from measure_oracle import enumerate_law, light_shares, probability

import scfg
from grammars import BATTERY, acyclic, branching, mutual, right_linear, ternary
from scfg.bases import DiversityBase, UnitBase
from scfg.enumeration.kbest import ProbabilityOrder
from scfg.errors import InvalidArgument
from scfg.sweep.laps import CollisionMeasure, HeadExactMeasure, heavy_head

GRAMMARS = pathlib.Path(__file__).resolve().parent.parent / "grammars"
CYCLIC = [m for m in BATTERY if m is not acyclic]
BASES = {"unit": UnitBase, "diversity": DiversityBase}
K = 50


def load(name):
    return scfg.Grammar.load(str(GRAMMARS / f"{name}.json"))


def assert_first_masses(q, k=K):
    """The first `k` masses of the head are those of the probability order, heaviest first."""
    head = heavy_head(q, 0.0, k)
    order = ProbabilityOrder.of(q).first(k)
    expected = np.sort([probability(q, d) for d in order])[::-1]
    assert len(head) == len(order) and np.all(np.diff(head.masses) <= 0)
    np.testing.assert_allclose(head.masses, expected, rtol=1e-9)
    np.testing.assert_allclose(head.mass(q), head.masses, rtol=1e-9)  # the counts re-price the head
    assert len(set(head.derivations)) == len(head)


@pytest.mark.parametrize("kind", BASES)
@pytest.mark.parametrize("make", CYCLIC)
def test_head_masses_match_the_probability_order_on_the_battery(make, kind):
    """The best-first head agrees with `ProbabilityOrder` on every grammar with a cycle."""
    assert_first_masses(BASES[kind]().build(make()))


@pytest.mark.parametrize("kind", BASES)
def test_head_masses_match_the_probability_order_on_json_value(kind):
    assert_first_masses(BASES[kind]().build(load("json_value")))


@pytest.mark.parametrize("make", [right_linear, branching, ternary, mutual])
def test_head_above_a_threshold_is_the_enumerated_set(make):
    """The derivations of mass >= t are exactly those the enumeration lists above t (t above the unlisted mass)."""
    g = make()
    q = g.price(shares=light_shares(g, 1e-3))
    law = enumerate_law(q, max_size=10)
    t = 1.01 * (1 - sum(p for _, p in law)) + 1e-4
    head = heavy_head(q, t, 4096)
    expected = {d for d, p in law if p >= t}
    assert head.complete and set(head.derivations) == expected and len(expected) > 1


def test_a_capped_head_says_it_is_incomplete_and_a_bad_request_is_refused():
    q = UnitBase().build(branching())
    assert not heavy_head(q, 0.0, 5).complete
    assert heavy_head(q, 0.5, 5).complete
    for threshold, cap in ((-0.1, 5), (1.0, 5), (0.1, 0)):
        with pytest.raises(InvalidArgument):
            heavy_head(q, threshold, cap)


def staged_laws(make):
    """Three light pricings of one grammar (two stages of history and the candidate) and their enumerations."""
    g = make()
    laws = [g.price(shares=light_shares(g, s)) for s in (1e-3, 3e-3, 6e-3)]
    return laws, [enumerate_law(q, max_size=10) for q in laws]


def exact_repeats(lists, draws, N):
    """`Σ_τ [Σ n_i a_i − 1 + Π(1−a_i)^{n_i}] / N` over the enumerated derivations (a lower bound of the exact value)."""
    a = np.array([[p for _, p in law] for law in lists])
    n = np.array(draws, dtype=float)[:, None]
    return float((n * a).sum(0).sum() - len(a[0]) + np.prod((1 - a) ** n, axis=0).sum()) / N


@pytest.mark.parametrize("make", [right_linear, branching, ternary, mutual])
def test_measure_lies_between_the_exact_repeats_and_the_collisions(make):
    """enumerated repeats <= head-exact value <= collision value, strictly below it when a head derivation has N Q >= 3."""
    laws, lists = staged_laws(make)
    history = ((laws[0], 60), (laws[1], 50))
    N, own = 190, 80
    head = heavy_head(laws[2], 1e-6, 4096)
    hybrid = HeadExactMeasure(N, own, history, head).reading(laws[2])
    collision = CollisionMeasure(N, own, history).reading(laws[2])
    exact = exact_repeats(lists, (60, 50, 80), N)
    assert exact <= hybrid.value + 1e-12 <= collision.value + 1e-12
    assert hybrid.lower <= hybrid.value <= hybrid.upper and hybrid.collision_value == collision.value
    assert head.complete and hybrid.head_size == len(head) and hybrid.head_mass == pytest.approx(head.mass(laws[2]).sum())
    assert head.masses.max() * N >= 3 and hybrid.value < collision.value
    assert hybrid.lower < collision.lower and hybrid.upper < collision.upper


def test_without_a_heavy_derivation_the_two_measures_agree():
    """At a tiny count nothing is drawn twice in expectation: repeats and pairs differ by the third-order terms only."""
    g = branching()
    q = g.price(shares=light_shares(g, 1e-3))
    head = heavy_head(q, 1e-6, 4096)
    hybrid = HeadExactMeasure(2, 2, (), head).reading(q)
    assert hybrid.value == pytest.approx(hybrid.collision_value, rel=1e-12)


def test_the_pointwise_inequalities_hold_and_the_class_is_a_collision_measure():
    laws, _ = staged_laws(right_linear)
    head = heavy_head(laws[2], 1e-6, 4096)
    measure = HeadExactMeasure(190, 80, ((laws[0], 60), (laws[1], 50)), head)
    coll, rep = measure.pair_and_repeat(head.mass(laws[2]))
    assert np.all(rep >= 0) and np.all(rep <= coll + 1e-12)
    assert isinstance(measure, CollisionMeasure)
    assert measure.weights == (3160.0, (4800.0, 4000.0))  # 80·79/2 pairs within the stage, 60·80 and 50·80 across
    assert CollisionMeasure(4, 4, ()).weights == (6.0, ())
    plain = CollisionMeasure(190, 80, measure.history).reading(laws[2])  # N·ℛ: the weights on the pair masses
    across = sum(w * m.value for w, m in zip(measure.weights[1], plain.cross))
    earlier = CollisionMeasure(110, 50, ((laws[0], 60),)).reading(laws[1]).value * 110
    assert 190 * plain.value == pytest.approx(earlier + measure.weights[0] * plain.self_mass.value + across, rel=1e-12)
    with pytest.raises(InvalidArgument):
        HeadExactMeasure(100, 80, ((laws[0], 60),), head)
