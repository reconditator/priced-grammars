"""The cross collision mass (II.D22/V.D22) and the lap sweep's repeat measure (V.D22)."""

import math

import pytest
from measure_oracle import enumerate_law, light_shares

from grammars import branching, middle_linear, mutual, mutual_linear, right_linear, ternary
from scfg.bases import UnitBase
from scfg.measure.powered import collision_probability
from scfg.sweep.laps import CollisionMeasure, cross_collision

SHAPES = [right_linear, middle_linear, branching, ternary, mutual, mutual_linear]


def laws(make, a=1e-3, b=4e-3, size=10):
    """Two light pricings of one grammar and their enumerations (same order, same derivations)."""
    g = make()
    p = g.price(shares=light_shares(g, a))
    q = g.price(shares=light_shares(g, b))
    lp, lq = enumerate_law(p, max_size=size), enumerate_law(q, max_size=size)
    return p, q, lp, lq


@pytest.mark.parametrize("make", SHAPES)
def test_cross_collision_matches_the_enumeration(make):
    """<p,q> lies between the enumerated sum and that sum plus the un-enumerated mass of either law."""
    p, q, lp, lq = laws(make)
    assert [d for d, _ in lp] == [d for d, _ in lq]
    enum = sum(a * b for (_, a), (_, b) in zip(lp, lq))
    tail = min(1 - sum(a for _, a in lp), 1 - sum(b for _, b in lq))
    m = cross_collision(p, q)
    assert enum - 1e-12 <= m.value <= enum + tail + 1e-12
    assert m.value == pytest.approx(enum, abs=max(tail, 1e-9) + 1e-9)


@pytest.mark.parametrize("make", SHAPES)
def test_self_cross_is_the_collision_probability_and_symmetric(make):
    """<p,p> is the collision probability of p, and <p,q> = <q,p>."""
    p, q, _, _ = laws(make)
    assert cross_collision(p, p).value == pytest.approx(collision_probability(p), rel=1e-12)
    assert cross_collision(p, q).value == pytest.approx(cross_collision(q, p).value, rel=1e-12)


@pytest.mark.parametrize("make", SHAPES)
def test_bracket_contains_the_value(make):
    """lower <= value <= upper <= 1, and the bracket is tight."""
    g = make()
    base = UnitBase().build(g)
    q = g.price(shares=light_shares(g, 0.3))
    for m in (cross_collision(base, q), cross_collision(q, q), cross_collision(base, base)):
        assert 0 < m.lower <= m.value <= m.upper <= 1 + 1e-12
        assert m.upper - m.lower <= 1e-6 * m.upper


def test_cross_collision_refuses_two_skeletons():
    """Two pricings of different grammars are not read."""
    from scfg.errors import InvalidArgument
    with pytest.raises(InvalidArgument):
        cross_collision(UnitBase().build(branching()), UnitBase().build(mutual()))


def test_reading_is_the_n_d4_formula_for_a_two_stage_history():
    """reading(Q) = N^-1 [sum_i C(n_i,2)<mu_i,mu_i> + n_0 n_1 <mu_0,mu_1> + sum_i n_i n_j <mu_i,Q> + C(n_j,2)<Q,Q>]."""
    g = mutual()
    base = UnitBase().build(g)
    mu0, mu1, Q = base, g.price(shares=light_shares(g, 0.6)), g.price(shares=light_shares(g, 0.2))
    n0, n1, nj, N = 3, 7, 12, 40
    def X(a, b):
        return cross_collision(a, b).value
    expect = (math.comb(n0, 2) * X(mu0, mu0) + math.comb(n1, 2) * X(mu1, mu1) + n0 * n1 * X(mu0, mu1)
              + n0 * nj * X(mu0, Q) + n1 * nj * X(mu1, Q) + math.comb(nj, 2) * X(Q, Q)) / N
    r = CollisionMeasure(N, nj, ((mu0, n0), (mu1, n1))).reading(Q)
    assert r.value == pytest.approx(expect, rel=1e-12)
    assert r.lower <= r.value <= r.upper
    assert r.self_mass.value == pytest.approx(X(Q, Q), rel=1e-12)
    assert [c.value for c in r.cross] == pytest.approx([X(mu0, Q), X(mu1, Q)], rel=1e-12)


def test_reading_without_history_and_with_a_single_draw():
    """No history: C(n,2)<Q,Q>/N; a stage of one draw has no self term."""
    base = UnitBase().build(branching())
    c = collision_probability(base)
    assert CollisionMeasure(10, 10, ()).reading(base).value == pytest.approx(45 * c / 10, rel=1e-12)
    r = CollisionMeasure(6, 1, ((base, 5),)).reading(base)
    assert r.value == pytest.approx((10 * c + 5 * c) / 6, rel=1e-12)


def test_measure_refuses_inconsistent_counts():
    """N below the history plus the stage, or an empty stage, is refused."""
    from scfg.errors import InvalidArgument
    base = UnitBase().build(branching())
    with pytest.raises(InvalidArgument):
        CollisionMeasure(5, 3, ((base, 3),))
    with pytest.raises(InvalidArgument):
        CollisionMeasure(5, 0, ())
