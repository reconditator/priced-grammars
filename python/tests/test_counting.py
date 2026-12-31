"""Exact-size tables: the counting sequence golden, the size law, the order-two size strata, the tail bounds."""

import math
import pathlib
from math import comb

import numpy as np
import pytest

from grammars import BATTERY, acyclic, branching, expression
from scfg import Grammar
from scfg.counting import SizeStrata, SizeTables, counting_sequence, least_fixed_point

GRAMMARS = pathlib.Path(__file__).resolve().parents[1] / "grammars"


def test_counting_sequence_golden_equi_probable_basic():
    """The published counting sequence 3, 2187, 11160261, … = C(7k,k)/(6k+1)·3^{6k+1} (sizes 3, 16, 29, …)."""
    g = Grammar.load(str(GRAMMARS / "equi-probable-basic.json"))
    d = counting_sequence(g, 60)
    nonzero = [(n, x) for n, x in enumerate(d) if x]
    golden = [comb(7 * k, k) // (6 * k + 1) * 3 ** (6 * k + 1) for k in range(5)]
    assert [x for _, x in nonzero] == golden
    assert [n for n, _ in nonzero] == [13 * k + 3 for k in range(5)]


def test_counting_sequence_small_cases():
    assert counting_sequence(branching(), 9)[1:] == [1, 0, 1, 0, 2, 0, 5, 0, 14]  # Catalan numbers
    assert sum(counting_sequence(acyclic(), 5)) == 7  # finitely many derivations


@pytest.mark.parametrize("make", BATTERY)
def test_counts_are_exact_integers_and_masses_sum_to_one(make):
    p = make().price()
    T = SizeTables.of(p, horizon=40)
    s = p.grammar.start
    exact = counting_sequence(p.grammar, 40)
    logd = T.log_count(s)
    assert all((d == 0 and logd[n] == -np.inf) or abs(logd[n] - math.log(d)) < 1e-12 for n, d in enumerate(exact))
    assert T.mass(s)[0] == 0 and np.all(T.mass(s) >= 0)
    assert T.mass(s)[:41].sum() <= 1 + 1e-12
    assert T.mass_tail(s, 1) >= 1 - 1e-12  # tabulated sum plus remainder covers the whole law
    # the order-two tail from 1 brackets the collision probability: tabulated part below, bound above
    Y2 = T.collision_probability[p.grammar.start_index]
    assert T.mass2(s)[:41].sum() <= Y2 + 1e-12 <= T.mass2_tail(s, 1) + 2e-12


@pytest.mark.parametrize("make", [branching, expression])
def test_masses_match_sampling(make):
    p = make().price()
    T = SizeTables.of(p, horizon=12)
    sizes = np.array([d.size for d in p.sample(20_000, seed=4)])
    for n in range(1, 6):
        freq, mass = np.mean(sizes == n), T.mass(p.grammar.start)[n]
        assert abs(freq - mass) < 5 * np.sqrt(mass * (1 - mass) / len(sizes)) + 1e-3


def test_order_two_size_strata_by_brute_force():
    """S_n(2) = Σ_{|τ|=n} P(τ)² over the enumerated derivations of small sizes."""
    from scfg.enumeration import Canonical

    p = branching().price()
    T = SizeTables.of(p, horizon=9)
    c = Canonical(p.grammar)
    for n in (1, 3, 5, 7):
        total = 0.0
        for r in range(c.count(n)):
            d = c.unrank(n, r)
            total += np.prod([p.probabilities[node.production.key] for node in d.nodes()]) ** 2
        assert abs(T.mass2(p.grammar.start)[n] - total) < 1e-12


def test_tail_bounds_are_upper_bounds_that_shrink():
    p = branching().price()
    T = SizeTables.of(p, horizon=10)
    s = p.grammar.start
    loose = T.mass_tail(s, 11)
    T.extend(120)
    tight = T.mass_tail(s, 11)
    exact_part = T.mass(s)[11:121].sum()
    assert tight >= exact_part and tight <= loose
    assert T.remainders()[0] < 1e-6 and T.log_remainders()[0] < math.log(1e-6)


def test_cross_table_equals_order_two_at_the_same_law():
    p = expression().price()
    T = SizeTables.of(p, horizon=15)
    X = T.cross(p.probabilities.array)
    assert np.allclose(X.table(p.grammar.start), T.log_mass2(p.grammar.start))


def test_least_fixed_point_counting_series():
    g = branching()
    C = least_fixed_point(g, np.full(2, 0.25))  # C = x(C² + 1) at x = 1/4: least root 2 − √3
    assert C is not None and abs(C[0] - (2 - np.sqrt(3))) < 1e-9
    assert least_fixed_point(g, np.full(2, 0.6)) is None  # beyond the singular point 1/2


def test_size_strata_suffix_products():
    g = branching()
    S = SizeStrata(g, [1, 1], exact=True, horizon=7)
    # production 0 is S → S S: suffix 1 is the series of the second child, suffix 0 of both
    assert list(S.suffix(0, 1)[:7]) == list(S.table("S")[:7])  # degree m is filled at size m + 1
    assert S.suffix(0, 0)[6] == sum(S.table("S")[a] * S.table("S")[6 - a] for a in range(7))
    L = SizeStrata(g, [1.0, 1.0], exact=False, horizon=7)  # the log mode agrees with the exact one
    assert np.allclose(np.exp(L.table("S")[1:]), [int(x) for x in S.table("S")[1:]])
    assert np.allclose(np.exp(L.suffix(0, 0)[:7]), [int(x) for x in S.suffix(0, 0)[:7]])


def test_tails_of_bounded_rules_and_the_horizon_stay_small():
    """A rule whose reach is acyclic has nothing beyond its longest derivation, so `resolve_tails` must not
    deepen the tables for it (the horizon blow-up on `expr.json`: a `digit` rule under a cyclic start),
    and a near-critical base's start, whose tail is heavy, is accurate by the difference form at once."""
    from scfg.counting import longest_per_rule

    g = Grammar.from_text('''
        expr -> expr "+" term | term
        term -> term "*" digit | digit
        digit -> "0" | "1"
    ''')
    longest = longest_per_rule(g)
    assert longest[g.rule_positions["digit"]] == 1 and np.isinf(longest[g.start_index])
    T = SizeTables.of(g.flat_base(), horizon=2)
    T.resolve_tails(30)
    assert T.horizon <= 45
    assert T.log_mass_tail("digit", 30, outward=False) == -np.inf
    assert T.log_mass_tail("expr", 30, outward=False) > -np.inf
    heavy = Grammar.from_text('S -> S S | "a"').import_probabilities({"S": [0.49, 0.51]})
    H = SizeTables.of(heavy, horizon=2)
    H.resolve_tails(20)
    assert H.horizon <= 30 and abs(H.mass_tail("S", 20) - (1 - H.mass("S")[:20].sum())) < 1e-9


def test_size_strata_min_plus_is_the_least_cost_of_a_size():
    """`SizeStrata(minplus=True)` tabulates the least `−ln P` over the derivations of each `(R, n)`, checked
    against the minimum over every derivation of the size (the canonical enumeration)."""
    from scfg.enumeration import Canonical

    g = expression()
    p = g.price()
    cost = -np.log(p.probabilities.array)
    M = SizeStrata(g, cost, exact=False, horizon=9, log_coefficient=cost, minplus=True)
    c = Canonical(g)
    for n in range(1, 10):
        d_n = c.count(n)
        least = min(
            (sum(cost[g.production_positions[node.production.key]] for node in c.unrank(n, r).nodes())
             for r in range(d_n)),
            default=np.inf,
        )
        assert M.table(g.start)[n] == pytest.approx(least, abs=1e-9)  # ∞ at a size without derivations
    one = M.suffix(0, len(g.productions[0].refs))  # the empty suffix is the identity: cost 0 at degree 0
    assert one[0] == 0.0 and np.all(np.isinf(one[1:]))
    with pytest.raises(ValueError):
        SizeStrata(g, cost, exact=True, horizon=2, minplus=True)
