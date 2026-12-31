"""ENUMERATE (G69): canonical rank/unrank, the global index, the uniform of a size, the probability order."""

import itertools
import math

import numpy as np
import pytest

from grammars import BATTERY, acyclic, branching, expression, mutual
from scfg import Grammar
from scfg.enumeration import Canonical, ProbabilityOrder
from scfg.enumeration import enumerate as enumerate_derivations


@pytest.mark.parametrize("make", BATTERY)
def test_unrank_rank_round_trip_and_bijection_on_small_sizes(make):
    g = make()
    c = Canonical(g)
    before = 0
    for n in range(1, 8):
        d_n = c.count(n)
        seen = set()
        for r in range(min(d_n, 300)):
            t = c.unrank(n, r)
            assert t.size == n and t.rule == g.start
            assert c.rank(t) == r
            assert c.index(t) == before + r
            seen.add(t)
        assert len(seen) == min(d_n, 300)
        before += d_n
    with pytest.raises(IndexError):
        c.unrank(3, c.count(3))


def test_canonical_order_is_by_production_then_sizes_then_ranks():
    g = Grammar.from_text('S -> S S | "a" | "b"')
    c = Canonical(g)
    texts = [c.unrank(3, r).text for r in range(c.count(3))]
    assert texts == ["aa", "ab", "ba", "bb"]  # root S S; children sizes (1, 1); ranks lexicographic
    fives = [c.unrank(5, r) for r in range(c.count(5))]
    sizes = [tuple(ch.size for ch in t.children) for t in fives]
    assert sizes == sorted(sizes)  # children's size tuples nondecreasing in rank
    assert sizes[:8] == [(1, 3)] * 8 and sizes[8:] == [(3, 1)] * 8


def test_global_index_runs_by_size():
    g = mutual()
    first = enumerate_derivations(g, first=0, count=12)
    sizes = [d.size for d in first]
    assert sizes == sorted(sizes)
    c = Canonical(g)
    assert [c.index(d) for d in first] == list(range(12))
    assert enumerate_derivations(g.price(), first=5, count=3) == first[5:8]


def test_finite_grammar_runs_out_of_indices():
    g = acyclic()
    assert len(enumerate_derivations(g, 0, 7)) == 7
    with pytest.raises(IndexError):
        Canonical(g).at(7)


def test_uniform_of_a_size_is_uniform():
    g = branching()
    c = Canonical(g)
    n, d_n = 9, c.count(9)  # 14 derivations
    draws = c.uniform(n, size=7000, seed=5)
    assert all(t.size == n for t in draws)
    ranks = np.array([c.rank(t) for t in draws])
    counts = np.bincount(ranks, minlength=d_n)
    expected = len(draws) / d_n
    assert np.all(np.abs(counts - expected) < 5 * np.sqrt(expected))


def _log_probability(priced, derivation):
    return sum(math.log(priced.probabilities[node.production.key]) for node in derivation.nodes())


@pytest.mark.parametrize("make", [branching, mutual, expression, acyclic])
def test_probability_order_is_sorted_and_matches_brute_force(make):
    g = make()
    p = g.price()
    best = ProbabilityOrder(p).first(25)
    c = Canonical(g)
    keys = [(round(-_log_probability(p, d), 9), c.index(d)) for d in best]
    assert keys == sorted(keys) and len(set(best)) == len(best)
    # every derivation of size ≤ 8 that beats the last one is in the list (certification)
    last = keys[-1]
    for n in range(1, 9):
        for r in range(min(c.count(n), 500)):
            d = c.unrank(n, r)
            key = (round(-_log_probability(p, d), 9), c.index(d))
            if key < last:
                assert d in best


def test_probability_order_positions_and_flat_base_ties():
    g = branching()
    p = g.flat_base()  # every derivation of a size ties; ties fall to the canonical order
    order = ProbabilityOrder(p)
    first = order.first(8)
    c = Canonical(g)
    for a, b in itertools.pairwise(first):
        pa, pb = _log_probability(p, a), _log_probability(p, b)
        assert pa > pb + 1e-9 or (abs(pa - pb) <= 1e-9 and c.index(a) < c.index(b))
    assert enumerate_derivations(p, first=3, count=2, order="probability") == first[3:5]


def test_enumerate_rejects_unknown_order():
    with pytest.raises(ValueError):
        enumerate_derivations(branching(), order="random")


def test_probability_order_is_refused_with_the_numbers_on_a_heavy_tail():
    """II.49(b)'s search closes only where the tail mass falls below the k-th probability; on a near-critical
    base it would need sizes the sorted lists cannot afford, and is refused with the numbers (`max_memory`)."""
    from scfg import Refused

    g = branching()
    p = g.import_probabilities({"S": [0.49, 0.51]})  # ρ = 0.98: a heavy size tail
    with pytest.raises(Refused) as err:
        ProbabilityOrder(p, max_memory=2000 * 600).first(10)
    assert "did not close" in str(err.value) and "max_memory" in str(err.value)
    assert len(ProbabilityOrder(g.price()).first(10)) == 10  # the thin-tailed base closes


def test_probability_order_is_refused_past_max_seconds():
    """The wall-clock budget: a heavy-tailed base refused with the numbers before the certificate closes."""
    from scfg import Refused

    g = branching()
    p = g.import_probabilities({"S": [0.49, 0.51]})
    with pytest.raises(Refused) as err:
        ProbabilityOrder(p, max_seconds=1e-6).first(10)
    assert "max_seconds" in str(err.value) and "did not close in time" in str(err.value)
    with pytest.raises(ValueError):
        ProbabilityOrder(p, max_seconds=0)


def test_lazy_splits_evaluate_only_what_the_request_needs():
    """The splits of a list are evaluated from a sentinel in the order of their min-plus lower bounds: the
    first 25 of `expression` need a few thousand candidates, and the lists hold splits that were never
    evaluated (on the real grammars the fraction evaluated is small; here the grammar is tiny)."""
    g = expression()
    po = ProbabilityOrder(g.price())
    best = po.first(25)
    assert len(best) == 25 and po.items < 5000
    splits = sum(len(lazy.bounds) for lazy in po._lists.values() if hasattr(lazy, "bounds"))
    evaluated = sum(lazy.next_split for lazy in po._lists.values() if hasattr(lazy, "bounds"))
    assert 0 < evaluated < splits


@pytest.mark.timing
@pytest.mark.slow
@pytest.mark.parametrize("name", ["c.json", "java.json", "plsql.json", "python.json"])
def test_probability_order_returns_the_twenty_most_probable_on_the_real_grammars(name):
    """The real ANTLR grammars: the 20 most probable derivations under the default pricing, sorted, within
    a small budget (the Python grammar's certificate closes at size 512, ρ = 0.907)."""
    import pathlib
    import time

    path = pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real" / name
    p = Grammar.load(str(path)).price()
    t = time.monotonic()
    po = ProbabilityOrder(p, max_memory=512 * 2**20, max_seconds=120)
    best = po.first(20)
    assert time.monotonic() - t < 60
    assert len(best) == 20 and len(set(best)) == 20
    costs = [-_log_probability(p, d) for d in best]
    assert all(a <= b + 1e-9 for a, b in itertools.pairwise(costs))
    assert math.exp(-costs[-1]) > po._tail  # the certificate II.49(b) held at the last size
    assert enumerate_derivations(p, 0, 20, order="probability") == best


# -- exact finiteness in enumeration (a 20-rule unit chain: sizes 1 and 21 only)
def test_enumerate_crosses_a_long_gap_and_stops_exactly():
    rules = 's -> "a" | A1\n' + "\n".join(f"A{i} -> A{i+1}" for i in range(1, 20)) + '\nA20 -> "b"\n'
    g = Grammar.from_text(rules)
    assert [d.size for d in enumerate_derivations(g, 0, 2)] == [1, 21]
    with pytest.raises(IndexError):
        Canonical(g).at(2)
    g2 = Grammar.from_text('s -> "a" | A1\nA1 -> A2 A2 A2\nA2 -> A3 A3 A3\nA3 -> A4 A4 A4\nA4 -> "b"')
    assert [d.size for d in enumerate_derivations(g2, 0, 2, order="probability")] == [1, 41]
    assert ProbabilityOrder(g2.price())._exhausted(41) and not ProbabilityOrder(g2.price())._exhausted(40)


@pytest.mark.parametrize("make", [branching, expression, mutual])
def test_probability_certificate_reads_the_kth_probability_from_below(make):
    """II.49(b): the k "must have probability strictly greater than P(|τ| > L)", and "a certified reading bounds the
    tail mass from above with outward rounding": the k probabilities are read from below (`least_probability`)
    against the outward tail, never above their true values."""
    p = make().price()
    order = ProbabilityOrder(p)
    k = 12
    best = order.first(k)
    items = order._merge(p.grammar.start_index, order._L, k)
    assert tuple(d for it in items for d in it.derivations) == best
    true = min(math.exp(sum(math.log(p.probability(n.production.rule, n.production.index)) for n in d.nodes()))
               for d in best)
    low = order.least_probability(items)
    assert low <= true and low >= true * math.exp(-1e-6)
    assert low > order.mass_tail(order._L + 1)
