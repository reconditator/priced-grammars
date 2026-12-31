"""A large skeleton keeps its references sparse, and a product too large to build is refused first.

The sweep's counter skeleton has up to `𝒥²` productions over each binary production and `~𝒥` rules per
source rule; its dense reference matrix (`productions × rules`) was what filled memory. A grammar
past `grammar.DENSE_LIMIT` entries keeps the sparse matrices only, and the pricing path reads them;
these tests force that path on small grammars and check it against the dense one, number for number.
The sweep draws top-down and keeps the counter skeleton only as a test oracle
(`Stage.oracle()`): its memory is the class tables (`sweep/topdown.ClassTables`), estimated and
refused with the numbers past `max_memory` before anything is built; CONSTRAIN, DEPTH-LIMIT and
PRODUCT keep their own refusals.
"""

import importlib

import numpy as np
import pytest

import scfg
from grammars import BATTERY, branching, expression
from scfg import Grammar, Refused, systems
from scfg import grammar as grammar_module
from scfg.counting import SizeTables
from scfg.structure import NodeCounter, memory_estimate, product_skeleton
from scfg.sweep.counter import CounterSkeleton

constrain_module = importlib.import_module("scfg.structure.automaton_product")

ARITHMETIC = '''
    expr -> expr "+" term | expr "-" term | term
    term -> term "*" factor | factor
    factor -> "x" | "1" | "(" expr ")"
'''


@pytest.fixture
def sparse_everywhere(monkeypatch):
    """Every grammar built inside the test keeps its references sparse only."""
    monkeypatch.setattr(grammar_module, "DENSE_LIMIT", -1)


def _rebuilt(g: Grammar) -> Grammar:
    return Grammar({r: [(p.body, {"cost": p.cost, "label": p.label}) for p in g.rule(r)] for r in g.rules},
                   start=g.start)


@pytest.mark.parametrize("make", BATTERY)
def test_sparse_pricing_is_the_dense_pricing(make, monkeypatch):
    g = make()
    m = np.random.default_rng(2).uniform(0.5, 1.5, len(g.productions))
    m = m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
    dense = g.price(shares=m)
    monkeypatch.setattr(grammar_module, "DENSE_LIMIT", -1)
    h = _rebuilt(g)
    assert not h.dense and g.dense
    assert np.array_equal(h.C, g.C) and np.array_equal(h.C_cut, g.C_cut)  # the dense views, built on demand
    assert h.condensation == g.condensation and np.array_equal(h.stays, g.stays)
    sparse = h.price(shares=m)
    np.testing.assert_allclose(sparse.solved_charge.array, dense.solved_charge.array, rtol=1e-12)
    np.testing.assert_allclose(sparse.probabilities.array, dense.probabilities.array, rtol=1e-12)
    np.testing.assert_allclose(systems.mean_matrix(h, sparse.probabilities.array),
                               systems.mean_matrix(g, dense.probabilities.array), rtol=1e-12, atol=1e-15)
    back = scfg.chart.read_off(h, dense.probabilities.array, dense.charge.array)
    np.testing.assert_allclose(back, m, rtol=1e-10)
    assert sparse.certificate().supersolution == dense.certificate().supersolution


def test_counter_skeleton_on_the_sparse_path_is_the_dense_one(monkeypatch):
    base = Grammar.from_text(ARITHMETIC).flat_base()
    tables = SizeTables.of(base, 40)
    dense = CounterSkeleton.build(base, tables, 12)
    monkeypatch.setattr(grammar_module, "DENSE_LIMIT", -1)
    sparse = CounterSkeleton.build(base, tables, 12)
    assert dense.product.grammar.dense and not sparse.product.grammar.dense
    assert sparse.product.grammar == dense.product.grammar
    np.testing.assert_allclose(sparse.rows_below, dense.rows_below, equal_nan=True)
    rows = dense.rows_below.copy()
    start = [dense.product.grammar.production_positions[p.key]
             for p in dense.product.grammar.rule(dense.product.grammar.start)]
    rows[start] = 1.0 / len(start)
    for sk in (dense, sparse):
        m = scfg.chart.read_off(sk.product.grammar, rows, sk.charge)
        p = scfg.priced.price(sk.product.grammar, sk.resolved, m)
        np.testing.assert_allclose(p.probabilities.array, rows, rtol=1e-9)


def test_memory_estimate_grows_with_the_product():
    assert memory_estimate(10**6, 2000) > memory_estimate(10**5, 2000) > 0
    small = memory_estimate(1000, 100)  # within DENSE_LIMIT: the dense views count
    assert small >= 1000 * constrain_module.BYTES_PER_PRODUCTION + 2 * 8 * 1000 * 100
    # no rules × rules term: every system on a product is sparse, by components
    assert memory_estimate(55_510, 10_001) == 55_510 * constrain_module.BYTES_PER_PRODUCTION


def test_constrain_refuses_past_the_memory_limit_before_building(monkeypatch):
    g = Grammar.from_text('E -> E E E | "a"')
    built = []
    monkeypatch.setattr(constrain_module, "_build", lambda *a: built.append(a))
    with pytest.raises(Refused) as err:
        product_skeleton(g, NodeCounter(40), max_productions=None, max_memory=2**20)
    message = str(err.value)
    assert "productions over" in message and "rules" in message and "GiB" in message and "limit" in message
    assert not built  # refused before anything was built


def test_a_memory_error_while_building_is_a_refusal(monkeypatch):
    def out_of_memory(*args):
        raise MemoryError

    monkeypatch.setattr(constrain_module, "_build", out_of_memory)
    with pytest.raises(Refused, match="out of memory while building"):
        product_skeleton(branching(), NodeCounter(10))


def test_the_sweep_refuses_class_tables_too_large_with_the_numbers():
    """The sweep's memory is its class tables: past `max_memory` a stage is refused with them."""
    sw = scfg.Sweep(expression(), budget=0.5, max_memory=1)
    with pytest.raises(Refused) as err:
        sw.draw(1, seed=1)
    message = str(err.value)
    assert "class tables at frontier=" in message and "MiB" in message and "past the limit" in message
    assert "rules" in message and "references" in message


def test_class_tables_refuse_before_allocating(monkeypatch):
    """The estimate is read before the size tails or any table is built."""
    from scfg.sweep.topdown import ClassTables

    base = expression().flat_base()
    tables = SizeTables.of(base, 20)
    resolved = []
    monkeypatch.setattr(tables, "resolve_tails", lambda from_n: resolved.append(from_n))
    with pytest.raises(Refused, match=r"class tables at frontier=40 need about"):
        ClassTables(base, tables, 40, max_memory=1)
    assert not resolved
    assert ClassTables(base, SizeTables.of(base, 20), 8, max_memory=None).frontier == 8


def test_sweep_stage_on_the_sparse_path(sparse_everywhere):
    """A sweep whose every grammar is sparse draws derivations of the grammar (forgetting is exact)."""
    g = expression()
    sw = scfg.Sweep(g, budget=0.3)
    st = sw.stage(3)
    assert not st.priced.grammar.dense
    d = sw.draw(3, seed=1)
    assert d.production.rule == g.start


def test_the_skeleton_cache_releases_within_its_memory_and_rebuilds_the_same_law(monkeypatch):
    """With room for one skeleton, the earlier one is released with its pricing and rebuilt on demand."""
    from scfg.sweep.counter import SkeletonCache

    monkeypatch.setattr(importlib.import_module("scfg.sweep.counter"), "memory_estimate", lambda p, r: 10**9)
    base = branching().flat_base()
    sw = scfg.Sweep(base, budget=0.5)
    member = sw.stage(1).member  # 𝒥 = 1
    cache = SkeletonCache(base, sw.tables, None, 1.5e9)  # each skeleton charged 1e9
    first = cache.pricing(0, 1, member.positive_classes, member).probabilities.array.copy()
    cache.skeleton(6, None)
    assert cache.held == 1
    again = cache.pricing(0, 1, member.positive_classes, member).probabilities.array
    np.testing.assert_allclose(again, first, rtol=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_systems_on_the_sparse_path_match_the_dense_path(make, monkeypatch):
    """The shared machinery of `systems` (least solutions, cheapest, the polynomial's Jacobian, the
    resolvent solves) and the measurements on it agree on a sparse-only grammar."""
    g = make()
    p = g.price()
    P = p.probabilities.array
    dense = dict(
        L=systems.log_least_solution(g, np.log(P**2)), cheap=systems.cheapest(g, p.charge.array),
        visits=p.visits().array, size=p.expected_size(), H=p.entropy(), Y2=p.collision_probability(),
        rho=p.spectral_radius(), flat=g.flat_base().shares.array,
    )
    monkeypatch.setattr(grammar_module, "DENSE_LIMIT", -1)
    h = _rebuilt(g)
    q = h.price()
    sparse = dict(
        L=systems.log_least_solution(h, np.log(P**2)), cheap=systems.cheapest(h, q.charge.array),
        visits=q.visits().array, size=q.expected_size(), H=q.entropy(), Y2=q.collision_probability(),
        rho=q.spectral_radius(), flat=h.flat_base().shares.array,
    )
    for key in dense:
        np.testing.assert_allclose(sparse[key], dense[key], rtol=1e-10, err_msg=key)
    F, J = systems.polynomial(h, np.full(len(P), 0.1), np.full(len(h.rules), 0.5))
    F0, J0 = systems.polynomial(g, np.full(len(P), 0.1), np.full(len(g.rules), 0.5))
    np.testing.assert_allclose(F, F0, rtol=1e-13)
    np.testing.assert_allclose(J.toarray(), J0.toarray(), rtol=1e-13, atol=1e-300)
    _, dense_J = systems.polynomial(g, np.full(len(P), 0.1), np.r_[0.0, np.full(len(g.rules) - 1, 0.5)])
    assert isinstance(dense_J, np.ndarray)  # a zero coordinate: the exact product form


def test_depth_unrolling_and_product_are_refused_before_they_are_built():
    from scfg.structure import DepthLimit, GrammarProduct, Synchronisation

    p = branching().price()
    with pytest.raises(Refused, match=r"would have up to \d+ productions over \d+ rules.*limit 10 productions"):
        DepthLimit(40, max_productions=10).apply(p)
    with pytest.raises(Refused, match="GiB"):
        DepthLimit(40, max_memory=1.0).apply(p)
    sync = Synchronisation.identity(p.grammar)
    with pytest.raises(Refused, match="limit 1 productions"):
        GrammarProduct(p, sync, max_productions=1).apply(p)
    assert DepthLimit(4).apply(p).priced.spectral_radius() < 1
