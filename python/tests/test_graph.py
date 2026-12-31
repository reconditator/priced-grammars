"""Graph: reachability, the productivity gate with depths and witnesses, condensation, kinds, stays."""

import numpy as np
import pytest

from grammars import BATTERY, chain, expression, mutual_linear
from scfg import graph


def arrays(rows, n_rules):
    """Skeleton arrays from `[(rule, {ref: multiplicity}), ...]`."""
    C = np.zeros((len(rows), n_rules), dtype=np.int64)
    for p, (_, refs) in enumerate(rows):
        for s, k in refs.items():
            C[p, s] = k
    return C, np.array([r for r, _ in rows])


def test_reachable_includes_start_and_follows_references():
    C, rule_of = arrays([(0, {1: 1}), (1, {}), (2, {0: 1})], 3)
    assert graph.reachable(C, rule_of, 3, 0).tolist() == [True, True, False]


def test_productivity_depths_and_witnesses():
    # 0 -> 1 1 | 0 ; 1 -> 2 ; 2 -> ε
    C, rule_of = arrays([(0, {1: 2}), (0, {0: 1}), (1, {2: 1}), (2, {})], 3)
    depth, witness = graph.productivity(C, rule_of, 3)
    assert depth.tolist() == [3, 2, 1]
    assert witness.tolist() == [0, 2, 3]


def test_an_exit_is_not_enough_witness_I4():
    # u1 -> u2 u1 ; u2 -> u3 ; u3 -> ε | u1 : strongly connected, has a terminal production, u1 unproductive
    C, rule_of = arrays([(0, {1: 1, 0: 1}), (1, {2: 1}), (2, {}), (2, {0: 1})], 3)
    depth, _ = graph.productivity(C, rule_of, 3)
    assert depth[0] == -1 and depth[1] > 0 and depth[2] > 0


def test_condensation_is_bottom_up_with_kinds():
    g = chain()
    order = [tuple(g.rules[k] for k in c.rules) for c in g.condensation]
    assert order == [("D",), ("T",), ("S",)]
    assert [c.kind for c in g.condensation] == ["acyclic", "branching", "linear"]


def test_mutual_component_and_stays():
    g = mutual_linear()
    assert len(g.condensation) == 1 and g.condensation[0].kind == "linear"
    assert g.stays.tolist() == [True, False, True, False]


@pytest.mark.parametrize("make", BATTERY)
def test_every_reference_points_down_or_inside(make):
    g = make()
    comp = graph.component_of(g.condensation, len(g.rules))
    for p, row in enumerate(g.C):
        for s in np.flatnonzero(row):
            assert comp[s] <= comp[g.prod_rule[p]]


def test_expression_kinds():
    g = expression()
    assert g.component("Exp").kind == "branching" and g.component("Var").kind == "acyclic"


def test_deep_skeleton_needs_no_recursion():
    n = 1500  # a chain deeper than the recursion limit
    rows = [(k, {k + 1: 1}) for k in range(n - 1)] + [(n - 1, {})] + [(k, {k: 1}) for k in range(n)]
    C, rule_of = arrays(rows, n)
    assert len(graph.condensation(C, rule_of, n)) == n
    assert graph.productivity(C, rule_of, n)[0][0] == n
