"""In-component row sums: `linear.component_row_sums` against I.25(a) — in a linear component, at every
pricing output, the row sums are ≤ 1, strictly below one at rules with an exit, and ρ(M|_C) < 1 follows."""

import numpy as np
import pytest

import scfg
from grammars import BATTERY
from scfg.linear import component_row_sums


def random_pricing(g, rng):
    w = np.exp(rng.normal(0.0, 2.0, len(g.productions)))
    m = w * g.n[g.prod_rule] / np.bincount(g.prod_rule, w)[g.prod_rule]
    return g.price(charge=np.exp(rng.uniform(-4, 4, len(g.productions))), shares=m)


@pytest.mark.parametrize("make", BATTERY)
def test_linear_components_row_sums_bound_the_radius(make):
    """I.25(a): in every linear component, at random charges and shares, row sums ≤ 1, < 1 at a rule with an exit,
    some rule has an exit, and ρ(M|_C) < 1; the records cover every rule once and read the mean matrix's blocks."""
    g = make()
    rng = np.random.default_rng(0)
    for _ in range(5):
        p = random_pricing(g, rng)
        records = component_row_sums(p)
        assert sorted(r for rec in records for r in rec.rules) == sorted(g.rules)
        M = p.mean_matrix()
        for rec in records:
            idx = [g.rule_positions[r] for r in rec.rules]
            assert np.allclose(rec.row_sums, M[np.ix_(idx, idx)].sum(axis=1))
            if rec.linear:
                assert np.all(rec.row_sums <= 1 + 1e-12)
                assert np.all(rec.row_sums[rec.has_exit] < 1)
                assert rec.has_exit.any() and rec.stay_bound <= 1 + 1e-12
                assert rec.radius < 1


def test_exits_and_kinds_on_a_mixed_grammar():
    """The exit flags read the skeleton: `A -> A "a" | B`, `B -> A | "b"` (one linear component, an exit only at B)
    beside `C -> C C | A` (branching, its exit into A's component)."""
    g = scfg.Grammar.from_text('C -> C C | A\nA -> A "a" | B\nB -> A | "b"')
    records = {rec.rules: rec for rec in component_row_sums(g.price())}
    ab = next(rec for rules, rec in records.items() if "A" in rules)
    assert ab.kind == "linear"
    assert dict(zip(ab.rules, ab.has_exit)) == {"A": False, "B": True}
    assert dict(zip(ab.rules, ab.row_sums))["A"] == pytest.approx(1.0)
    c = records[("C",)]
    assert c.kind == "branching" and c.has_exit.all()
