"""The natural domain module (`scfg.domain`, II.53): input forms, what is refused, starts, the exact route."""

import math
from fractions import Fraction

import numpy as np
import pytest

import scfg
from scfg import domain as D

BINARY = "S -> S S | ε"


def test_a_table_is_read_from_an_array_a_mapping_or_a_production_map():
    g = scfg.Grammar.from_text(BINARY)
    theta = np.log([0.25, 0.75])
    want = D.log_tree_total(g, theta)
    assert D.log_tree_total(g, {("S", 0): theta[0], ("S", 1): theta[1]}) == want
    p = g.import_probabilities({"S": [0.25, 0.75]})
    assert D.log_tree_total(g, p.probabilities) == pytest.approx(want, abs=1e-15)
    assert want == pytest.approx(0.0, abs=1e-12)


@pytest.mark.parametrize("bad", [[0.0], [0.0, math.nan], [0.0, math.inf], {("S", 0): 0.0}])
def test_malformed_tables_are_refused(bad):
    g = scfg.Grammar.from_text(BINARY)
    with pytest.raises(scfg.InvalidArgument):
        D.log_tree_total(g, bad)


def test_classify_needs_a_table_and_refuses_off_orbit_pairs():
    g = scfg.Grammar.from_text(BINARY)
    with pytest.raises(scfg.InvalidArgument):
        D.classify(g)
    with pytest.raises(scfg.Refused):
        D.classify(g, np.log([0.3, 0.3]), rows=[Fraction(1, 2), Fraction(1, 2)])


def test_outside_and_undecided_and_the_exact_route():
    g = scfg.Grammar.from_text(BINARY)
    assert D.classify(g, np.log([0.5, 0.6])).kind == "outside"
    assert D.classify(g, np.log([0.5, 0.5])).kind == "undecided"
    with pytest.raises(scfg.Undecided):
        D.log_tree_total(g, np.log([0.5, 0.5]))
    exact = D.classify(g, rows=[0.5, 0.5])  # floats are the rationals they are
    assert exact.kind == "boundary" and exact.total == 1.0


def test_a_start_other_than_the_grammar_start_reads_its_down_closure():
    g = scfg.Grammar.from_text('''
        S -> "s" S | T
        T -> T T | "t"
    ''')
    theta = np.log([0.5, 0.5, 0.3, 0.7])
    point = D.classify(g, theta, start="T")
    assert point.kind == "interior" and point.start == "T"
    assert np.all(np.isnan(point.log_rows[:2])) and np.all(np.isfinite(point.log_rows[2:]))
    assert D.quotient_dimension(g, start="T") == 1 and D.quotient_dimension(g) == 2
    c = D.gauge_potential(g, theta, theta + D.potential_shift(g, [0.0, 0.4]), start="T")
    assert np.isnan(c.array[0]) and c.array[1] == pytest.approx(0.4)


def test_line_exit_refuses_a_base_outside_the_interior_and_reports_both_ends():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    with pytest.raises(scfg.Refused):
        D.line_exit(g, np.log([0.5, 0.6]), [1.0, 0.0])
    line = D.line_exit(g, np.log([0.3, 0.7]), [1.0, 1.0])
    assert line.lower.kind == "none" and line.lower.certified and line.lower.bracket is None
    assert line.upper.kind == "critical" and not line.upper.certified
    lo, hi = line.certified_interval
    assert lo == -math.inf and 0 < hi < line.upper.bracket.hi
    np.testing.assert_allclose(line.table(0.5), np.log([0.3, 0.7]) + 0.5)


def test_the_instances_check_their_inputs():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    p = g.price()
    with pytest.raises(scfg.InvalidArgument):
        D.as_line("tilt", p)
    with pytest.raises(scfg.InvalidArgument):
        D.as_line("geometric_mix", p, scfg.Grammar.from_text('S -> S "b" | "a"').price())
    with pytest.raises(scfg.InvalidArgument):
        D.as_line("size_tilt", p).table(0.0)
    with pytest.raises(scfg.InvalidArgument):
        D.slice_tilt(p, "size", [0.1, 0.2])


def test_the_slice_tilt_installs_through_the_chart_at_the_pricings_charge():
    g = scfg.Grammar.from_text('S -> S S | "a" | "b"')
    p = g.price(charge=[1.0, 2.0, 0.5])
    q = D.slice_tilt(p, {("S", 0): 0.0, ("S", 1): 1.0, ("S", 2): -1.0}, 0.4)
    np.testing.assert_allclose(q.charge.array, p.charge.array)
    point = D.classify(g, D.slice_table(p, {("S", 0): 0.0, ("S", 1): 1.0, ("S", 2): -1.0}, 0.4))
    np.testing.assert_allclose(q.probabilities.array, point.rows.array, rtol=1e-9)


def test_the_top_level_names():
    assert scfg.line_exit is D.line_exit and scfg.as_line is D.as_line and scfg.slice_tilt is D.slice_tilt
    assert scfg.domain.classify is D.classify
