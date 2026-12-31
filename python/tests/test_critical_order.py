"""`measure.critical_order`, `k_c(s) = inf{k ∈ ℝ : Y_k(s) < ∞}` over every real order (II.D7): `−∞` on a
reach with no cyclic component (negative orders included), the discovery exponent otherwise (`β* = max(0, k_c)`)."""

import math

import numpy as np
import pytest
from witnesses import W_II_18_prime, W_II_20_c_rigid

import scfg
from scfg import measure
from scfg.systems import log_least_solution


def _Y(p, k, start=None):
    g = p.grammar
    s = g.start_index if start is None else g.rule_index(start)
    return float(log_least_solution(g, k * np.log(p.probabilities.array))[s])


def test_acyclic_reach_is_minus_infinity():
    g = scfg.Grammar.from_text('S -> A A | "b"\nA -> "a" | "c" | B\nB -> "d" | "e"')
    p = g.price(shares={"S": [0.5, 1.5], "A": [1, 1, 1], "B": [0.2, 1.8]})
    assert measure.critical_order(p) == -math.inf
    for k in (-5.0, -1.0, 0.0, 0.5):
        assert math.isfinite(_Y(p, k))


def test_acyclic_reach_below_a_cyclic_grammar():
    """The start chooses the reach: from a rule below every cycle the order is `−∞`."""
    g = scfg.Grammar.from_text('S -> S "a" | T\nT -> "b" | "c"')
    p = g.price()
    assert measure.critical_order(p, start="T") == -math.inf
    assert measure.critical_order(p) == pytest.approx(measure.discovery_exponent(p), abs=0.0)


@pytest.mark.parametrize("text", ['S -> S S | "a"', 'S -> "a" S | "b" S | ""', 'S -> S T | "x"\nT -> "a" T | "b"'])
def test_cyclic_reach_is_the_discovery_exponent(text):
    """A reachable cyclic component: `Y_k(s) = ∞` at every negative order (order zero, the number of derivations, is
    infinite too; a linear component makes it a double root the floats leave undecided), finite above `k_c`."""
    p = scfg.Grammar.from_text(text).price()
    k_c = measure.critical_order(p)
    assert k_c == measure.discovery_exponent(p)
    assert 0 <= k_c < 1
    for k in (-2.0, -0.5):
        assert _Y(p, k) == math.inf
    assert math.isfinite(_Y(p, k_c + 0.02)) and _Y(p, k_c - 0.02) == math.inf


def test_witness_orders():
    """W-II.18′: `β* = 1/2`; the rigid complement of II.20(c): `β* = 0` while every negative order diverges."""
    assert measure.critical_order(W_II_18_prime.priced()) == pytest.approx(0.5, abs=1e-10)
    rigid = W_II_20_c_rigid.priced(0.7)
    assert measure.critical_order(rigid) == 0.0
    assert _Y(rigid, -1.0) == math.inf and math.isfinite(_Y(rigid, 0.1))
