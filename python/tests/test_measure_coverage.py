"""Production coverage's surface (`scfg.measure.coverage`): arguments, refusals, edge cases.

The guarantee checks are in `tests/guarantees/test_g100_coverage.py`.
"""

import pytest

import scfg
from scfg import measure
from scfg.errors import InvalidArgument, UnknownName, WrongType


def test_arguments_and_edge_cases():
    p = scfg.Grammar.from_text('S -> "a" S | "b" | "c"').price()
    assert measure.avoidance_mass(p, []) == 1.0
    assert measure.avoidance_mass(p, [("S", 1), ("S", 1)]) == measure.avoidance_mass(p, ("S", 1))
    assert measure.avoidance_mass(p, [("S", 0), ("S", 1), ("S", 2)]) == 0.0
    assert measure.covering_time(p, [("S", 1), ("S", 2)]) > measure.covering_time(p, ("S", 1))
    with pytest.raises(UnknownName):
        measure.avoidance_mass(p, ("S", 7))
    with pytest.raises(WrongType):
        measure.avoidance_mass(p, "S")
    with pytest.raises(InvalidArgument):
        measure.use_probability(p, [("S", 0), ("S", 1)])
    big = scfg.Grammar.from_text("S -> " + " | ".join(f'"t{i}"' for i in range(20)) + " | S S").price()
    with pytest.raises(InvalidArgument):
        measure.covering_time(big, [("S", i) for i in range(20)])


def test_coupon_collector_on_a_flat_rule():
    """Covering n equally likely productions of an acyclic rule is the coupon collector: n·H_n draws."""
    n = 6
    p = scfg.Grammar.from_text("S -> " + " | ".join(f'"t{i}"' for i in range(n))).price()
    expect = n * sum(1 / k for k in range(1, n + 1))
    assert measure.covering_time(p, [("S", i) for i in range(n)]) == pytest.approx(expect, rel=1e-12)
