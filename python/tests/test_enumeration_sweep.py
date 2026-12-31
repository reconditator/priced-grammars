"""EnumerationSweep: the derivations in order, by position (II.D24, II.49)."""

import pathlib

import pytest

import scfg
from grammars import acyclic, right_linear
from scfg.bases import DiversityBase
from scfg.enumeration import ProbabilityOrder
from scfg.errors import InvalidArgument, WrongType
from scfg.sweep import EnumerationSweep

GRAMMARS = pathlib.Path(__file__).resolve().parent.parent / "grammars"


def json_at_diversity():
    return DiversityBase().build(scfg.Grammar.load(str(GRAMMARS / "json_value.json")))


def test_canonical_on_a_finite_grammar_lists_all_in_order_and_refuses_past_the_end():
    g = acyclic()
    sw = EnumerationSweep(g)
    assert sw.total() == 7
    everything = sw.draw(7)
    assert everything == scfg.enumerate(g, 0, 7) and sw.position == 7
    late = EnumerationSweep(g, start=3)
    assert late.draw(4) == everything[3:]
    with pytest.raises(InvalidArgument, match="7"):
        late.draw(1)
    with pytest.raises(InvalidArgument, match="7"):
        EnumerationSweep(g).draw(1, offset=7)
    assert "7 derivations" in repr(sw)


def test_canonical_on_an_infinite_grammar_matches_enumerate_and_reads_at_random():
    g = right_linear()
    sw = EnumerationSweep(g)
    assert sw.total() is None
    assert sw.draw(20) == scfg.enumerate(g, 0, 20)
    assert EnumerationSweep(g, start=5).draw(15) == scfg.enumerate(g, 0, 20)[5:]
    fresh = EnumerationSweep(g)
    a, b = fresh.draw(4), fresh.draw(4)
    assert a + b == scfg.enumerate(g, 0, 8) and fresh.position == 8
    assert fresh.draw(3, offset=30) == scfg.enumerate(g, 30, 3) and fresh.position == 8
    assert [p for p, _ in zip((p for p, _ in EnumerationSweep(g, start=2).draws()), range(3))] == [2, 3, 4]


def test_a_sweep_at_start_k_equals_a_read_at_offset_k():
    g = right_linear()
    assert EnumerationSweep(g, start=6).draw(5) == EnumerationSweep(g).draw(5, offset=6)


def test_the_probability_order_passes_the_law_and_the_limits_through():
    priced = json_at_diversity()
    sw = EnumerationSweep(priced, order="probability")
    first = ProbabilityOrder.of(priced).first(10)
    assert sw.draw(10) == first
    assert EnumerationSweep(priced, order="probability", start=4).draw(6) == first[4:]
    assert EnumerationSweep(priced, order="probability", max_memory=2**33, max_seconds=60.0).draw(3) == first[:3]
    with pytest.raises(InvalidArgument, match="max_seconds"):
        EnumerationSweep(priced, order="probability", max_seconds=-1.0)
    assert "probability order" in repr(sw)


def test_the_probability_order_of_a_finite_grammar_is_refused_past_the_end():
    sw = EnumerationSweep(acyclic(), order="probability")
    assert len(sw.draw(7)) == 7
    with pytest.raises(InvalidArgument, match="7"):
        sw.draw(1)


def test_arguments_are_validated():
    g = right_linear()
    with pytest.raises(InvalidArgument):
        EnumerationSweep(g, start=-1)
    with pytest.raises(WrongType):
        EnumerationSweep(g, start=1.5)
    with pytest.raises(InvalidArgument):
        EnumerationSweep(g, order="random")
    with pytest.raises(InvalidArgument):
        EnumerationSweep(g).draw(-1)
    assert EnumerationSweep(g).draw(0) == ()
