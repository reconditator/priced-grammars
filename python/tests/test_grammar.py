"""Grammar: construction, the gate, preconditioning, the restriction path, immutability."""

import numpy as np
import pytest

from scfg import Grammar, GrammarError, NotProductive, ProductionContent, Ref, ScfgError, UnknownName


def test_construction_from_rules_with_refs_and_costs():
    g = Grammar({"S": [[Ref("S"), Ref("S")], (["a"], {"cost": 2.0, "label": "leaf"})]})
    assert g.start == "S" and g.n.tolist() == [2]
    assert g.production("S", 1).cost == 2.0 and g.production("S", 1).label == "leaf"
    assert g.C.tolist() == [[2], [0]]
    assert g.production("S", 0).refs == ("S", "S")


def test_undefined_reference_is_a_grammar_error():
    with pytest.raises(GrammarError, match="Nope"):
        Grammar({"S": [[Ref("Nope")], ["a"]]})


def test_unreachable_rules_are_pruned_and_listed():
    g = Grammar.from_text('S -> "a"\nX -> "x"\nY -> X')
    assert g.rules == ("S",) and g.pruned == ("X", "Y")


def test_unreachable_unproductive_rule_is_pruned_not_refused():
    g = Grammar.from_text('S -> "a"\nX -> X')
    assert g.pruned == ("X",)


def test_unproductive_rules_are_named():
    with pytest.raises(NotProductive) as err:
        Grammar.from_text('S -> A | "b"\nA -> A "x"')
    assert err.value.rules == ("A",)


def test_rule_with_no_productions_cannot_finish():
    with pytest.raises(NotProductive):
        Grammar({"S": [[Ref("Z"), "a"], ["b"]], "Z": []})


@pytest.mark.parametrize("cost", [-1.0, float("nan"), float("inf")])
def test_bad_cost(cost):
    with pytest.raises(GrammarError):
        Grammar({"S": [(["a"], {"cost": cost})]})


def test_missing_start():
    with pytest.raises(GrammarError):
        Grammar({"S": [["a"]]}, start="T")


def test_restricted_prunes_orphans_and_maps_positions():
    g = Grammar.from_text('S -> A | B | "s"\nA -> "a"\nB -> "b" | B "b"')
    r, kept = g.restricted(np.array([True, False, True, True, False, False]))
    assert r.rules == ("S", "A") and r.pruned == ("B",)
    assert kept.tolist() == [0, 2, 3]
    assert [p.key for p in r.productions] == [("S", 0), ("S", 1), ("A", 0)]


def test_restricted_gate_refuses_a_stuck_rule():
    g = Grammar.from_text('S -> S S | "a"')
    with pytest.raises(NotProductive):
        g.restricted(np.array([True, False]))


def test_immutable_and_equal_by_content():
    g = Grammar.from_text('S -> "a" S | "b"')
    with pytest.raises(AttributeError):
        g.start = "X"
    with pytest.raises(ValueError):
        g.C[0, 0] = 5
    assert g == Grammar.from_text('S -> "a" S | "b"') and hash(g) == hash(Grammar.from_text(g.to_text()))


def test_named_maps():
    g = Grammar.from_text('S -> "a" S | "b"')
    m = g.production_map(np.array([0.25, 0.75]))
    assert m[("S", 1)] == 0.75 and list(m) == [("S", 0), ("S", 1)]
    assert m.row("S").tolist() == [0.25, 0.75]
    with pytest.raises(ValueError):
        m.array[0] = 1


def test_not_productive_names_the_rules_with_a_hint():
    with pytest.raises(NotProductive, match="no production of A finishes without A"):
        Grammar.from_text('S -> A | "b"\nA -> A "x"')
    with pytest.raises(NotProductive, match="rule Z has no productions"):
        Grammar({"S": [[Ref("Z"), "a"]], "Z": []})


def test_unknown_names_list_what_exists():
    g = Grammar.from_text('S -> "a" S | "b"')
    for lookup in (lambda: g.rule("T"), lambda: g.production("S", 5), lambda: g.production("T", 0),
                   lambda: g.component("T"), lambda: g.production_map(np.ones(2))[("S", 9)],
                   lambda: g.rule_map(np.ones(1))["T"], lambda: g.production_map(np.ones(2)).row("T")):
        with pytest.raises(UnknownName) as err:
            lookup()
        assert isinstance(err.value, KeyError) and isinstance(err.value, ScfgError)
        assert "'S'" in str(err.value)


def test_production_content():
    p = Grammar({"S": [([Ref("S"), "x", Ref("S")], {"cost": 1.5, "label": "pair"}), ["y"]]}).production("S", 0)
    assert p.content == ProductionContent(("x",), 1.5, "pair", 2)
