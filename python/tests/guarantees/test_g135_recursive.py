"""G135 -- a share profile on a recursive program, and the readings of the program's own rows.

Guarantee G135 (quoted):

    "A share profile on the vertex skeleton of a recursive Markov chain, productive, at a charge with a charge floor
    (at finitely many vertices a per-rule charge floor), prices a strictly positive law whose tree from every vertex
    is finite with probability one, its expected number of nodes at most the solved charge over the least charge"
    "Where every called inlet has finitely many returnable outlets, a share profile on the skeleton at every outlet,
    productive, at a charge with a charge floor, prices a strictly positive law whose chain returns from every vertex
    with probability one, its expected charge at most the solved charge and its expected visits at most the solved
    charge over the least charge"
    "with two outlets the chain priced on the vertex skeleton need not return, and a chain that returns at finite
    expected visits need not be priced at every outlet (IX.143)"
    "at finitely many vertices a vertex returns with probability one iff every vertex it reaches can finish and the
    spectral radius on them is at most one"
    "With several outlets the outcome table, a weight table read and never installed, has the probabilities of
    returning by each outlet as its least solution, and the law it conditions there is the chain conditioned on the
    outlet it leaves by, with its expected charge and size (IX.128)"

Clauses: IX.141, IX.143(b)–(f), IX.127(b), IX.128(a), (b), (d). Lean:
`PricedGrammars.Book.ChapterIX.pricedLaw_tree_finite_of_hasPerRuleChargeFloor`,
`PricedGrammars.Book.ChapterIX.pricedLaw_everyOutlet_returns_of_finite`,
`PricedGrammars.Book.ChapterIX.everyOutlet_chart_iff`,
`PricedGrammars.Book.ChapterIX.witness_chosenOutlet_returns_lt_one`,
`PricedGrammars.Book.ChapterIX.witness_everyOutlet_returns_not_priced`,
`PricedGrammars.Book.ChapterIX.vertexLaw_returns_iff`, `PricedGrammars.Book.ChapterIX.outcomeProb_equations`,
`PricedGrammars.Book.ChapterIX.outletConditionedLaw_expectedCharge_tsum`. Public entry: `scfg.RecursiveChain`
(`price`, `profile_of`, `returning`, `outcome_probabilities`, `conditioned_on_outlet`).
"""

from __future__ import annotations

import math
from fractions import Fraction as F

import pytest

from scfg.errors import Refused, Undecided
from scfg.recursive import EVERY_OUTLET, NOT_SETTLED, NR, OUTLET, VERTEX, Call, RecursiveChain


def close(x, exact, tol=1e-12):
    return abs(F(x) - F(exact)) <= tol * max(1, abs(F(exact)))


def w95():
    # IX.W95: routine A: a steps to c1, c1′, xA; c1 and c1′ call b (rv(c1, x1) = e1, rv(c1, x2) = xA,
    # rv(c1′, x1) = xA, rv(c1′, x2) = e1); e1, e2 call a (rv(e1, xA) = e2, rv(e2, xA) = xA). Routine B: b steps to
    # its outlets x1, x2. The program's own rows enter only through its steps: any positive rows do.
    return RecursiveChain({
        "A": {"a": {"c1": F(1, 3), "c1p": F(1, 3), "xA": F(1, 3)}, "c1": Call("b", {"x1": "e1", "x2": "xA"}),
              "c1p": Call("b", {"x1": "xA", "x2": "e1"}), "e1": Call("a", {"xA": "e2"}), "e2": Call("a", {"xA": "xA"}),
              "xA": OUTLET},
        "B": {"b": {"x1": F(1, 2), "x2": F(1, 2)}, "x1": OUTLET, "x2": OUTLET}})


def w95_with(rows):
    # IX.W95 with the rows of the law below as its own rows (the steps, so the skeletons, are W95's)
    return RecursiveChain({
        "A": {"a": dict(rows["a"]), "c1": Call("b", {"x1": "e1", "x2": "xA"}), "c1p": Call("b", {"x1": "xA", "x2": "e1"}),
              "e1": Call("a", {"xA": "e2"}), "e2": Call("a", {"xA": "xA"}), "xA": OUTLET},
        "B": {"b": dict(rows["b"]), "x1": OUTLET, "x2": OUTLET}})


def w96():
    # IX.W96: tr(a, c) = 9/10, tr(a, xA) = 1/10; c calls b (rv(c, x1) = xA, rv(c, x2) = e1); e1, e2 call a;
    # tr(b, x1) = 9/10, tr(b, x2) = 1/10
    return RecursiveChain({
        "A": {"a": {"c": F(9, 10), "xA": F(1, 10)}, "c": Call("b", {"x1": "xA", "x2": "e1"}),
              "e1": Call("a", {"xA": "e2"}), "e2": Call("a", {"xA": "xA"}), "xA": OUTLET},
        "B": {"b": {"x1": F(9, 10), "x2": F(1, 10)}, "x1": OUTLET, "x2": OUTLET}})


CHARGES = [None, {"a": 2, "b": F(1, 2), "c1": 3, "c1p": 1, "e1": F(5, 4), "e2": 1, "xA": 1, "x1": 7, "x2": 1}]


@pytest.mark.parametrize("chosen", ["x1", "x2"])
@pytest.mark.parametrize("charge", CHARGES)
def test_w95_on_the_vertex_skeleton_the_tree_finishes_and_the_chain_need_not_return(chosen, charge):
    # IX.143(e): whichever outlet the vertex skeleton names, at every charge some profile prices the law with a: 1/20
    # to xA, 1/20 to the call naming e1, 9/10 to the other; b: 1/10 to the named outlet. Its tree has expected size
    # 11/2 from a, while the chain with its rows returns from a with probability 37/163 (t = 37/200 + (163/200)t²).
    c = w95()
    names_e1, other = ("c1", "c1p") if chosen == "x1" else ("c1p", "c1")
    law = {"a": {"xA": F(1, 20), names_e1: F(1, 20), other: F(9, 10)},
           "b": {chosen: F(1, 10), ("x2" if chosen == "x1" else "x1"): F(9, 10)}}
    profile = w95_with(law).profile_of(charge, skeleton=VERTEX, chosen={"B": chosen})  # the chart of a program's rows
    p = c.price(profile, charge, skeleton=VERTEX, chosen={"B": chosen})
    for v, row in law.items():
        for w, q in row.items():
            assert close(p.rows[v][w], q, 1e-9)
    # at the unit charge the expected size is the solved charge itself, so the bound holds with equality
    assert close(p.expected_size("a"), F(11, 2), 1e-9) and p.expected_size("a") <= p.expected_nodes_bound("a") * (1 + 1e-12)
    assert not p.returns and any(cl.startswith("IX.141") for cl in p.claims)
    assert not any(cl.startswith("IX.143(b)") for cl in p.claims)
    ot = p.chain().outcome_probabilities().table["a"]
    assert close(ot["xA"], F(37, 163), 1e-9) and close(ot[NR], F(126, 163), 1e-9)
    with pytest.raises(Refused, match=r"IX\.143"):
        p.tail_bound("a", 5)


@pytest.mark.parametrize("charge", CHARGES)
def test_w95_at_every_outlet_the_priced_chain_returns_within_its_bounds(charge):
    c = w95()
    p = c.price(charge=charge)
    assert p.skeleton == EVERY_OUTLET and p.returns
    q = p.chain()
    ot = q.outcome_probabilities().table
    gamma = charge or dict.fromkeys(c.kind, 1)
    for v in c.kind:
        outs = [x for x in c.outlets[c.routine_of[v]] if ot[v][x] > 0]  # an outlet `v` cannot return by adds nothing
        assert close(sum(ot[v][x] for x in outs), 1, 1e-9) and ot[v][NR] < 1e-9
        visits = sum(ot[v][x] * q.conditioned_on_outlet(v, x).expected for x in outs)
        charged = sum(ot[v][x] * q.conditioned_on_outlet(v, x, gamma).expected for x in outs)
        assert visits <= p.expected_nodes_bound(v) * (1 + 1e-12)
        assert charged <= p.solved_charge[v] * (1 + 1e-12)


def test_w96_returns_with_probability_one_and_no_profile_prices_it():
    c = w96()
    assert "c -> b xA e1" in c.skeleton_at_every_outlet().to_text()
    ot = c.outcome_probabilities().table["a"]
    assert close(ot["xA"], 1, 1e-12) and ot[NR] < 1e-12
    assert close(c.conditioned_on_outlet("a", "xA").expected, F(244, 41), 1e-9)  # expected visits 244/41
    for charge in (None, {"a": 3, "c": 1, "e1": 1, "e2": 2, "xA": 1, "b": 1, "x1": 1, "x2": 5}):
        with pytest.raises(Refused, match=r"IX\.143\(c\).*IX\.143\(f\)") as err:
            c.profile_of(charge=charge)
        assert not isinstance(err.value, Undecided)  # the certified refusal, not "not placed"
    assert set(c.profile_of(skeleton=VERTEX)) == {"a", "b"}  # on the vertex skeleton the rows are priced (IX.23(c))


@pytest.mark.parametrize("pc", [F(1, 5), F(1, 3), F(1, 2), F(3, 5), F(2, 3)])
def test_the_one_outlet_criterion_is_evaluated_on_the_rows(pc):
    # IX.W73: q(e) is the least root of q = (1 − pc) + pc·q², min(1, (1 − pc)/pc); returning with probability one
    # exactly up to pc = 1/2, where ρ = 1
    c = RecursiveChain({"A": {"e": {"c1": pc, "x": 1 - pc}, "c1": Call("e", {"x": "c2"}), "c2": Call("e", {"x": "x"}),
                              "x": OUTLET}})
    r = c.returning("e")
    assert close(r.probability, min(F(1), (1 - pc) / pc), 1e-9)
    assert r.returns_with_probability_one is (pc <= F(1, 2)) and r.certified


@pytest.mark.parametrize("pc", [F(1, 2) + F(1, 10**14), F(1, 2) - F(1, 10**14)])
def test_no_false_verdict_within_rounding_of_the_edge(pc):
    # IX.W73 at pc = 1/2 ± 1e-14: the truth is q < 1 above, a finite expected size ≈ 1.5e14 below; a verdict, where
    # one is issued, agrees with it, and no expected reward is given as a value the floats cannot settle
    c = RecursiveChain({"A": {"e": {"c1": pc, "x": 1 - pc}, "c1": Call("e", {"x": "c2"}), "c2": Call("e", {"x": "x"}),
                              "x": OUTLET}})
    r, w = c.returning("e"), c.reward("e")
    assert r.returns_with_probability_one is not (pc > F(1, 2))  # a false verdict (True above the edge, False below) fails here
    assert w.value is None or (w.value == math.inf) is (pc > F(1, 2))  # so does a false value
    assert w.value is not None or w.reason == NOT_SETTLED  # and where the floats have no digits the reading says so


def test_w74_the_least_solution_and_the_chain_conditioned_on_its_outlet():
    # IX.W74: the least solution u1 = 1/2, u2 = 1/4, not the other fixed point (5 − √5)/4, (√5 − 1)/4; conditioned on
    # x1 and on x2 the expected sizes are 26 and 17
    c = RecursiveChain({"A": {"e": {"c": F(2, 3), "x1": F(1, 6), "x2": F(1, 6)}, "c": Call("e", {"x1": "c2", "x2": "x1"}),
                              "c2": Call("e", {"x1": "x1", "x2": "x2"}), "x1": OUTLET, "x2": OUTLET}})
    t = c.outcome_probabilities().table["e"]
    assert close(t["x1"], F(1, 2)) and close(t["x2"], F(1, 4)) and close(t[NR], F(1, 4))
    assert close(c.conditioned_on_outlet("e", "x1").expected, 26) and close(c.conditioned_on_outlet("e", "x2").expected, 17)
