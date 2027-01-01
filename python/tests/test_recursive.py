"""`scfg.recursive`: a recursive program's skeletons, its pricing and the readings of its own rows (IX.D37).

Every number below is the book's (IX.W73, IX.W74) or worked by hand in exact fractions in the
comment beside it; a float result is compared with the exact value, never with another call of the module.
"""

from __future__ import annotations

import math
from fractions import Fraction as F

import numpy as np
import pytest

import scfg
from scfg import phases
from scfg.errors import InvalidArgument, NotProductive, Refused, Undecided, WrongType
from scfg.recursive import EVERY_OUTLET, NOT_SETTLED, NR, OUTLET, VERTEX, Call, RecursiveChain

TOL = 1e-12


def close(x, exact, tol=TOL):
    return abs(F(x) - F(exact)) <= tol * max(1, abs(F(exact)))


def w73(pc):
    # IX.W73: one routine, inlet e, outlet x; tr(e, c1) = pc, tr(e, x) = 1 − pc; c1 calls e returning to c2, c2 calls
    # e returning to x
    return RecursiveChain({"A": {"e": {"c1": pc, "x": 1 - pc}, "c1": Call("e", {"x": "c2"}),
                                 "c2": Call("e", {"x": "x"}), "x": OUTLET}})


def w74():
    # IX.W74: one routine with two outlets; tr(e, ·) = (2/3, 1/6, 1/6) on (c, x1, x2); rv(c, x1) = c2, rv(c, x2) = x1;
    # rv(c2, xi) = xi
    return RecursiveChain({"A": {"e": {"c": F(2, 3), "x1": F(1, 6), "x2": F(1, 6)},
                                 "c": Call("e", {"x1": "c2", "x2": "x1"}), "c2": Call("e", {"x1": "x1", "x2": "x2"}),
                                 "x1": OUTLET, "x2": OUTLET}})


def two_routines():
    # two routines, each with two outlets; f loops forever, so the run from b fails to return with probability 1/4:
    # ot(b, ·) = (1/2, 1/4) on (x1, x2). From a: u = ot(a, xA) = 1/4 + (1/2)(1/2 + u/4), so u = 4/7;
    # w = ot(a, yA) = 1/4 + (1/2)(w/4), so w = 2/7; ot(a, nr) = 1/7. At c: ot(c, xA) = 1/2 + u/4 = 9/14,
    # ot(c, yA) = w/4 = 1/14, ot(c, nr) = 2/7.
    return RecursiveChain({"A": {"a": {"c": F(1, 2), "xA": F(1, 4), "yA": F(1, 4)}, "c": Call("b", {"x1": "xA", "x2": "a"}),
                                 "xA": OUTLET, "yA": OUTLET},
                           "B": {"b": {"x1": F(1, 2), "x2": F(1, 4), "f": F(1, 4)}, "f": {"f": 1},
                                 "x1": OUTLET, "x2": OUTLET}})


# -- the description ------------------------------------------------------------------------------------------


def test_w73_vertex_skeleton_is_the_designs():
    g = w73(F(1, 3)).vertex_skeleton()
    assert g.to_text().split("\n")[:4] == ["e -> c1 | x", "c1 -> e c2", "c2 -> e x", "x -> ε"]


@pytest.mark.parametrize("row", [{"c1": F(1, 3), "x": F(1, 2)}, {"c1": F(2, 3), "x": F(1, 2)}, {"c1": 0.5, "x": 0.4}])
def test_a_row_summing_below_or_above_one_is_refused_never_rescaled(row):
    with pytest.raises(InvalidArgument, match="not one"):
        RecursiveChain({"A": {"e": row, "c1": OUTLET, "x": OUTLET}})


def test_exact_rows_sum_exactly_and_float_rows_within_the_tolerance():
    RecursiveChain({"A": {"e": {"x": F(1, 3), "y": F(1, 3), "z": F(1, 3)}, "x": OUTLET, "y": OUTLET, "z": OUTLET}})
    RecursiveChain({"A": {"e": {"x": 0.3, "y": 0.7}, "x": OUTLET, "y": OUTLET}})  # the doubles sum to 1 − 5.6e-17


@pytest.mark.parametrize("routines, message", [
    ({"A": {"e": {"x": 1}, "x": OUTLET}, "B": {"x": OUTLET}}, "one routine"),
    ({"A": {"e": {"y": 1}, "x": OUTLET}, "B": {"y": OUTLET}}, "not a vertex of its routine"),
    ({"A": {"c": Call("b", {}), "x": OUTLET}, "B": {"b": {"y": 1}, "y": OUTLET}}, "return vertices"),
    ({"A": {"c": Call("b", {"y": "z"}), "x": OUTLET}, "B": {"b": {"y": 1}, "y": OUTLET, "z": OUTLET}}, "return"),
    ({"A": {"c": Call("q", {}), "x": OUTLET}}, "inlet"),
    ({"A": {"nr": OUTLET}}, "nr"),
])
def test_an_invalid_description_is_refused_with_its_vertex(routines, message):
    with pytest.raises(InvalidArgument, match=message):
        RecursiveChain(routines)


def test_wrong_kinds_say_what_to_pass():
    with pytest.raises(WrongType):
        RecursiveChain({"A": {"e": 3}})
    with pytest.raises(WrongType):
        RecursiveChain({"A": {"e": {"x": "half"}, "x": OUTLET}})


def test_the_description_is_copied_and_read_only():
    row = {"c1": F(1, 3), "x": F(2, 3)}
    spec = {"A": {"e": row, "c1": Call("e", {"x": "c2"}), "c2": Call("e", {"x": "x"}), "x": OUTLET}}
    c = RecursiveChain(spec)
    before = (c.returning().probability, c.reward().value, c.price().solved_charge["e"])
    row["c1"], row["x"] = F(2), F(1)  # the caller's row now sums to 3; nothing read from it changes
    assert (c.returning().probability, c.reward().value, c.price().solved_charge["e"]) == before
    assert close(before[1], 8)  # IX.W73 at pc = 1/3: expected size 8
    with pytest.raises(TypeError):
        c.rows["e"]["c1"] = F(1, 2)
    with pytest.raises(InvalidArgument):
        RecursiveChain(spec)


def test_calling_twice_gives_the_same_numbers():
    c = w74()
    assert c.outcome_probabilities() == c.outcome_probabilities()
    assert c.conditioned_on_outlet("e", "x1").expected == c.conditioned_on_outlet("e", "x1").expected
    p, q = w73(F(1, 3)).price(), w73(F(1, 3)).price()
    assert p.solved_charge == q.solved_charge and p.rows == q.rows and p.claims == q.claims


def test_returnable_outlets_and_the_skeleton_at_every_outlet():
    c = w74()
    assert c.returnable_outlets()["e"] == {"x1", "x2"} and c.returnable_outlets()["c"] == {"x1", "x2"}
    g = c.skeleton_at_every_outlet()
    assert "c -> e c2 x1" in g.to_text() and "c2 -> e x1 x2" in g.to_text()


def test_a_skeleton_that_is_not_productive_is_refused_naming_the_rule():
    with pytest.raises(NotProductive) as err:
        two_routines().vertex_skeleton("b")
    assert err.value.rules == ("f",)
    with pytest.raises(NotProductive):
        two_routines().price()


# -- the pricing (IX.141, IX.143) --------------------------------------------------------------------------------


def test_w73_priced_at_the_unit_charge_and_equal_shares():
    # Γ̄(c2) = E + 2, Γ̄(c1) = 2E + 3, E = 2/(1/(2E + 4) + 1/2): E² − E − 8 = 0, E = (1 + √33)/2 = 3.37228…;
    # the priced step to c1 is E/(4E + 8) = 0.15693…
    p = w73(F(1, 3)).price()
    E = p.solved_charge["e"]
    assert abs(E * E - E - 8) < 1e-12 and 3.37228 < E < 3.37229
    assert abs(p.rows["e"]["c1"] - E / (4 * E + 8)) < 1e-15 and 0.15692 < p.rows["e"]["c1"] < 0.15694
    assert abs(p.rows["e"]["c1"] + p.rows["e"]["x"] - 1) < 1e-15
    assert p.skeleton == VERTEX and p.returns and any(c.startswith("IX.143(b)") for c in p.claims)
    assert p.expected_size("e") <= p.expected_nodes_bound("e") * (1 + 1e-14) and p.tail_bound("e", 10) == p.expected_nodes_bound("e") / 10


def test_the_priced_chain_is_a_new_program_and_returns():
    c = w73(F(2, 3))
    p = c.price()
    q = p.chain()
    assert c.rows["e"]["c1"] == F(2, 3) and q.rows["e"]["c1"] == p.rows["e"]["c1"]
    assert q.returning().returns_with_probability_one and q.returning().phase == "subcritical"


def test_profile_of_reads_back_the_profile_that_prices_the_priced_rows():
    c = w73(F(1, 3))
    profile = {"e": {"c1": F(1, 5), "x": F(4, 5)}}
    p = c.price(profile, charge={"e": 2, "c1": 1, "c2": 3, "x": F(1, 2)})
    back = p.chain().profile_of(charge={"e": 2, "c1": 1, "c2": 3, "x": F(1, 2)})
    assert close(back["e"]["c1"], F(1, 5), 1e-9) and close(back["e"]["x"], F(4, 5), 1e-9)


def test_profiles_and_charges_are_checked():
    c = w73(F(1, 3))
    with pytest.raises(InvalidArgument, match="not one"):
        c.price({"e": {"c1": F(1, 2), "x": F(1, 4)}})
    with pytest.raises(InvalidArgument, match="positive"):
        c.price(charge={"e": 0, "c1": 1, "c2": 1, "x": 1})
    with pytest.raises(InvalidArgument, match="no value"):
        c.price(charge={"e": 1})
    with pytest.raises(InvalidArgument, match="not an ordinary vertex"):
        c.price({"x": {"x": 1}})


# -- the readings of the program's own rows (IX.127) --------------------------------------------------------------


@pytest.mark.parametrize("pc, q, returns, phase, size", [
    (F(3, 10), 1, True, "subcritical", F(13, 2)),  # (2 + 2pc)/(1 − 2pc) = 2.6/0.4
    (F(1, 3), 1, True, "subcritical", 8),
    (F(2, 3), F(1, 2), False, "supercritical", math.inf),  # least root of q = 1/3 + (2/3)q²
])
def test_w73_against_its_call_probability(pc, q, returns, phase, size):
    c = w73(pc)
    r = c.returning("e")
    assert close(r.probability, q, 1e-9) and r.returns_with_probability_one is returns and r.phase == phase
    assert r.certified and r.reason is None
    v = c.reward("e").value
    assert v == size if size == math.inf else close(v, size, 1e-12)


@pytest.mark.parametrize("off", [F(0), F(1, 10**14), F(1, 10**30)])
def test_w73_at_and_within_rounding_of_the_edge_is_settled_on_the_rows_given(off):
    # at pc = 1/2 the radius is one: q = 1 and the expected size is infinite. Above it q = (1 − pc)/pc < 1, below it the
    # expected size is (2 + 2pc)/(1 − 2pc), finite and past what the floats resolve. 1/2 ± 1e-30 is 1/2 as a double: the
    # verdict is read on the fractions
    for pc in {F(1, 2) + off, F(1, 2) - off}:
        c = w73(pc)
        r, w = c.returning("e"), c.reward("e")
        assert r.certified and r.returns_with_probability_one is (pc <= F(1, 2)) and r.reason is None
        assert r.phase == ("critical" if pc == F(1, 2) else "supercritical" if pc > F(1, 2) else "subcritical")
        assert w.value == math.inf if pc >= F(1, 2) else w.value is None and w.reason == NOT_SETTLED
        assert c.conditioned_on_returning("e").reason is None
        with pytest.raises(Refused, match="no share profile" if pc >= F(1, 2) else "not placed") as err:
            c.profile_of()
        assert isinstance(err.value, Undecided) is (pc < F(1, 2))


def test_a_program_too_large_for_exact_arithmetic_is_not_settled(monkeypatch):
    monkeypatch.setattr(phases, "EXACT_RULES", 1)
    c = w73(F(1, 2))
    r, w, rows = c.returning("e"), c.reward("e"), c.conditioned_on_returning("e")
    assert r.phase == "critical" and not r.certified and r.returns_with_probability_one is None and r.reason == NOT_SETTLED
    assert w.value is None and w.returns_with_probability_one is None and w.reason == NOT_SETTLED
    assert rows.reason == NOT_SETTLED and set(rows["e"]) == {"c1", "x"}
    with pytest.raises(Undecided, match="not placed") as err:
        c.profile_of()
    assert "no share profile" not in err.value.reason


def test_a_certified_reading_near_the_edge_keeps_its_verdict():
    c = w73(F(1, 2) - F(1, 10**12))  # (2 + 2pc)/(1 − 2pc) = 1.5e12 − 1: certified subcritical
    r = c.returning("e")
    assert r.certified and r.returns_with_probability_one is True and r.reason is None
    assert close(c.reward("e").value, F(3, 2) * 10**12 - 1, 1e-3)
    assert w73(F(1, 2) + F(1, 10**12)).returning("e").returns_with_probability_one is False


def test_profile_of_refuses_a_certified_supercritical_law_on_the_vertex_skeleton():
    with pytest.raises(Refused, match=r"IX\.23\(c\)") as err:
        w73(F(2, 3)).profile_of()
    assert not isinstance(err.value, Undecided) and "certified supercritical" in err.value.reason
    assert "IX.143" not in err.value.reason
    with pytest.raises(Refused, match="certified above one") as err:  # no rounded radius that reads as one
        w73(F(1, 2) + F(1, 10**12)).profile_of()
    assert "spectral radius 1)" not in err.value.reason and "estimate 1.0000000000007" in err.value.reason


@pytest.mark.parametrize("pc", [F(1, 2) - F(1, 10**8), F(1, 2) + F(1, 10**8)])
def test_the_outcome_readings_near_the_edge_refuse_as_undecided(pc):
    # IX.W73 within 1e-8 of its edge: the outcome table's tree total is not placed within rounding; nothing claimed
    with pytest.raises(Undecided):
        w73(pc).outcome_probabilities()
    with pytest.raises(Undecided):
        w73(pc).conditioned_on_outlet("e", "x")


def test_w73_radius_is_the_root_of_the_cubic():
    # IX.W73: ρ³ = pc·ρ + pc on {e, c1, c2}
    rho = w73(F(3, 10)).returning().spectral_radius
    assert abs(rho**3 - 0.3 * rho - 0.3) < 1e-12


def test_w73_conditioned_on_returning_is_the_law_at_one_third():
    rows = w73(F(2, 3)).conditioned_on_returning("e")
    assert close(rows["e"]["c1"], F(1, 3)) and close(rows["e"]["x"], F(2, 3)) and rows.reason is None


def test_a_reward_with_zeros_is_computed_where_subcritical_and_refused_past_the_edge():
    # reward one at the outlet only: the expected visits to x. At pc = 1/3, f(c2) = f(e) + 1, f(c1) = f(e) + f(c2),
    # f(e) = 2/3 + (1/3)(2f(e) + 1), so f(e) = 3
    assert close(w73(F(1, 3)).reward("e", {"x": 1, "e": 0, "c1": 0, "c2": 0}).value, 3)
    with pytest.raises(Refused, match="not subcritical"):
        w73(F(2, 3)).reward("e", {"x": 1, "e": 0, "c1": 0, "c2": 0})


def test_a_vertex_that_reaches_one_that_cannot_finish_returns_below_one():
    c = RecursiveChain({"A": {"a": {"x": F(1, 2), "f": F(1, 2)}, "f": {"f": 1}, "x": OUTLET}})
    r = c.returning("a")
    assert r.probability == 0.5 and r.returns_with_probability_one is False and r.cannot_finish == ("f",) and r.certified
    assert dict(c.conditioned_on_returning("a")["a"]) == {"x": 1.0, "f": 0.0}  # it returned, so it stepped to x
    with pytest.raises(NotProductive) as err:  # documented: NotProductive naming the vertex
        c.reward("a")
    assert err.value.rules == ("f",)
    assert c.returning("f").probability == 0.0
    with pytest.raises(Refused, match="probability zero"):
        c.conditioned_on_returning("f")


def test_the_rows_conditioned_on_returning_past_a_vertex_that_cannot_finish():
    # W73 with a trap: e steps to c1 with 1/3, to x with 1/3, to a loop with 1/3: q = 1/3 + q²/3, q = (3 − √5)/2, and
    # given that it returns e stepped to c1 with probability q²/3/q = q/3
    c = RecursiveChain({"A": {"e": {"c1": F(1, 3), "x": F(1, 3), "f": F(1, 3)}, "c1": Call("e", {"x": "c2"}),
                              "c2": Call("e", {"x": "x"}), "f": {"f": 1}, "x": OUTLET}})
    q = (3 - math.sqrt(5)) / 2
    r, rows = c.returning(), c.conditioned_on_returning()
    assert close(r.probability, q) and r.cannot_finish == ("f",) and set(rows) == {"e"}
    assert close(rows["e"]["c1"], q / 3) and close(rows["e"]["x"], 1 - q / 3) and rows["e"]["f"] == 0.0


def test_several_outlets_refuse_the_one_outlet_readings_and_name_the_criterion():
    for read in ("reward", "conditioned_on_returning"):
        with pytest.raises(Refused, match=r"IX\.273\(b\)"):
            getattr(w74(), read)("e")


# -- several outlets: the verdict (IX.273) ----------------------------------------------------------------------


def two_answers(hit, dead):
    """`n` answers yes with `hit`, no with `dead`, else asks itself once and, on a no, once more. With `b` the probability
    of a no, a run that returns surely has b = dead + L·b², L = 1 − hit − dead."""
    return RecursiveChain({"S": {"n": {"hit": hit, "dead": dead, "L": 1 - hit - dead}, "hit": {"yes": 1}, "dead": {"no": 1},
                                 "L": Call("n", {"yes": "yes", "no": "R"}), "R": Call("n", {"yes": "yes", "no": "no"}),
                                 "yes": OUTLET, "no": OUTLET}})


def a_coin_that_calls(p):
    """`e` calls itself twice with `p`, else returns by x or by y, each with (1 − p)/2: the count of pending calls is
    W73's, so the run returns surely iff p ≤ 1/2; by symmetry it returns by x and y with the same probability."""
    return RecursiveChain({"A": {"e": {"c": p, "x": (1 - p) / 2, "y": (1 - p) / 2}, "c": Call("e", {"x": "d", "y": "d2"}),
                                 "d": Call("e", {"x": "x", "y": "y"}), "d2": Call("e", {"x": "y", "y": "x"}),
                                 "x": OUTLET, "y": OUTLET}})


def test_a_program_with_two_outlets_that_surely_returns_says_so():
    # L = 1/2: b = 1 − √(1 − 2 dead) < 1 solves b = dead + b²/2, and the calls made by one call, L(1 + b) < 1, die out
    for hit, dead in ((F(1, 5), F(3, 10)), (F(1, 100), F(49, 100)), (F(1, 10**9), F(1, 2) - F(1, 10**9))):
        r = two_answers(hit, dead).returning("n")
        assert r.returns_with_probability_one is True and r.certified and r.probability == 1.0 and r.reason is None
        assert r.phase is None and r.spectral_radius is None


def test_a_program_with_two_outlets_that_may_never_return_says_so():
    # hit = 0, dead = 1/3: b = 1/3 + 2b²/3 has the least root 1/2, so the run returns with probability 1/2
    r = two_answers(F(0), F(1, 3)).returning("n")
    assert r.returns_with_probability_one is False and r.certified and close(r.probability, F(1, 2))
    r = a_coin_that_calls(F(2, 3)).returning()  # as W73 at pc = 2/3
    assert r.returns_with_probability_one is False and close(r.probability, F(1, 2))
    r = w74().returning("e")  # 1/2 + 1/4
    assert r.returns_with_probability_one is False and r.certified and close(r.probability, F(3, 4))


@pytest.mark.parametrize("off", [F(0), F(1, 10**15), -F(1, 10**15)])
def test_two_outlets_at_the_edge_are_settled_at_a_rational_unit_table(off):
    r = a_coin_that_calls(F(1, 2) + off).returning()
    assert r.returns_with_probability_one is (off <= 0) and r.certified


def test_two_outlets_too_close_to_the_edge_are_not_settled():
    # b = 1 − √(2e-12): no rational table of a small denominator solves the equations, and the floats place nothing
    r = two_answers(F(1, 10**12), F(1, 2) - F(1, 10**12)).returning("n")
    assert r.returns_with_probability_one is None and not r.certified and r.reason == NOT_SETTLED


def test_the_verdict_of_two_outlets_agrees_with_the_height_of_the_tree():
    # random programs of two routines: the probability of returning within a call depth and length bounded by the round,
    # t ← F(t) from zero, rises to the outcome probabilities; far from the edge 1500 rounds decide
    rng = np.random.default_rng(7)
    seen = set()
    for _ in range(20):
        def row(targets):
            w = rng.integers(1, 12, len(targets))
            return {v: F(int(k), int(w.sum())) for v, k in zip(targets, w)}

        c = RecursiveChain({"A": {"a": row(["b", "x", "y"]), "b": Call("a", {"x": "a2", "y": "a2"}),
                                  "a2": row(["d", "a", "b"]), "d": Call("g", {"u": "a", "v": "y"}), "x": OUTLET, "y": OUTLET},
                            "B": {"g": row(["h", "u", "v"]), "h": Call("a", {"x": "g", "y": "g"}), "u": OUTLET, "v": OUTLET}})
        t = {(v, x): 0.0 for v in c.kind for x in c.outlets[c.routine_of[v]]}
        for _ in range(1500):
            new = {}
            for v, x in t:
                if c.kind[v] == "outlet":
                    new[v, x] = float(v == x)
                elif c.kind[v] == "ordinary":
                    new[v, x] = sum(float(p) * t[w, x] for w, p in c.rows[v].items())
                else:
                    new[v, x] = sum(t[c.inlet[v], y] * t[rv, x] for y, rv in c.returns[v])
            t = new
        q, r = t["a", "x"] + t["a", "y"], c.returning("a")
        if abs(1 - q) < 1e-9 or q < 0.99:
            assert r.returns_with_probability_one is (q > 0.99) and close(r.probability, F(q), 1e-6)
            seen.add(q > 0.99)
    assert seen == {True, False}


# -- several outlets (IX.128) ------------------------------------------------------------------------------------


def test_w74_outcome_probabilities():
    t = w74().outcome_probabilities().table
    expect = {"e": (F(1, 2), F(1, 4), F(1, 4)), "c": (F(1, 2), F(1, 8), F(3, 8)), "c2": (F(1, 2), F(1, 4), F(1, 4))}
    for v, (a, b, n) in expect.items():
        assert close(t[v]["x1"], a) and close(t[v]["x2"], b) and close(t[v][NR], n)


def test_w74_conditioned_on_its_outlet():
    c = w74()
    one, two = c.conditioned_on_outlet("e", "x1"), c.conditioned_on_outlet("e", "x2")
    assert close(one.expected, 26, 1e-12) and close(two.expected, 17, 1e-12)
    assert [round(q * 6) for _, q in one.rows["e", "x1"]] == [4, 2]   # (2/3, 1/3) on ((c, x1), (x1, x1))
    assert [round(q * 2) for _, q in one.rows["c", "x1"]] == [1, 1]   # (1/2, 1/2)
    assert [round(q * 3) for _, q in two.rows["e", "x2"]] == [1, 2]   # (1/3, 2/3) on ((c, x2), (x2, x2))
    assert close(two.rows["c", "x2"][0][1], 1) and len(two.rows["c", "x2"]) == 1


def test_two_routines_two_outlets_outcome_table():
    t = two_routines().outcome_probabilities()
    assert not t.one_outlet
    expect = {"a": (F(4, 7), F(2, 7), F(1, 7)), "c": (F(9, 14), F(1, 14), F(2, 7))}
    for v, (u, w, n) in expect.items():
        assert close(t.table[v]["xA"], u) and close(t.table[v]["yA"], w) and close(t.table[v][NR], n)
    assert close(t.table["b"]["x1"], F(1, 2)) and close(t.table["b"][NR], F(1, 4))
    assert t.table["f"] == {"x1": 0.0, "x2": 0.0, NR: 1.0}  # f has no finished derivation: ot = 0 (IX.128(a))


def test_two_routines_conditioned_on_the_second_outlet():
    # from (a, yA): (c, yA) at (1/2)(1/14)/(2/7) = 1/8, (yA, yA) at (1/4)/(2/7) = 7/8; (c, yA) → (b, x2)(a, yA) only;
    # the expected size s = 1 + (1/8)(1 + 2 + s) + 7/8, so s = 18/7
    o = two_routines().conditioned_on_outlet("a", "yA")
    assert close(o.ot, F(2, 7)) and close(o.expected, F(18, 7))
    assert close(o.rows["a", "yA"][0][1], F(1, 8)) and close(o.rows["a", "yA"][1][1], F(7, 8))
    with pytest.raises(Refused, match="probability zero"):
        two_routines().conditioned_on_outlet("f", "x1")


def test_the_outcome_skeleton_carries_the_table_read_only():
    o = w74().outcome_skeleton(("c", "x1"))
    row = [o.values[k] for k in o.values if o.pairs[k[0]] == ("c", "x1")]
    assert row == [1, 1]  # IX.W74: a row summing to two
    nr = w74().outcome_skeleton(("c", NR))
    row = [nr.values[k] for k in nr.values if nr.pairs[k[0]] == ("c", NR)]
    assert row == [1, 1, 1]  # IX.D39: ⟨(il(c), nr)⟩ and one per outlet, each at one: one more than the outlets
    with pytest.raises(TypeError):
        o.values[("(c, x1)", 0)] = 0


def test_chosen_is_refused_where_it_would_be_ignored_or_names_nothing():
    c = w74()
    with pytest.raises(InvalidArgument, match="no meaning"):
        c.price(chosen={"A": "x1"})  # the default skeleton here is the skeleton at every outlet
    with pytest.raises(InvalidArgument, match="no meaning"):
        c.price(skeleton=EVERY_OUTLET, chosen={"A": "x1"})
    with pytest.raises(InvalidArgument, match="not a routine"):
        c.price(skeleton=VERTEX, chosen={"Z": "x1"})
    with pytest.raises(InvalidArgument, match="not an outlet"):
        c.vertex_skeleton(chosen={"A": "e"})
    assert c.price(skeleton=VERTEX, chosen={"A": "x2"}).skeleton == VERTEX


def test_the_tree_law_claim_names_its_law():
    p = w73(F(1, 3)).price()
    assert any(cl.startswith("IX.141") and "under its tree law" in cl for cl in p.claims)
    q = w74().price(skeleton=VERTEX)
    assert any("IX.143(e)" in cl for cl in q.claims) and any("several outlets" in cl for cl in q.claims)


def test_scfg_exports_the_program():
    assert scfg.RecursiveChain is RecursiveChain and scfg.recursive.OUTLET is OUTLET
