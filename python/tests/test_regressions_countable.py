"""Targets, countable grammars and recursive programs at inputs where rounding, scale or a slip of the caller's
could give a wrong answer: each right value is computed here, by hand, in exact fractions or by enumeration."""

import sys
from fractions import Fraction as F

import numpy as np
import pytest

import scfg
from scfg import Expect, Grammar, InvalidArgument, Refused, SolveFailed, UnknownName, WrongType
from scfg import countable as cn
from scfg import recursive as rc
from scfg.target import (
    Condition,
    RefusedConditions,
    count_conditions,
    duality_gap,
    from_expected_counts,
    from_frequencies,
    linear_objective,
    solved_charge_targets,
)

HALF = F(1, 2)
CATALAN = 'S -> S S | "a"'  # expected size E: (E − 1)/2 uses of S S and (E + 1)/2 of "a", for every E ≥ 1
EXPR = 'expr -> expr "+" term | term\nterm -> term "*" factor | factor\nfactor -> "x" | "1" | "(" expr ")"'


def catalan():
    return Grammar.from_text(CATALAN).price()


def two_sides(base, answer, conditions):
    """(divergence of the answer, the lower bound its multipliers prove), from the probabilities alone (VI.31(h)):
    `Σ N ln(P/b)` with the uses `N` solved from the answer's rows, and `−ln Z(S) − Σ ζ_i v_i` with `Z` the least
    solution of `Z_R = Σ_p b_p e^{−Σ ζ_i a_i(p)} Π Z`, by iteration from zero."""
    g = base.grammar
    b, P = np.array(base.probabilities.array), np.array(answer.priced.probabilities.array)
    C, rule = np.asarray(g.C_sparse.todense(), dtype=float), g.prod_rule
    n = len(g.rules)
    M = np.zeros((n, n))
    np.add.at(M, rule, P[:, None] * C)
    N = np.linalg.solve(np.eye(n) - M.T, np.eye(n)[g.start_index])[rule] * P
    tilt = b.copy()
    dual = 0.0
    for z, c in zip(answer.multipliers, conditions):
        a = c.expression.coefficients(g, np.ones(len(b)))
        tilt *= np.exp(-z * a)
        dual -= z * c.bound
    Z = np.zeros(n)
    for _ in range(200_000):
        new = np.bincount(rule, tilt * np.prod(np.where(C > 0, Z[None, :] ** C, 1.0), axis=1), minlength=n)
        if np.max(np.abs(new - Z)) < 1e-16:
            break
        Z = new
    return float(N @ np.log(P / b)), dual - np.log(Z[g.start_index]), N


# -- count conditions ------------------------------------------------------------------------------------------


@pytest.mark.parametrize("E", [1e10, 1e13, 1e15])
def test_a_large_expected_size_is_never_said_to_be_impossible(E):
    p = catalan()
    for ask in (lambda: count_conditions(p, Expect.total_size() == E), lambda: p.with_expected_size(E)):
        try:
            ask()
        except RefusedConditions as err:
            pytest.fail(f"refused, though (E−1)/2 and (E+1)/2 uses have the expected size {E}: {err}")
        except SolveFailed:
            pass  # out of the floats' reach, and said so


def test_a_refusal_certificate_holds_in_exact_arithmetic():
    # an expected size below one: no derivation has fewer than one node
    with pytest.raises(RefusedConditions) as err:
        count_conditions(catalan(), Expect.total_size() <= 0.5)
    k = err.value.certificate
    assert k.verify() and k.total < 0 and min(k.reduced_costs.array) >= 0


def test_conditions_in_very_different_units_are_read_each_in_its_own():
    # 1e13 is the charge of S S: U0·1e13 + U1 ≤ 1e14 allows U0 up to about 10, and U1 ≥ 2 needs U0 ≥ 1
    q = Grammar.from_text(CATALAN).price(charge={("S", 0): 1e13, ("S", 1): 1.0})
    conditions = [Expect.total_charge() <= 1e14, Expect(("S", 1)) >= 2]
    law = count_conditions(q, conditions)
    charge, uses = law.values
    assert charge <= 1e14 * (1 + 1e-9) and uses >= 2 - 1e-9
    # the largest U1 = U0 + 1 under U0·1e13 + U0 + 1 = 1e14
    best = linear_objective(q, Expect(("S", 1)), conditions).value
    assert best == pytest.approx(float((10**14 - 1) / F(10**13 + 1) + 1), rel=1e-9)


@pytest.mark.parametrize("unit", [1e-9, 1e-3, 1.0, 1e6, 1e12])
def test_the_unit_of_a_condition_changes_no_outcome(unit):
    p = catalan()
    with pytest.raises(RefusedConditions):  # the start is used at least once
        count_conditions(p, unit * Expect("S") <= 0.5 * unit)
    law = count_conditions(p, unit * Expect("S") == 5 * unit)
    np.testing.assert_allclose(law.priced.probabilities.array, [2 / 5, 3 / 5], rtol=1e-7)  # uses 2 and 3 of 5


def test_two_small_requests_with_room_are_answered_at_the_closest_law():
    cases = [
        ('R0 -> "a" | R1 | R1 R1 R1\nR1 -> "a" | R2 R2\nR2 -> "a" | R2',
         {"R0": [1.5186, 1.1869, .2945], "R1": [1.1226, .8774], "R2": [1.1226, .8774]},
         [[0, 2, 0, 1, 1, -1, -1], [2, 1, 0, 0, 0, 0, 2], [0, 0, 0, 1, 0, 0, 0]], [-.492, .536, .078],
         ["<=", "==", "=="]),
        ('R0 -> "a" | R1\nR1 -> "a" | R2 | R3 R1 R3 | R1\nR2 -> "a" | R0 R1 R0\nR3 -> "a" | R0 R2',
         {"R0": [1.1294, .8706], "R1": [1.5475, 1.1929, .8536, .4060], "R2": [1.1294, .8706], "R3": [1.1294, .8706]},
         [[-1, 2, 2, -1, 1, 0, 1, 2, 2, -1], [1, 1, 0, -1, 2, 0, 0, 0, 2, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0]],
         [-.814, 5.294, 1.143], ["<=", ">=", "=="]),
    ]
    for text, shares, A, b, senses in cases:
        g = Grammar.from_text(text)
        base = g.price(shares=shares)
        conditions = [Condition(Expect({p.key: a[k] for k, p in enumerate(g.productions) if a[k]}), s, v)
                      for a, v, s in zip(A, b, senses)]
        law = count_conditions(base, conditions)
        divergence, bound, N = two_sides(base, law, conditions)
        for a, v, s in zip(A, b, senses):  # the uses meet the conditions
            got = float(np.dot(a, N))
            assert abs(got - v) < 1e-6 or (s == "<=" and got < v) or (s == ">=" and got > v)
        assert divergence == pytest.approx(bound, abs=1e-6)  # no law that meets them is closer
        assert law.divergence == pytest.approx(divergence, rel=1e-8)


def test_an_inequality_with_a_multiplier_is_met_with_equality():
    p = Grammar.from_text(EXPR).price()
    at_least, equal = (count_conditions(p, c) for c in (Expect.total_size() >= 1e6, Expect.total_size() == 1e6))
    # the base's size is below 1e6, so the closest law under ≥ is the closest under ==
    assert at_least.values[0] == pytest.approx(1e6, rel=1e-6)
    assert at_least.divergence == pytest.approx(equal.divergence, abs=1e-3)
    assert at_least.multipliers[0] != 0 and abs(at_least.slackness) < 1e-3


def test_an_equality_at_the_least_size_is_answered_on_the_peeled_grammar():
    for condition in (Expect.total_size() == 1, Expect.total_size() <= 1):
        law = count_conditions(catalan(), condition)
        assert len(law.priced.grammar.productions) == 1  # S → "a" is left
        assert law.priced.probabilities.array.tolist() == [1.0]
        assert law.divergence == pytest.approx(np.log(1 / catalan().probabilities.array[1]), rel=1e-9)


@pytest.mark.parametrize("size", [1e3, 1e4])
def test_the_certified_gap_bound_is_a_bound_on_a_gap(size):
    law = Grammar.from_text(EXPR).price().with_expected_size(size)
    report = law.duality_gap()
    assert report.meets and report.gap_bound >= max(report.gap, 0.0) and report.gap_bound < 1e-2


def test_a_plain_mistake_in_a_condition_gets_the_packages_own_error():
    p = catalan()
    with pytest.raises(InvalidArgument, match="sense"):
        Condition(Expect("S"), "<", 3)
    with pytest.raises(WrongType):
        count_conditions(p, 3)
    with pytest.raises(InvalidArgument):
        Expect("S") / 0
    for bad in (("S", 1.9), ("S", True)):  # not read as production 1
        with pytest.raises(WrongType):
            Expect(bad)
    assert Expect(("S", np.int64(1))).terms == Expect(("S", 1)).terms
    with pytest.raises(InvalidArgument):
        Condition(Expect("S"), "<=", float("nan"))
    assert duality_gap(p, p, Expect("S") <= 2, 1.0).gap == duality_gap(p, p, [Expect("S") <= 2], [1.0]).gap


# -- a linear objective --------------------------------------------------------------------------------------


def test_an_objective_whose_optima_are_unbounded_has_an_anchored_optimum():
    p = catalan()
    r = linear_objective(p, Expect(("S", 1)) - Expect(("S", 0)))  # U1 − U0 = 1 at every law
    assert r.value == pytest.approx(1.0) and r.anchored is not None
    N0, N1 = (r.anchored[("S", i)] for i in (0, 1))
    assert N0 > 0 and abs(N1 - N0 - 1) < 1e-9
    q = Grammar.from_text('S -> A | "a"\nA -> A | "b"').price()
    r = linear_objective(q, Expect("S"))  # S is used once; A's loop as often as one likes
    assert r.value == pytest.approx(1.0) and all(v > 0 for v in r.anchored.array)


def test_an_objective_reads_its_optimal_face_in_a_few_linear_programs(monkeypatch):
    # sixty rules in a chain, each with a loop of its own: 180 productions, all of them used at some optimum
    module = sys.modules["scfg.target.linear_objective"]  # the attribute of that name is the function
    calls, solver = [], module.linprog
    monkeypatch.setattr(module, "linprog", lambda *a, **k: calls.append(1) or solver(*a, **k))
    text = "\n".join(f'R{i} -> R{i} | R{i + 1} | "a"' for i in range(60)) + '\nR60 -> "a"'
    r = linear_objective(Grammar.from_text(text).price(), Expect("R0") - Expect(("R0", 0)))
    assert r.value == pytest.approx(1.0) and all(v > 0 for v in r.anchored.array) and len(calls) <= 10


# -- expected counts and frequencies --------------------------------------------------------------------------


@pytest.mark.parametrize("bad", [float("nan"), float("inf"), -1.0])
def test_a_count_that_is_no_count_is_refused_and_named(bad):
    g = Grammar.from_text(CATALAN)
    for door in (from_expected_counts, from_frequencies):
        for spec in ({("S", 0): bad, ("S", 1): 1.0}, {"S": [bad, 1.0]}, np.array([bad, 1.0])):
            with pytest.raises(InvalidArgument, match=r"\('S', 0\)"):
                door(g, spec)
    np.testing.assert_allclose(from_expected_counts(g, {("S", 1): 1.0}).probabilities.array, [1.0])  # not named: zero


def test_frequencies_with_a_negative_root_mass_say_what_is_wrong():
    # S S at 0.75 and "a" at 0.25: S is referenced 1.5 times per use, so a_f = 1 − 1.5 < 0
    g = Grammar.from_text(CATALAN)
    with pytest.raises(Refused, match="negative") as err:
        from_frequencies(g, {("S", 0): 0.75, ("S", 1): 0.25})
    assert "singular" not in str(err.value)
    with pytest.raises(Refused, match="singular"):  # a_f = 0, the edge
        from_frequencies(g, {("S", 0): 0.5, ("S", 1): 0.5})


def test_a_target_keeps_the_charge_it_was_given():
    g = Grammar.from_text(CATALAN)
    charge = np.array([1.0, 2.0])
    target = solved_charge_targets(g, np.array([4.0]), charge=charge)
    before = target.member().probabilities.array.copy()
    charge[:] = 50.0
    np.testing.assert_array_equal(target.member().probabilities.array, before)


# -- countable grammars ----------------------------------------------------------------------------------------


def halved_row(**kw):
    # the terminal productions t_k at charge 1 and share 2^{-(k+2)}: share scale 1/2, solved charge 2
    return cn.InfiniteRow(lambda k: (0, 1, F(1, 2 ** (k + 2))), tail_charge_bound=lambda k: 1, **kw)


def test_no_convergence_is_claimed_from_an_upper_bound_on_the_share_scale():
    promised = {"charge_floor": 1, "share_scale": "at most one"}
    bound = cn.CountableGrammar.chain(lambda n: halved_row(share_scale_bound=1), **promised)
    for extra in ({}, {"n": 60}):
        e = cn.rule_cut_ends(bound, 0, 60, tsc=1, promised=(cn.FAMILY, cn.TSC_BELOW, cn.TSC_POSITIVE), **extra)
        assert e.lower < 1.01 and e.upper >= 2  # half the share stays on the tail stop at every N: 1, not 2
        assert not e.is_bracket and e.hypotheses[cn.TAIL_EXACT] == cn.FAILS
        assert not any(c.startswith(("IX.145(a)", "IX.145(e)(i)")) and "converge" in c for c in e.claims)
    exact = cn.CountableGrammar.chain(lambda n: halved_row(share_scale=HALF), **promised)
    e = cn.rule_cut_ends(exact, 0, 60, tsc=1, n=60, promised=(cn.FAMILY, cn.TSC_BELOW, cn.TSC_POSITIVE))
    assert e.is_bracket and e.lower == pytest.approx(2) and e.upper == pytest.approx(2)


@pytest.mark.parametrize("row, promises", [
    ([((), 0, 1)], {}),
    ([((), 1, 0)], {}),
    ([((), 1, HALF)], {"share_scale": "one"}),
    ([((), 5, 1)], {"terminal_bound": 2}),
])
def test_a_refused_row_is_refused_at_every_call(row, promises):
    g = cn.CountableGrammar(0, lambda r: row, **promises)
    for _ in range(3):
        with pytest.raises(InvalidArgument):
            cn.solved_charge_ends(g, 0, 3)


def test_a_fold_prices_a_class_the_start_does_not_reach():
    # level 0 stops at charge 1; the levels above, never reached from it, stop at charge 3
    g = cn.CountableGrammar.one_counter({(0, 0): [((), 1)]}, {0: [((), 3)]}, 1)
    f = cn.fold(g, lambda r: "s" if r[0] == 0 else "i", stable_from=1)
    assert f.solved_charge((0, 0)) == 1.0 and f.solved_charge((4, 0)) == 3.0
    lo, hi = f.solved_charge_bracket((4, 0))
    assert lo <= 3 <= hi


def test_a_fold_with_a_class_that_cannot_finish_names_the_callers_class():
    g = cn.CountableGrammar.one_counter({(0, 0): [((), 1), (((1, 0),), 1)]}, {0: [(((1, 0),), 2)]}, 1)
    with pytest.raises(scfg.NotProductive, match="'i'"):
        cn.fold(g, lambda r: "s" if r[0] == 0 else "i", stable_from=1)
    assert cn.solved_charge_ends(g, (0, 0), 40).lower <= 2  # a half of 1/1: the loop's class is at infinity


def test_charges_past_the_largest_double_leave_the_ends_finite():
    # R_n → t (charge 4^n) | R_{n+1} (charge 4^n), shares 1/2: 4^520 is past the doubles
    g = cn.CountableGrammar.chain(lambda n: [(0, 4**n, HALF), (1, 4**n, HALF)], charge_floor=1, share_scale="one")
    inner, outer = F(4**60), None  # Γ̄_60 ≥ 4^60, and 1/Γ̄ ≥ half of 1/4^n gives Γ̄_60 ≤ 2·4^60
    outer = 2 * inner
    for n in range(59, -1, -1):
        inner, outer = (1 / (HALF / 4**n + HALF / (4**n + x)) for x in (inner, outer))
    e = cn.solved_charge_ends(g, 0, 520)
    assert e.lower <= outer and e.upper >= inner and e.upper == pytest.approx(float(inner), rel=1e-9)
    assert e.lower == pytest.approx(float(inner), rel=1e-9)
    t = cn.rule_truncation_upper(g, 0, 520)
    assert t.upper >= inner and t.upper == pytest.approx(float(inner), rel=1e-9)
    top = cn.solved_charge_ends(cn.CountableGrammar(0, lambda r: [((), 10**400)]), 0, 2)
    assert top.lower <= 1.7976931348623157e308 and top.upper == np.inf


def test_a_system_without_a_productive_rule_is_infinite_at_once():
    # within the first rule alone the one production references itself: Γ̄ = 1 + Γ̄, so Γ̄ = ∞
    g = cn.CountableGrammar(0, lambda r: [((0,), 1), ((1,), 1)] if r == 0 else [((), 1)], charge_floor=1,
                            share_scale="one")
    r = cn.renormalised_rule_truncation(g, 0, 0, index=int)
    assert r.lo == r.hi == np.inf


def counted(kind):
    """`kind` (int or str) whose values count the look-ups made of them: a measure of work that is no clock."""
    class Counted(kind):
        looked_up = 0

        def __hash__(self):
            Counted.looked_up += 1
            return kind.__hash__(self)
    return Counted


def test_the_productive_truncation_and_the_returnable_outlets_take_linear_work():
    def truncation(n):
        rule = counted(int)
        rules = [rule(i) for i in range(n + 2)]
        g = cn.CountableGrammar(rules[0], lambda r: [((rules[r + 1],), 1), *([((), 1)] if r == n else [])],
                                charge_floor=1, share_scale="one")
        cn.productive_rule_truncation(g, rules[0], n, index=int)
        return rule.looked_up

    def outlets(n):
        vertex = counted(str)
        v = [vertex(f"v{i}") for i in range(n)] + [vertex("x")]
        r = rc.RecursiveChain({"A": {**{v[i]: {v[i + 1]: 1} for i in range(n)}, v[n]: rc.OUTLET}})
        r.returnable_outlets()
        return vertex.looked_up

    for work in (truncation, outlets):
        assert work(800) < 3 * work(400)  # twice the rules, about twice the work (four times, where quadratic)


def test_the_productive_truncation_finds_a_far_terminal():
    # the only terminal production is at rule 1500, so the walk 0 → 1 → … → 1500 costs one charge a rule
    N = 1500
    g = cn.CountableGrammar.chain(lambda n: [(1, 1), (0, 1)] if n >= N else [(1, 1)], charge_floor=1, share_scale="one")
    r = cn.productive_rule_truncation(g, 0, N)
    assert r.lo <= N + 1 <= r.hi and r.hi == pytest.approx(N + 1, rel=1e-6)


def test_a_promise_the_finite_rows_show_false_is_refused():
    # every interior production of the walk references a rule: nothing ever finishes
    law = cn.CountableLaw.one_counter({(0, 0): [(((1, 0),), 1)]},
                                      {0: [(((-1, 0),), F(2, 3)), (((1, 0),), F(1, 3))]}, 1)
    with pytest.raises(Refused, match="terminal"):
        cn.linear_one_counter_test(law, promised=(cn.PRODUCTIVE, cn.IRREDUCIBLE))


def test_an_unknown_promise_is_refused_at_every_door():
    g = cn.CountableGrammar.chain(lambda n: [(0, 1), (1, 1)], charge_floor=1, share_scale="one")
    stop = cn.CountableLaw(0, lambda n: [((), F(1))])
    calls = [lambda p: cn.productive_rule_truncation(g, 0, 5, promised=p),
             lambda p: cn.renormalised_rule_truncation(g, 0, 5, index=int, promised=p),
             lambda p: cn.rule_cut_ends(g, 0, 5, tsc=1, promised=p),
             lambda p: cn.fold_law(stop, lambda r: "R", check_rules=range(2)).finishes(promised=p)]
    for call in calls:
        with pytest.raises(InvalidArgument, match="unknown promises"):
            call(("productive",))
    one = cn.productive_rule_truncation(g, 0, 5, promised=cn.PRODUCTIVE)  # one name, given bare
    assert one.claims == cn.productive_rule_truncation(g, 0, 5, promised=(cn.PRODUCTIVE,)).claims and one.claims


def test_two_statements_of_a_tail_must_agree():
    def grammar(**kw):
        return cn.CountableGrammar(0, lambda r: cn.InfiniteRow(lambda k: ((), 1, F(1, 2 ** (k + 1))), **kw))
    with pytest.raises(InvalidArgument, match="disagree"):
        cn.kept_row(grammar(share_scale=1, tail_share=lambda k: HALF), 0, 5)
    with pytest.raises(InvalidArgument, match="below"):
        cn.kept_row(grammar(share_scale=1, share_scale_bound=F(3, 4)), 0, 5)
    assert cn.kept_row(grammar(share_scale=1, tail_share=lambda k: F(1, 2**k)), 0, 5).tail_share == F(1, 32)


def test_a_reference_of_a_pattern_written_bare_is_explained_and_a_pattern_is_copied():
    with pytest.raises(WrongType, match="references"):
        cn.CountableGrammar.one_counter({(0, 0): [((1, 0), 1)]}, {0: [((), 1)]}, 1)
    boundary = {(0, 0): [((), 1)]}
    g = cn.CountableGrammar.one_counter(boundary, {0: [((), 1)]}, 1)
    boundary[(0, 0)][0] = ((), 7)
    assert cn.solved_charge_ends(g, (0, 0), 2).upper == pytest.approx(1)


# -- recursive programs ----------------------------------------------------------------------------------------


def program():
    return rc.RecursiveChain({"A": {"e": {"c1": F(1, 3), "x": F(2, 3)}, "c1": rc.Call("e", {"x": "c2"}),
                                    "c2": rc.Call("e", {"x": "x"}), "x": rc.OUTLET}})


def test_an_unknown_vertex_is_refused_by_name():
    r, charge = program(), {"e": 1, "c1": 1, "c2": 1, "x": 1}
    priced = r.price(charge=charge)
    calls = [lambda: r.price(charge={**charge, "cc1": 50}), lambda: r.reward("e", {**charge, "nope": 9}),
             lambda: r.price(charge={**charge, ("e", "c2"): 5}), lambda: r.conditioned_on_outlet("e", "x", {"nope": 1}),
             lambda: priced.visits_bound("e", "nope"), lambda: priced.tail_bound("nope", 3), lambda: r.returning("nope"),
             lambda: r.vertex_skeleton("nope"), lambda: priced.expected_size("nope")]
    for call in calls:
        with pytest.raises(UnknownName):
            call()
    stepped = r.price(charge={**charge, ("e", "c1"): 3})
    assert stepped.least_charge == 1 and stepped.solved_charge["e"] > priced.solved_charge["e"]


def test_a_plain_mistake_in_a_program_gets_the_packages_own_error():
    r = program()
    with pytest.raises(WrongType):
        rc.RecursiveChain([1])
    with pytest.raises(WrongType):
        r.price({"e": [0.5, 0.5]})
    with pytest.raises(WrongType):
        rc.RecursiveChain({"A": {"e": rc.Call("e", ["x"]), "x": rc.OUTLET}})
    with pytest.raises(InvalidArgument):
        r.price(charge=10**400)
    priced = r.price()
    assert priced.tail_bound("e", np.int64(3)) == priced.tail_bound("e", 3)
    assert "start='e'" in repr(r) and "4 vertices" in repr(r)


def test_returnable_outlets_against_enumeration_of_the_runs():
    # b returns by y only through its own call returning by y; c by x or y by a row
    r = rc.RecursiveChain({"A": {"a": {"c": 1}, "c": rc.Call("p", {"x": "x1", "y": "d"}), "d": {"d": 1}, "x1": rc.OUTLET},
                           "B": {"p": {"q": HALF, "x": HALF}, "q": rc.Call("p", {"x": "y", "y": "q2"}), "q2": {"y": 1},
                                 "x": rc.OUTLET, "y": rc.OUTLET}})
    got = {v: set(s) for v, s in r.returnable_outlets().items()}
    # p → x; q: p returns x → y, returns y → q2 → y; so p by x and y; c: x → x1, y → d which never leaves
    assert got == {"a": {"x1"}, "c": {"x1"}, "d": set(), "x1": {"x1"}, "p": {"x", "y"}, "q": {"y"}, "q2": {"y"},
                   "x": {"x"}, "y": {"y"}}


def test_a_long_program_is_read_in_one_pass():
    # v0 → v1 → … → v1500 → x: the walk has 1502 nodes, and x is returnable from each
    n = 1500
    r = rc.RecursiveChain({"A": {**{f"v{i}": {f"v{i + 1}": 1} for i in range(n)}, f"v{n}": {"x": 1}, "x": rc.OUTLET}})
    assert set(r.returnable_outlets().values()) == {frozenset({"x"})}
    assert r.price().solved_charge["v0"] == pytest.approx(n + 2)


def test_the_conditioned_reward_is_undecided_where_the_phase_is_not_settled(monkeypatch):
    monkeypatch.setattr(rc.phases, "_measured_side", lambda g, Q: None)
    with pytest.raises(scfg.Undecided, match="not settled"):
        program().conditioned_on_outlet("e", "x")


# -- countable grammars: numbers, rows and descriptions ---------------------------------------------------------


@pytest.mark.parametrize("integer", [np.int64, np.int32])
def test_a_numpy_integer_is_read_as_the_integer_it_is(integer):
    # R_n -> a | R_{n+1} at charge c, shares s and 1 − s: with y = Γ̄/c, 1/y = s + (1 − s)/(1 + y), so s·y² = 1; s is
    # the double nearest 7/10, whose denominator 2^53 fills 64 bits once multiplied
    s = F(0.7)
    def ends(c):
        row = [((), c, s), (((1, "a"),), c, 1 - s)]
        g = cn.CountableGrammar.one_counter({(0, "a"): row}, {"a": row}, 1)
        return g, cn.solved_charge_ends(g, (0, "a"), 30)

    c = 12345
    (plain, e), (g, f) = ends(c), ends(integer(c))
    assert e.lower <= c * (10 / 7) ** 0.5 <= e.upper <= f.gap_bound[0]
    assert g.terminal_bound == plain.terminal_bound == c / s
    assert (f.lower, f.upper, f.rate, tuple(f.gap_bound)) == (e.lower, e.upper, e.rate, tuple(e.gap_bound))


def test_numpy_integers_in_shares_floors_shifts_and_rewards_are_pythons_own():
    one = np.int64(1)
    g = cn.CountableGrammar.chain(lambda n: [(0, np.int64(1500), HALF), (1, np.int64(1500), HALF)],
                                  charge_floor=np.int64(1500), share_scale="one")
    p = cn.CountableGrammar.chain(lambda n: [(0, 1500, HALF), (1, 1500, HALF)], charge_floor=1500, share_scale="one")
    assert cn.rule_cut_ends(g, 0, 2, tsc=F(1, 10), n=2).upper == cn.rule_cut_ends(p, 0, 2, tsc=F(1, 10), n=2).upper
    law = cn.CountableLaw.one_counter({(0, "a"): [((), one)]},
                                      {"a": [(((one, "a"),), F(2, 5)), (((-one, "a"),), F(3, 5))]}, one)
    assert cn.linear_one_counter_test(law).drift == F(-1, 5)
    for value in (one, F(1), 1):
        assert type(rc._number(value, "a number").numerator) is int


@pytest.mark.parametrize("eps", [1e-5, 1e-7, 1e-9])
def test_the_rule_truncation_is_tight_at_charges_of_very_different_sizes(eps):
    # R_0 -> a | R_1, R_n -> R_{n−1} (charge eps) | R_{n+1} (charge 1), shares 1/2, the rules past level 40 at +∞:
    # the least fixed point of the truncation is the limit of the iterates from zero, computed here in plain floats
    g = cn.CountableGrammar.one_counter({(0, "a"): [((), 1, HALF), (((1, "a"),), 1, HALF)]},
                                        {"a": [(((-1, "a"),), eps, HALF), (((1, "a"),), 1, HALF)]}, 1)
    x = [0.0] * 40 + [float("inf")]
    for _ in range(4000):
        x = [2 / (1 + 1 / (1 + x[1]))] + [2 / (1 / (eps + x[n - 1]) + 1 / (1 + x[n + 1])) for n in range(1, 40)] + x[40:]
    upper = cn.rule_truncation_upper(g, (0, "a"), 40).upper
    assert x[0] * (1 - 1e-12) <= upper <= x[0] * (1 + 1e-9)


def test_a_row_entry_of_probability_zero_is_no_reference():
    # R_0 -> R_1 | R_0, R_1 -> R_1 | R_2 and, written or not, R_0 with probability 0: the window {0, 1} has the diagonal
    # entries 1/2 and the one edge 0 → 1, so its radius is 1/2
    def law(zero):
        rows = {0: [((1,), HALF), ((0,), HALF)], 1: [((0,), 0)] * zero + [((1,), HALF), ((2,), HALF)]}
        return cn.CountableLaw(0, lambda n: rows.get(n, [((0,), HALF), ((n + 1,), HALF)]))

    plain, written = (cn.local_rate_lower(law(z), [0, 1], promised=(cn.IRREDUCIBLE,)) for z in (0, 1))
    assert written.lower == plain.lower == pytest.approx(0.5) and written.block == plain.block
    # in a fold too: a rule whose one terminal production has probability zero does not finish by it
    loop = cn.fold_law(cn.CountableLaw(0, lambda n: [((), 0), ((n + 1,), 1)]), lambda r: "R", check_rules=range(3))
    assert loop.cannot_finish == ("R",)
    with pytest.raises(Refused, match="no derivation finishes"):
        loop.finishes()


@pytest.mark.parametrize("ups, finishes", [(F(1, 2), True), (F(1, 2) + F(1, 10**30), False), (F(1, 2) - F(1, 10**30), True)])
def test_a_fold_at_the_edge_is_decided_in_exact_arithmetic(ups, finishes):
    # a calls b twice with probability `ups`, b calls a twice with 1/2: the mean matrix is ((0, 2·ups), (1, 0)), of
    # radius √(2·ups), at most one exactly where ups ≤ 1/2
    def row(k):
        p, other = (ups, "b") if k == "a" else (HALF, "a")
        return [((), 1 - p), (((1, other), (1, other)), p)]
    law = cn.CountableLaw.one_counter({(0, k): row(k) for k in "ab"}, {k: row(k) for k in "ab"}, 1)
    f = cn.fold_law(law, lambda r: r[1], stable_from=0)
    assert f.mean_matrix == ((0, 2 * ups), (1, 0)) and f.finishes() is finishes


def pair_law(down):
    # at level n ≥ 2, a steps up to b, and b steps down two levels to a with probability `down`, else stays and turns to a
    return cn.CountableLaw.one_counter({(n, k): [((), 1)] for n in (0, 1) for k in "ab"},
                                       {"a": [(((1, "b"),), 1)], "b": [(((-2, "a"),), down), (((0, "a"),), 1 - down)]}, 2)


@pytest.mark.parametrize("down, finishes, finite", [(F(3, 5), True, True), (HALF, True, False), (F(2, 5), False, False)])
def test_the_linear_test_reads_several_rules_per_level(down, finishes, finite):
    # the drift is +1 at a and −2·down at b, each visited half the time: (1 − 2·down)/2 a step
    law = pair_law(down)
    r = cn.linear_one_counter_test(law)
    assert (r.finishes, r.finite_expected_size) == (finishes, finite)
    assert r.drifts == {"a": 1, "b": -2 * down} and r.drift is None and not r.interior_terminal
    assert [(set(k), d) for k, d in r.closed_classes] == [({"a", "b"}, (1 - 2 * down) / 2)]
    if not finishes:  # from (2, a) two steps move one level up (3/5) or down (2/5): level 1 is reached with (2/5)/(3/5)
        assert cn.finishing_lower(law, (2, "a"), 400).lower == pytest.approx(2 / 3, abs=1e-3)


def test_the_linear_test_sees_a_rule_that_cannot_finish():
    # R_1 calls R_2, and from every level above one the walk steps by ±1, down with 7/10: it never leaves the levels ≥ 1
    law = cn.CountableLaw.one_counter({(0, "a"): [((), 1)], (1, "a"): [(((2, "a"),), 1)]},
                                      {"a": [(((1, "a"),), F(3, 10)), (((-1, "a"),), F(7, 10))]}, 2)
    r = cn.linear_one_counter_test(law)
    assert not r.finishes and not r.finite_expected_size and (1, "a") in r.cannot_finish and (0, "a") not in r.cannot_finish
    assert cn.finishing_lower(law, (1, "a"), 100).lower == 0
    with pytest.raises(Refused, match="promise of a productive skeleton is false"):
        cn.linear_one_counter_test(law, promised=cn.PRODUCTIVE)


def test_a_row_of_floats_that_misses_one_says_what_to_write():
    assert F(0.3) + F(0.7) != 1
    law = cn.CountableLaw.one_counter({(0, "a"): [((), 1)]}, {"a": [(((1, "a"),), 0.3), (((-1, "a"),), 0.7)]}, 1)
    calls = [lambda: cn.linear_one_counter_test(law),
             lambda: cn.CountableGrammar(0, lambda r: [((), 1, 0.3), ((r + 1,), 1, 0.7)], share_scale="one").productions(0),
             lambda: cn.fold_law(cn.CountableLaw(0, lambda r: [((), 0.3), ((0,), 0.7)]), lambda r: 0,
                                 check_rules=[0]).finishes()]
    for call in calls:
        with pytest.raises((Refused, InvalidArgument), match=r"fractions\.Fraction"):
            call()


def test_a_description_prints_itself_and_checks_its_start():
    rows = {(0, "a"): [((), 1)]}, {"a": [((), 1)]}, 1
    assert "start=(0, 'a')" in repr(cn.CountableGrammar.one_counter(*rows, name="stops"))
    assert "'stops'" in repr(cn.CountableGrammar.one_counter(*rows, name="stops"))
    said = repr(cn.CountableGrammar.chain(lambda n: [(0, 1), (1, 1)], charge_floor=1, share_scale="one"))
    assert "start=0" in said and "charge floor 1" in said and "share scale one" in said
    for start in ((0, "zzz"), (-1, "a"), 3, "a"):
        with pytest.raises(InvalidArgument, match="one-counter pattern"):
            cn.CountableGrammar.one_counter(*rows, start=start)


def test_a_rule_that_is_none_is_refused_by_name():
    g = cn.CountableGrammar.one_counter({(0, "a"): [((), 1)]}, {"a": [((), 2)]}, 1)
    f = cn.fold(g, lambda r: "s" if r[0] == 0 else "i", stable_from=1)
    assert f.solved_charge((0, "a")) == pytest.approx(1) and f.solved_charge((3, "a")) == pytest.approx(2)
    for rule in ((3, "q"), "zz", 7):
        with pytest.raises(InvalidArgument, match="one-counter pattern"):
            f.solved_charge(rule)
    by_table = cn.fold(cn.CountableGrammar(0, lambda r: [((), 1)]), {0: "s"}, check_rules=[0])
    with pytest.raises(InvalidArgument, match="no class for the rule 5"):
        by_table.solved_charge(5)


def test_a_floor_above_the_bound_on_the_solved_charge_is_refused():
    with pytest.raises(InvalidArgument, match="below"):
        cn.tail_error_bounds(c=2, y=1, tail_share_sup=F(1, 100))
    cn.tail_error_bounds(c=2, y=2, tail_share_sup=F(1, 100))


def test_a_false_charge_floor_is_refused_at_every_call():
    half = cn.CountableGrammar(0, lambda r: [((), 1, HALF), ((0,), 1, HALF)], charge_floor=2, share_scale="one")
    falling = cn.CountableGrammar.chain(lambda n: [(0, F(1, 2**n), HALF), (1, F(1, 2**n), HALF)], charge_floor=1,
                                        share_scale="one")
    for g in (half, falling):
        for _ in range(8):
            with pytest.raises(InvalidArgument, match="charge floor"):
                cn.solved_charge_ends(g, 0, 5)


def test_a_row_with_a_share_at_some_productions_only_is_refused():
    g = cn.CountableGrammar(0, lambda r: [((), 1), ((0,), 1, F(9, 10))])
    with pytest.raises(InvalidArgument, match="at some and none at others"):
        cn.solved_charge_ends(g, 0, 3)


# -- recursive programs: cost and names -------------------------------------------------------------------------


def test_the_work_on_a_program_does_not_hang_on_the_order_of_its_vertices(monkeypatch):
    built = []
    grammar = rc.Grammar
    monkeypatch.setattr(rc, "Grammar", lambda rules, **kw: built.append(len(rules)) or grammar(rules, **kw))
    n = 60
    line = {**{f"v{i}": {f"v{i + 1}": HALF, "x": HALF} for i in range(n)}, f"v{n}": {"x": 1}, "x": rc.OUTLET}
    found = []
    for order in (list(line), list(reversed(line)), sorted(line)):
        program_ = rc.RecursiveChain({"A": {v: line[v] for v in order}})
        for work in (program_.price, program_.outcome_probabilities):
            built.clear()
            result = work()
            assert sum(built) <= 4 * len(line)  # the rules of all grammars built (quadratic: about n²/2 = 1800)
            found.append(result)
    prices = [r.solved_charge for r in found[::2]]
    # equal shares, charge one: Γ̄(x) = 1, Γ̄(v_n) = 2, Γ̄(v_i) = 2/(1/(1 + Γ̄(v_{i+1})) + 1/2)
    value = 2.0
    for i in reversed(range(n)):
        value = 2 / (1 / (1 + value) + 0.5)
        assert all(p[f"v{i}"] == pytest.approx(value) for p in prices)
    assert all(t.table[f"v{i}"]["x"] == pytest.approx(1) for t in found[1::2] for i in range(n + 1))


def test_a_vertex_or_start_of_the_wrong_kind_is_named():
    r = rc.RecursiveChain({"A": {"e": {"x1": HALF, "x2": HALF}, "x1": rc.OUTLET, "x2": rc.OUTLET}})
    with pytest.raises(WrongType, match="start"):
        r.outcome_skeleton(start=3)
    for vertex in (["a"], "a", 3):
        with pytest.raises(scfg.ScfgError):
            r.conditioned_on_outlet(vertex, "x1")
    with pytest.raises(UnknownName):
        r.conditioned_on_outlet("e", "x3")


# -- count conditions on a face, and the member closest to a base -------------------------------------------------


def test_the_peel_takes_out_what_references_a_rule_left_empty():
    # the one derivation of size at most 1 is S → a; A can only finish by x, which is then never used either
    g = Grammar.from_text('S -> "a" | "b" A\nA -> "x" | "y" A S')
    p = g.price()
    a = count_conditions(p, Expect.total_size() <= 1)
    assert a.divergence == pytest.approx(-np.log(p.probabilities[("S", 0)])) and ("S", 1) in a.masked
    assert a.uses[("S", 0)] == pytest.approx(1) and all(c.verify() for c in a.chain) and a.chain
    with pytest.raises(RefusedConditions) as e:  # no derivation is smaller than 1
        count_conditions(p, Expect.total_size() <= HALF)
    assert all(c.verify() for c in e.value.chain)


def test_an_answer_only_a_face_holds_says_so():
    # with x, y, z the uses of S's three productions, x + y + z = 1, the count is at most 3x + z, so 3 only at x = 1
    # and A → t1: the one derivation is S → A → t1
    g = Grammar.from_text('S -> A | "u0" D D | "u1" D B\nA -> "t1" | "u0"\nB -> C\nC -> "t3"\nD -> "t4" | "u0"')
    p = g.price()
    a = count_conditions(p, 2 * Expect(("A", 0)) + Expect(("B", 0)) + Expect(("S", 0)) == 3)
    assert a.chain and {("S", 1), ("S", 2)} <= set(a.masked)
    assert a.divergence == pytest.approx(-np.log(p.probabilities[("S", 0)] * p.probabilities[("A", 0)]))


def test_a_certificate_that_cannot_be_proved_is_never_passed_over(monkeypatch):
    from scfg.target import certificate
    monkeypatch.setattr(certificate, "_prove", lambda *a, **k: None)
    g = Grammar.from_text('S -> "a" | "b" A\nA -> "x" | "y" S')
    with pytest.raises(SolveFailed, match="could not be proved"):
        count_conditions(g.price(), Expect.total_size() <= 1)


@pytest.mark.filterwarnings("error::RuntimeWarning")
def test_a_peel_that_leaves_rows_without_an_end_gives_no_warning():
    # without R1 → t1 the base's rows on the kept productions, made proper, do not finish
    g = Grammar.from_text('R0 -> "t0" | "u0" R0 | "u1" R0 R0 R1 | "u2" R1 R1\nR1 -> "t1" | "u0" R0 R0')
    a = count_conditions(g.price(), [2 * Expect(("R1", 0)) <= 0, Expect.total_size() >= 20])
    assert a.masked == (("R1", 0),) and sum(a.uses.values()) == pytest.approx(20)


def test_conditions_that_contradict_each_other_by_a_rounding_are_answered_as_documented():
    p = Grammar.from_text(CATALAN).price()
    size = Expect.total_size()
    from scfg.systems import MATCH
    assert f"({MATCH:.0e})".replace("e-0", "e-") in count_conditions.__doc__
    assert count_conditions(p, [size == 3, size == 3 + 1e-6]).priced.expected_size() == pytest.approx(3, rel=1e-5)
    with pytest.raises(RefusedConditions):
        count_conditions(p, [size == 3, size == 3.001])


def test_the_member_closest_to_a_base_reads_the_base_on_its_own_grammar():
    g = Grammar.from_text('S -> "a" | "b" A S | A\nA -> "x" | "y" A')
    other = Grammar.from_text('S -> "a" S | "b" A S | A\nA -> "x" | "y" A')
    p = g.price(shares={"S": [1.5, 0.5, 1], "A": [1.2, 0.8]})
    targets = solved_charge_targets(g, p.solved_charge.array)
    with pytest.raises(InvalidArgument, match="another skeleton"):
        targets.member(other.price())
    with pytest.raises(WrongType):
        targets.member(5)
    record = count_conditions(g.price(), Expect.total_size() == 5)  # a record that carries a pricing is a base too
    a, b = targets.member(record), targets.member(record.priced)
    np.testing.assert_allclose(a.shares.array, b.shares.array)
    np.testing.assert_allclose(a.priced.solved_charge.array, p.solved_charge.array, rtol=1e-6)


def test_a_nan_in_a_share_row_is_no_answer():
    t = solved_charge_targets(Grammar.from_text(CATALAN), {"S": 2})
    with pytest.raises(InvalidArgument, match="NaN"):
        t["S"].contains([1.0, float("nan")])


# ------------------------------------------------------------------------------ lower ends of a law that is read


def test_the_lower_ends_say_whether_the_rows_they_read_are_a_law():
    """`R_n -> R_{n+1} R_{n+1}` at 3/4 and a leaf at 1/4 or 3/10: in floats and in fractions, `proper` is exact, and only
    the rows read count."""
    def law(leaf, first=0):
        return cn.CountableLaw.chain(lambda n: [(0, leaf if n >= first else F(1, 4)), (2, F(3, 4))])

    assert cn.finishing_lower(law(F(1, 4)), 0, 6).proper and cn.expected_charge_lower(law(0.25), 0, 6).proper
    wrong = cn.finishing_lower(law(F(3, 10)), 0, 3)
    assert not wrong.proper and "proper=False" in repr(wrong)
    # x_1 = 3/10, x_{j+1} = 3/10 + 3/4 x_j²
    assert wrong.lower == pytest.approx(0.3 + 0.75 * (0.3 + 0.75 * 0.09) ** 2, rel=1e-12)
    assert not cn.expected_charge_lower(law(F(3, 10)), 0, 3).proper
    late = law(F(3, 10), first=2)
    assert cn.finishing_lower(late, 0, 2).proper and not cn.finishing_lower(late, 0, 3).proper


def test_a_law_that_is_only_read_may_have_a_cost_of_zero():
    """Quicksort on three keys compares `2 + (2/3)·1 = 8/3` times in the mean: `n − 1` comparisons at size `n`, none at
    sizes one and zero."""
    def split(n):
        return [((), 1, 0)] if n <= 1 else [((k, n - 1 - k), F(1, n), n - 1) for k in range(n)]

    read = cn.expected_charge_lower(cn.CountableLaw(3, split), 3, 4)
    assert read.lower == pytest.approx(8 / 3, rel=1e-12) and read.lower <= 8 / 3
    with pytest.raises(InvalidArgument, match="nonnegative"):
        cn.expected_charge_lower(cn.CountableLaw(0, lambda n: [((), 1, -1)]), 0, 1)
