"""`scfg.countable`: the description, the ball, the ends, the folds, the linear one-counter test, the local rate, and
every refusal of the module refusing.

The witnesses are the book's, with the numbers it prints (each test's comment names the unit, the clause and the item);
the guarantee tests are `tests/guarantees/test_g109_*`, `test_g120_*`, `test_g126_*`,
`test_g130_*`, `test_g132_*`, `test_g133_*`, `test_g134_*`.
"""

from __future__ import annotations

import math
from fractions import Fraction as F

import numpy as np
import pytest

import scfg
from scfg import countable as cn
from scfg.operator import System

HALF = F(1, 2)


def w1_row(n):
    """IX.W1 (IX.21(e), witness: an inexact least fixed point): `R_n → a | ⟨R_{n+1}⟩`, unit charge,
    `sp(a at R_n) = 1/(2(2 + 2^n))`."""
    a = F(1, 2 * (2 + 2**n))
    return [(0, 1, a), (1, 1, 1 - a)]


def w2_grammar():
    """IX.W2 as a one-counter pattern (IX.14(e), witness: read as a pattern): one rule per level, `n_∂ = 1`, interior
    shifts −1, +1, +2, unit charge, shares 1/3."""
    t = F(1, 3)
    return cn.CountableGrammar.one_counter({(0, 0): [(((1, 0),), 1, t), (((2, 0),), 1, t), ((), 1, t)]},
                                           {0: [(((-1, 0),), 1, t), (((1, 0),), 1, t), (((2, 0),), 1, t)]}, 1)


# -- the description and the ball ---------------------------------------------------------------------------


def test_chain_rows_and_ball():
    g = cn.CountableGrammar.chain(w1_row)
    assert g.start == 0
    assert [p.refs for p in g.productions(3)] == [(), (4,)]
    b = g.ball(0, 3)
    assert b.rules == (0, 1, 2, 3) and b.inner == 3 and list(b.distance) == [0, 1, 2, 3]
    assert b.C.shape == (6, 4) and list(b.rule_of) == [0, 0, 1, 1, 2, 2]
    assert np.all(b.first_lo <= b.first_hi) and np.all(b.second_lo <= b.second_hi)
    assert g.ball(0, 0).inner == 0


def test_ball_systems_are_operator_systems():
    g = cn.CountableGrammar.chain(w1_row)
    b = g.ball(0, 4)
    low, rules = b.system("zero")
    assert isinstance(low, System) and rules == (0, 1, 2, 3) and low.C.shape == (8, 4)
    high, kept = b.system("infinity")
    assert isinstance(high, System) and kept == (0, 1, 2, 3)
    assert high.C.shape[0] == 7  # the pass of R_3 references the edge (held at ∞) and drops out
    with pytest.raises(scfg.InvalidArgument):
        b.system("one")


def test_pattern_rows_and_computed_hypotheses():
    g = w2_grammar()
    assert [p.refs for p in g.productions((4, 0))] == [((3, 0),), ((5, 0),), ((6, 0),)]
    assert g.status == {"charge floor": "checked", "share scale": "checked", "terminal bound": "fails"}
    assert g.charge_floor == 1 and g.share_scale == "one" and g.terminal_bound is None


def test_equal_shares_filled_at_a_finite_rule():
    g = cn.CountableGrammar(0, lambda r: [((), 1), ((r + 1,), 1), ((r + 1, r + 1), 2)])
    assert [p.second for p in g.productions(0)] == [F(1, 3)] * 3
    assert cn.equal_shares(g, 0) == (F(1, 3),) * 3


# -- the ends -------------------------------------------------------------------------------------------------


def test_w1_ends_bracket_and_gap():
    # IX.12(c), witness: the rate on IX.W1: 3/(3n+1) ≤ Γ̄(R_0) − Φ^n(0)(R_0) ≤ 6/(n+2); Γ̄(R_0) = 3 (IX.21(e),
    # witness: an inexact least fixed point)
    g = cn.CountableGrammar.chain(w1_row, charge_floor=1, share_scale="one")
    e = cn.solved_charge_ends(g, 0, 160)
    assert e.is_bracket and e.rate is None and e.gap_bound is None
    for n in (1, 5, 20, 80, 160):
        assert e.lower_iterates[n] <= 3 <= e.upper_iterates[n]
        assert 3 / (3 * n + 1) <= 3 - e.lower_iterates[n] <= 6 / (n + 2) + 1e-12
    assert np.all(np.diff(e.lower_iterates) >= 0) and np.all(np.diff(e.upper_iterates[1:]) <= 0)
    assert e.upper - 3 < 1e-10


def test_slow_chain_gap_bounds():
    # IX.12(c), witness: the rate is not geometric: pass share (1 − 2^{−(k+1)})(1 + 2^{−(k+2)}), Γ̄(R_k) = 2^{k+1},
    # 2/(10n+1) ≤ gap ≤ 4/(n+2)
    def row(k):
        p = (1 - F(1, 2 ** (k + 1))) * (1 + F(1, 2 ** (k + 2)))
        return [(1, 1, p), (0, 1, 1 - p)]

    g = cn.CountableGrammar.chain(row, charge_floor=1, share_scale="one")
    e = cn.solved_charge_ends(g, 0, 120)
    for n in (1, 10, 60, 120):
        assert 2 / (10 * n + 1) <= 2 - e.lower_iterates[n] <= 4 / (n + 2) + 1e-12


def test_w2_ends_bracket_the_greatest_root_power():
    # IX.14(e), witness: read as a pattern: Γ̄_n ≥ zr^n, zr = 1 + √2; no interior terminal production: no rate
    g = w2_grammar()
    e = cn.solved_charge_ends(g, (5, 0), 30)
    assert e.is_bracket and e.rate is None
    assert e.upper >= (1 + math.sqrt(2)) ** 5
    assert e.hypotheses["terminal bound"] == "fails"


def test_rate_on_a_pattern_with_interior_terminal_productions():
    # every rule has a terminal production: rate 1 − c/B with c = 1, B = max γ(e)/sp_e = 4 (IX.12(c′), IX.18(e))
    g = cn.CountableGrammar.one_counter({(0, 0): [((), 1, HALF), (((1, 0),), 1, HALF)]},
                                        {0: [((), 1, F(1, 4)), (((1, 0), (1, 0)), 1, F(1, 4)),
                                             (((-1, 0),), 1, HALF)]}, 1)
    e = cn.solved_charge_ends(g, (0, 0), 40)
    assert e.is_bracket and e.rate == pytest.approx(0.75)
    gamma = e.upper
    for j in range(41):
        assert gamma - e.lower_iterates[j] <= e.gap_bound[j]
    assert e.gap_bound[0] == 2  # γ(a)/sp_a at the start


def test_rule_truncation_in_logs_past_a_double():
    # IX.W1 at depth 1100: Γ̄(R_n) = 2 + 2^n passes the largest double; the truncation is solved in logs
    g = cn.CountableGrammar.chain(w1_row, charge_floor=1, share_scale="one")
    for d in (5, 50, 1100):
        rt = cn.rule_truncation_upper(g, 0, d)
        assert rt.upper >= 3 and not rt.infinite_at_depth
    assert cn.rule_truncation_upper(g, 0, 1100).upper - 3 < 1e-8
    assert cn.rule_truncation_upper(g, 0, 5).upper > cn.rule_truncation_upper(g, 0, 50).upper


def test_infinite_at_depth_is_reported_not_refused():
    # R_n → ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩: no terminal production within any ball
    g = cn.CountableGrammar(0, lambda n: [((n + 1,), 1, HALF), ((n + 1, n + 1), 1, HALF)])
    e = cn.solved_charge_ends(g, 0, 10)
    assert e.infinite_at_depth and cn.PRODUCTIVE not in e.hypotheses  # no clause of the ends asks for productivity
    assert cn.rule_truncation_upper(g, 0, 10).infinite_at_depth


# -- the folds --------------------------------------------------------------------------------------------------


def upward_pattern():
    """`R_n → a | ⟨R_{n+1}⟩⟨R_{n+1}⟩` at shares 1/2, unit charge, as a pattern: folds onto {start, rest}."""
    return cn.CountableGrammar.one_counter({(0, 0): [((), 1, HALF), (((1, 0), (1, 0)), 1, HALF)]},
                                           {0: [((), 1, HALF), (((1, 0), (1, 0)), 1, HALF)]}, 1)


def test_fold_on_a_pattern_is_checked_and_pulls_back():
    g = upward_pattern()
    f = cn.fold(g, lambda r: "s" if r == (0, 0) else "i", stable_from=1)
    assert f.class_map == "checked" and f.classes == ("s", "i")
    # Γ̄ = (1 + √5)/2: x = (1 + 2x)/(1 + x) at the unit charge and shares 1/2, i.e. x² = x + 1
    for rule in ((0, 0), (3, 0), (9, 0)):
        lo, hi = f.solved_charge_bracket(rule)
        assert F(lo) ** 2 - F(lo) - 1 <= 0 <= F(hi) ** 2 - F(hi) - 1  # the checked bracket encloses the root, exactly
        assert F(1618033988, 10**9) <= F(f.solved_charge(rule)) <= F(1618033990, 10**9)


def test_fold_refusals():
    t = F(1, 3)
    w2 = w2_grammar()
    with pytest.raises(scfg.Refused, match="bisimulation merge"):
        cn.fold(w2, lambda r: "s" if r == (0, 0) else "i", stable_from=1)
    with pytest.raises(scfg.Refused, match="alone in its fibre"):
        cn.fold(upward_pattern(), lambda r: "i", stable_from=0)
    with pytest.raises(scfg.InvalidArgument, match="check_rules"):
        cn.fold(cn.CountableGrammar.chain(w1_row), lambda r: 0)
    with pytest.raises(scfg.InvalidArgument, match="one-counter pattern"):
        cn.fold(cn.CountableGrammar.chain(w1_row), lambda r: 0, stable_from=1)
    del t


def test_fold_law_on_a_pattern_is_checked():
    # R_0 → ε | ⟨R_1⟩⟨R_1⟩, R_n → ε | ⟨R_{n+1}⟩⟨R_{n−1}⟩ at 1/2 each: lumpable onto one class, M_𝔓 = 1
    law = cn.CountableLaw.one_counter({(0, 0): [((), HALF), (((1, 0), (1, 0)), HALF)]},
                                      {0: [((), HALF), (((1, 0), (-1, 0)), HALF)]}, 1)
    lf = cn.fold_law(law, lambda r: "R", stable_from=0)
    assert lf.class_map == "checked" and lf.mean_matrix == ((F(1),),) and lf.proper
    assert lf.finishes() is True and lf.global_rate() == (1, 1)


def test_law_fold_refusals():
    law = cn.CountableLaw.one_counter({(0, 0): [((), HALF), (((1, 0),), HALF)]},
                                      {0: [((), HALF), (((1, 0), (-1, 0)), HALF)]}, 1)
    with pytest.raises(scfg.Refused, match="lumpable"):
        cn.fold_law(law, lambda r: "R", stable_from=0)
    loop = cn.CountableLaw(0, lambda n: [((n + 1,), F(1))])
    lf = cn.fold_law(loop, lambda r: "R", check_rules=range(3))
    with pytest.raises(scfg.Refused, match="every rule can finish"):
        lf.finishes()
    with pytest.raises(scfg.Refused, match="no derivation finishes"):  # ρ(M_𝔓) = 1, and the promise is false (IX.W62)
        lf.finishes(promised=(cn.CAN_FINISH,))
    stop = cn.CountableLaw(0, lambda n: [((), F(1))])
    with pytest.raises(scfg.Refused, match="not irreducible"):
        cn.fold_law(stop, lambda r: "R", check_rules=range(2)).global_rate()


# -- the linear one-counter test ------------------------------------------------------------------------------


def walk_law(p, terminal=None):
    interior = [(((1, 0),), p), (((-1, 0),), 1 - p)] if terminal is None else \
        [((), terminal), (((1, 0),), p), (((-1, 0),), 1 - p - terminal)]
    return cn.CountableLaw.one_counter({(0, 0): [((), HALF), (((1, 0),), HALF)]}, {0: interior}, 1)


BOTH = (cn.PRODUCTIVE, cn.IRREDUCIBLE)


@pytest.mark.parametrize("p, finishes, finite", [(F(2, 5), True, True), (F(1, 2), True, False),
                                                 (F(3, 5), False, False)])
def test_linear_one_counter_test_reads_the_drift(p, finishes, finite):
    r = cn.linear_one_counter_test(walk_law(p), promised=BOTH)
    assert r.drift == 2 * p - 1 and not r.interior_terminal
    assert (r.finishes, r.finite_expected_size) == (finishes, finite)
    assert r.promised == BOTH and r.checked == ("linear", "proper", "law-homogeneous")


def test_linear_one_counter_test_with_a_terminal_production():
    r = cn.linear_one_counter_test(walk_law(F(3, 5), terminal=F(1, 10)), promised=BOTH)
    assert r.interior_terminal and r.finishes and r.finite_expected_size


def test_linear_one_counter_test_against_the_tree_iterates():
    # drift > 0: does not finish, and the height masses stay below one; drift < 0: they approach one
    up = cn.finishing_lower(walk_law(F(3, 5)), (0, 0), 300).lower
    down = cn.finishing_lower(walk_law(F(2, 5)), (0, 0), 300).lower
    # the walk at p = 3/5 finishes with probability 3/4 at most (q = 1/2 + (1/2)(2/3)q at the start rule)
    assert up <= 0.75 and down > 0.99


def test_linear_one_counter_refusals():
    branching = cn.CountableLaw.one_counter({(0, 0): [((), HALF), (((1, 0),), HALF)]},
                                            {0: [((), HALF), (((1, 0), (-1, 0)), HALF)]}, 1)
    with pytest.raises(scfg.Refused, match="linear"):
        cn.linear_one_counter_test(branching, promised=BOTH)
    zero = cn.CountableLaw.one_counter({(0, 0): [((), F(1)), (((1, 0),), F(0))]},
                                       {0: [(((1, 0),), F(2, 5)), (((-1, 0),), F(3, 5))]}, 1)
    r = cn.linear_one_counter_test(zero)  # the walk steps down from R_1 to R_0, which stops: every rule finishes
    assert r.finishes and r.finite_expected_size and r.promised == ()
    improper = cn.CountableLaw.one_counter({(0, 0): [((), HALF), (((1, 0),), HALF)]},
                                           {0: [(((1, 0),), F(2, 5)), (((-1, 0),), F(1, 2))]}, 1)
    with pytest.raises(scfg.Refused, match="proper"):
        cn.linear_one_counter_test(improper, promised=BOTH)
    climb = cn.CountableLaw.one_counter({(0, 0): [((), HALF), (((1, 0),), HALF)]},
                                        {0: [((), HALF), (((1, 0),), HALF)]}, 1)
    with pytest.raises(scfg.Refused, match="not irreducible"):
        cn.linear_one_counter_test(climb, promised=BOTH)
    with pytest.raises(scfg.WrongType):
        cn.linear_one_counter_test(cn.CountableLaw.chain(lambda n: [(1, F(1))]), promised=BOTH)


# -- the local rate -------------------------------------------------------------------------------------------


def w12_law(mw, pw):
    """IX.W12 (IX.41(f), values on the walk family): rows (1 − mw/2, (mw/2)pw², mw·pw(1 − pw), (mw/2)(1 − pw)²) on ℤ."""
    def out(n):
        return [((), 1 - mw / 2), ((n + 1, n + 1), mw / 2 * pw**2), ((n + 1, n - 1), mw * pw * (1 - pw)),
                ((n - 1, n - 1), mw / 2 * (1 - pw) ** 2)]

    return cn.CountableLaw(0, out)


def test_local_rate_lower_is_sound_and_climbs():
    # IX.41(f), values on the walk family: ρ_loc = 2·mw·√(pw(1 − pw)) = 9/10 at mw = 3/2, pw = 9/10 (IX.113(c),
    # witness: the walk family)
    law = w12_law(F(3, 2), F(9, 10))
    small = cn.local_rate_lower(law, range(-10, 11), promised=(cn.IRREDUCIBLE,))
    large = cn.local_rate_lower(law, range(-80, 81), promised=(cn.IRREDUCIBLE,))
    assert small.lower <= large.lower <= 0.9
    assert large.lower > 0.85 and large.local_survival is None


def test_local_rate_refusals():
    with pytest.raises(scfg.Refused, match="irreducible"):
        cn.local_rate_lower(w12_law(F(3, 2), F(9, 10)), range(-3, 4))
    with pytest.raises(scfg.InvalidArgument, match="unknown promises"):
        cn.local_rate_lower(w12_law(F(3, 2), F(9, 10)), range(3), promised=("decidable",))


# -- the refusals of the description ------------------------------------------------------------------------


def test_a_rule_with_infinitely_many_productions_is_refused_by_the_computations():
    g = cn.CountableGrammar(0, lambda r: cn.InfiniteRow(lambda k: ((), k + 1, F(1, 2 ** (k + 1)))))
    with pytest.raises(scfg.Refused, match="infinitely many productions"):
        cn.solved_charge_ends(g, 0, 2)
    with pytest.raises(scfg.Refused, match=r"IX\.111"):
        cn.equal_shares(g, 0)


def test_promises_are_refused_where_the_rows_read_contradict_them():
    with pytest.raises(scfg.InvalidArgument, match="charge floor"):
        cn.solved_charge_ends(cn.CountableGrammar.chain(lambda n: [(0, F(1, n + 1)), (1, 1)], charge_floor=F(1, 2)),
                              0, 3)
    with pytest.raises(scfg.InvalidArgument, match="share scale"):
        cn.solved_charge_ends(cn.CountableGrammar.chain(lambda n: [(0, 1, F(2, 3)), (1, 1, F(2, 3))],
                                                        share_scale="at most one"), 0, 3)
    with pytest.raises(scfg.InvalidArgument, match="terminal bound"):
        cn.solved_charge_ends(cn.CountableGrammar.chain(w1_row, terminal_bound=20), 0, 6)


def test_bad_inputs():
    with pytest.raises(scfg.InvalidArgument):
        cn.CountableGrammar.chain(lambda n: [(0, 0, 1)]).productions(0)  # a zero charge (IX.D2)
    with pytest.raises(scfg.InvalidArgument):
        cn.CountableGrammar.chain(lambda n: [(0, 1, 0)]).productions(0)  # a zero share (IX.D3)
    with pytest.raises(scfg.WrongType):
        cn.CountableGrammar.chain(lambda n: [(0, "1")]).productions(0)
    with pytest.raises(scfg.InvalidArgument):
        cn.CountableGrammar.one_counter({}, {0: [((), 1)]}, 1)
    with pytest.raises(scfg.InvalidArgument):
        cn.CountableGrammar.one_counter({(0, 0): [((), 1)]}, {0: [((((-2, 0),)), 1)]}, 1)
    with pytest.raises(scfg.InvalidArgument):
        cn.CountableGrammar.chain(w1_row).ball(0, -1)
    with pytest.raises(scfg.WrongType):
        cn.solved_charge_ends(cn.CountableLaw.chain(lambda n: [(0, F(1))]), 0, 2)


def test_fold_law_two_classes_certified_rate():
    # indices a, b: R_{n,a} → ε | ⟨R_{n+1,b}⟩ at 1/2 each; R_{n,b} → ε | ⟨R_{n+1,a}⟩⟨R_{n+1,a}⟩ at 1/2 each;
    # lumped by index, M_𝔓 = [[0, 1/2], [1, 0]], ρ = √2/2
    interior = {"a": [((), HALF), ((((1, "b"),)), HALF)], "b": [((), HALF), (((1, "a"), (1, "a")), HALF)]}
    boundary = {(0, "a"): [((), HALF), (((1, "b"),), HALF)], (0, "b"): [((), HALF), (((1, "a"), (1, "a")), HALF)]}
    law = cn.CountableLaw.one_counter(boundary, interior, 1)
    lf = cn.fold_law(law, lambda r: r[1], stable_from=0)
    assert lf.class_map == "checked" and lf.mean_matrix == ((0, HALF), (1, 0))
    lo, hi = lf.global_rate()
    assert lo <= 2**-0.5 <= hi and hi - lo < 1e-9
    assert lf.finishes() is True


def test_fold_refuses_below_share_scale_one():
    third = F(1, 3)
    g = cn.CountableGrammar.one_counter({(0, 0): [((), 1, third), (((1, 0),), 1, third)]},
                                        {0: [((), 1, third), (((1, 0),), 1, third)]}, 1)
    with pytest.raises(scfg.Refused, match="nothing is renormalised"):
        cn.fold(g, lambda r: "s" if r == (0, 0) else "i", stable_from=1)


# -- IX.12(a) brackets and IX.11(b) agreement need no productive skeleton --------------------------------


def test_bracket_claims_need_no_productive_skeleton_and_say_so():
    # R_n -> <R_{n+1}> | <R_{n+1}><R_{n+1}>: no terminal production, not productive; a floor and share scale one
    g = cn.CountableGrammar.chain(lambda n: [(1, 1, HALF), (2, 1, HALF)], charge_floor=1, share_scale="one")
    e = cn.solved_charge_ends(g, 0, 10)
    assert e.is_bracket and e.infinite_at_depth and cn.PRODUCTIVE not in e.hypotheses
    assert any(c.startswith("IX.12(a)") and "productive skeleton or not" in c for c in e.claims)
    assert any(c.startswith("IX.11(b)") and "caller's promise" in c for c in e.claims)  # the floor is declared


def test_no_bracket_claims_without_the_floor_and_at_share_scale_above_one():
    w3 = cn.CountableGrammar.chain(lambda n: [(0, 1, HALF), (1, F(1, 4**n), HALF)])
    assert not any(c.startswith(("IX.12(a)", "IX.11(b)")) for c in cn.solved_charge_ends(w3, 0, 30).claims)
    # IX.W38(ii) at c = 4: κ_n = (2·4^n + 1)/3, shares (1/(2κ_n), κ_{n+1}/(2κ_n)), charges (1, 4^-n κ_{n+1}): a floor of 1
    # at share scale 2 > 1; the two limits differ at R_0 (IX.11(b)'s witness), so no bracket is issued
    def kap(n):
        return F(2 * 4**n + 1, 3)
    def row(n):
        return [(0, 1, 1 / (2 * kap(n))), (1, kap(n + 1) / 4**n, kap(n + 1) / (2 * kap(n)))]
    g = cn.CountableGrammar.chain(row, charge_floor=1)
    e = cn.solved_charge_ends(g, 0, 80)
    assert not e.is_bracket and not any(c.startswith(("IX.12(a)", "IX.11(b)")) for c in e.claims)
    assert e.upper - e.lower > 0.05  # the two ends stay apart at depth 80 (a margin far above the solver's rounding)
    with pytest.raises(scfg.InvalidArgument):  # the share scale 2 cannot be promised
        cn.solved_charge_ends(cn.CountableGrammar.chain(row, charge_floor=1, share_scale="at most one"), 0, 3)


def test_a_floor_promise_a_row_shows_false_is_refused_where_the_row_is_read_and_claimed_nowhere():
    # the floor 1 is promised, row 5 has charge 1/2: every call that reads row 5 refuses, and no other claims the floor
    def row(n):
        return [(0, F(1, 2) if n == 5 else 1, HALF), (1, 1, HALF)]
    g = cn.CountableGrammar.chain(row, charge_floor=1, share_scale="one")
    assert cn.solved_charge_ends(g, 0, 3).is_bracket  # row 5 not yet read
    for _ in range(3):
        with pytest.raises(scfg.InvalidArgument, match="floor"):
            cn.solved_charge_ends(g, 0, 10)
    e = cn.solved_charge_ends(g, 0, 3)  # row 5 is not read here
    assert e.hypotheses["charge floor"] == cn.FAILS and not e.is_bracket
    assert not any(c.startswith(("IX.12(a)", "IX.11(b)")) for c in e.claims) and e.rate is None
    with pytest.raises(scfg.InvalidArgument, match="floor"):
        cn.rule_cut_ends(g, 0, 2, tsc=F(1, 4), n=6)
    c = cn.rule_cut_ends(g, 0, 2, tsc=F(1, 4), n=3)
    assert c.hypotheses["charge floor"] == cn.FAILS and not c.is_bracket
    assert not any("charge floor" in x or "converges" in x or "joint bracket" in x for x in c.claims)


def test_bracket_claims_are_separate_and_tagged():
    g = cn.CountableGrammar.chain(lambda n: [(0, 1, HALF), (1, 1, HALF)], charge_floor=1, share_scale="one")
    e = cn.solved_charge_ends(g, 0, 5)
    by = {c.split(":")[0]: c for c in e.claims if c.startswith(("IX.12(a)", "IX.11(b)"))}
    assert "decrease" not in by["IX.11(b)"] and "agree" in by["IX.11(b)"]
    assert any(c.startswith("IX.98(a): the greatest fixed point is Γ̄ and the iterates from ∞ decrease") for c in e.claims)
    assert e.hypotheses["unnormalised shares"] == cn.DESCRIBED and "positive and finite" in by["IX.12(a)"]
