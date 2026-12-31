"""`scfg.countable`'s rule cut (IX.D52, IX.145, IX.12(d)): the kept row and its tail share, the two ends, the
renormalised cut, the joint bracket, the bracketed row, the error bounds, the two rule truncations, and each refusal.

The witnesses are IX.145's, with its numbers; each test names its clause. Every value is asserted against exact
fractions or against the module's certified enclosures (a lower end below, an upper end above).
"""

from __future__ import annotations

import math
from fractions import Fraction as F

import pytest

import scfg
from scfg import countable as cn

Q, H = F(1, 4), F(1, 2)


def claimed(ends, text):
    """The call issues the claim `text`, possibly worded as the caller's promise."""
    return any(c == text or c.startswith(text + " (") for c in ends.claims)


def one_rule(row, **promises):
    return cn.CountableGrammar(0, lambda r: row, **promises)


# -- IX.145(b): the sandwich at one kept set, and its three witnesses ------------------------------------------


def test_b_share_scale_at_least_one_is_needed():
    # two terminal productions of charge one at shares 1/4 each, one kept, tsc 1: the lower end 2, the renormalised
    # cut's least fixed point 1
    e = cn.rule_cut_ends(one_rule([((), 1, Q), ((), 1, Q)]), 0, 0, tsc=1, kept=lambda N, r: 1, renormalised=True)
    assert e.lower <= 2 <= e.lower + 1e-9
    lo, hi = e.renormalised
    assert lo <= 1 <= hi and hi - lo < 1e-9
    assert not any(c.startswith("IX.145(b)") for c in e.claims)


def test_b_kept_share_scale_at_most_one_is_needed():
    # one terminal production of charge one at share 2, kept: the renormalised cut 1, the cut 1/2
    e = cn.rule_cut_ends(one_rule([((), 1, 2)], charge_floor=1), 0, 0, tsc=1, renormalised=True)
    lo, hi = e.renormalised
    assert lo <= 1 <= hi and F(1, 2) <= F(e.upper) < F(1, 2) + F(1, 10**9)
    assert not claimed(e, "IX.145(b): the renormalised cut's least fixed point lies below the cut's")


def test_b_tail_stop_below_the_kept_charges_is_needed():
    # shares 1/2 each, the kept one charged 1/2, the dropped one 1, tsc 1: the lower end 2/3, the renormalised 1/2
    g = one_rule([((), H, H), ((), 1, H)], charge_floor=H, share_scale="one")
    e = cn.rule_cut_ends(g, 0, 0, tsc=1, kept=lambda N, r: 1, renormalised=True)
    assert F(e.lower) <= F(2, 3) < F(e.lower) + F(1, 10**9)
    lo, hi = e.renormalised
    assert lo <= 0.5 <= hi
    assert e.hypotheses["tail stop's charge at most every kept charge"] == "fails"
    assert e.hypotheses["tail stop's charge at most every dropped charge"] == "checked"
    assert not claimed(e, "IX.145(b): the renormalised cut's least fixed point lies above the lower end")
    assert claimed(e, "IX.145(b): the renormalised cut's least fixed point lies below the cut's")


def test_b_both_halves_at_share_scale_one():
    g = one_rule([((), 1, H), ((), 2, Q), ((), 3, Q)], charge_floor=1, share_scale="one")
    e = cn.rule_cut_ends(g, 0, 0, tsc=1, kept=lambda N, r: 2, renormalised=True)
    lo, hi = e.renormalised
    assert e.lower <= hi and lo <= e.upper
    assert sum(c.startswith("IX.145(b)") for c in e.claims) == 2


# -- IX.145(c): share scale one is needed for the renormalised cut's convergence ------------------------------


def test_c_renormalised_cut_at_share_scale_one_half():
    # two terminal productions of charge one at shares 1/4, both kept: the renormalised cut 1 at every N, Γ̄ = 2
    g = one_rule([((), 1, Q), ((), 1, Q)], charge_floor=1, share_scale="at most one")
    for N in (0, 3, 10):
        e = cn.rule_cut_ends(g, 0, N, tsc=1, renormalised=True)
        lo, hi = e.renormalised
        assert lo <= 1 <= hi and e.lower <= 2 <= e.upper  # Γ̄ = 2: the cut keeps every production
        assert not any("IX.145(c)" in c for c in e.claims)


# -- IX.145(a): an infinite row, the lower end at a tail stop's charge 4^{-N} ----------------------------------


def geometric_terminals(**kw):
    # one rule with terminal productions t_k (k ≥ 0) of charge one at shares 2^{-(k+1)}: Γ̄ = 1
    return cn.InfiniteRow(lambda k: ((), 1, F(1, 2 ** (k + 1))), **kw)


def test_a_tail_share_exact_and_bounded():
    g = cn.CountableGrammar(0, lambda r: geometric_terminals(share_scale=1))
    row = cn.kept_row(g, 0, 3)
    assert row.tail_share == F(1, 8) and row.tail_share_kind == cn.STATED and len(row.kept) == 3
    g = cn.CountableGrammar(0, lambda r: geometric_terminals(tail_share=lambda k: F(1, 2**k)))
    assert cn.kept_row(g, 0, 5).tail_share == F(1, 32)
    g = cn.CountableGrammar(0, lambda r: geometric_terminals(share_scale_bound=2))
    row = cn.kept_row(g, 0, 2)
    assert row.tail_share == F(5, 4) and row.tail_share_kind == cn.BOUND


def test_a_nondecreasing_tail_stop_charges_are_needed():
    # the tail stop charged 4^{-N} at N: the lower end is at most 2·2^{-N} while Γ̄ = 1 (IX.145(a), third witness)
    g = cn.CountableGrammar(0, lambda r: geometric_terminals(share_scale=1, tail_charge_bound=lambda k: 1),
                            charge_floor=1, share_scale="one")
    for N in (1, 4, 8):
        e = cn.rule_cut_ends(g, 0, N, tsc=F(1, 4**N))
        assert e.lower <= 2 * 2.0**-N and e.upper >= 1
    # at one tail stop's charge 1, equal to every charge, the tail stop prices the tail exactly: the lower end is Γ̄
    for N in (1, 4, 30):
        e = cn.rule_cut_ends(g, 0, N, tsc=1)
        assert 1 - 1e-9 < e.lower <= 1 and any("converge to Γ̄_sp" in c for c in e.claims)


def test_a_upper_bound_on_the_tail_share_still_lies_below():
    g = cn.CountableGrammar(0, lambda r: geometric_terminals(share_scale_bound=F(3, 2), tail_charge_bound=lambda k: 1))
    e = cn.rule_cut_ends(g, 0, 6, tsc=1)
    assert e.lower <= 1 and e.rows[0].tail_share_kind == cn.BOUND


# -- IX.145(d): the two rule truncations differ ------------------------------------------------------------------


def three_rules(r):
    return {0: [((), 1, H), ((1,), 1, H)], 1: [((1,), 1, H), ((2,), 1, H)], 2: [((), 1, H), ((), 1, H)]}[r]


def test_d_the_two_truncations_differ():
    # R_0 → a | ⟨R_1⟩, R_1 → ⟨R_1⟩ | ⟨R_2⟩, R_2 → b | b′, equal shares 1/2, charge one, N = 1: the renormalised cut at
    # the productive kept family is 1 at R_0 and the renormalised rule truncation 2
    g = cn.CountableGrammar(0, three_rules, charge_floor=1, share_scale="one")
    p = cn.productive_rule_truncation(g, 0, 1, index=int)
    r = cn.renormalised_rule_truncation(g, 0, 1, index=int)
    assert p.lo <= 1 <= p.hi and r.lo <= 2 <= r.hi
    assert r.claims and not p.claims  # (d)(ii)'s convergence reads a productive skeleton, not promised here
    assert cn.productive_rule_truncation(g, 0, 1, index=int, promised=(cn.PRODUCTIVE,)).claims
    assert math.isinf(cn.renormalised_rule_truncation(g, 1, 1, index=int).hi)  # R_1's survivor refers to itself only


def test_d_refusals():
    g = cn.CountableGrammar(0, three_rules)
    with pytest.raises(scfg.Refused, match="not productive within the first N"):
        cn.productive_rule_truncation(g, 1, 1, index=int)
    with pytest.raises(scfg.Refused, match="not a rule of the productive rule truncation"):
        cn.productive_rule_truncation(g, 2, 1, index=int)
    assert math.isinf(cn.renormalised_rule_truncation(g, 2, 1, index=int).lo)
    with pytest.raises(scfg.InvalidArgument, match="indexing"):
        cn.renormalised_rule_truncation(g, 0, 1)
    inf = cn.CountableGrammar(0, lambda r: geometric_terminals(share_scale=1))
    with pytest.raises(scfg.Refused, match="infinitely many productions"):
        cn.renormalised_rule_truncation(inf, 0, 1, index=lambda r: 0)


# -- IX.145(e): the joint bracket and its two witnesses ------------------------------------------------------------


def test_e_share_scale_at_most_one_is_needed():
    # one rule of index 1, two terminals of charge one at share one each, both kept, tsc 1: the lower system at
    # n = 0 holds the rule at 1, above Γ̄ = 1/2
    e = cn.rule_cut_ends(one_rule([((), 1, 1), ((), 1, 1)], charge_floor=1), 0, 3, tsc=1, n=0, index=lambda r: 1)
    assert e.lower == 1 and math.isinf(e.upper) and not e.is_bracket
    assert e.hypotheses["share scale at most one"] == "fails"
    assert not any(c.startswith("IX.145(e)(i)") for c in e.claims)


def test_e_tail_stop_below_the_whole_row_is_needed():
    # one rule of index 1, one terminal of charge 1/2 at share one, kept, tsc 1: held at 1, above Γ̄ = 1/2
    g = one_rule([((), H, 1)], charge_floor=H, share_scale="one")
    e = cn.rule_cut_ends(g, 0, 3, tsc=1, n=0, index=lambda r: 1)
    assert e.lower == 1 and e.hypotheses["tail stop's charge at most every charge on the rows read"] == "fails" and not e.is_bracket


def pass_with_infinite_terminals():
    # R_n → ⟨R_{n+1}⟩ (share 1/2) | t_k (k ≥ 1, share 2^{-(k+1)}), every charge one: Γ̄ = √2 at every rule
    def production(k):
        return (1, 1, H) if k == 0 else (0, 1, F(1, 2 ** (k + 1)))

    return cn.CountableGrammar.chain(lambda n: cn.InfiniteRow(production, share_scale=1,
                                                              tail_charge_bound=lambda k: 1),
                                     charge_floor=1, share_scale="one")


def test_e_joint_bracket_on_infinite_rows():
    g = pass_with_infinite_terminals()
    prev = None
    for N, n in ((2, 2), (6, 6), (20, 20), (40, 40)):
        e = cn.rule_cut_ends(g, 0, N, tsc=1, n=n)
        assert e.is_bracket and claimed(e, "IX.145(e)(iv): the joint bracket")
        assert F(e.lower) ** 2 <= 2 <= F(e.upper) ** 2  # the ends enclose √2, in exact arithmetic
        if prev is not None:
            assert prev.lower <= e.lower + 1e-12 and e.upper <= prev.upper + 1e-12
        prev = e
    assert prev.upper - prev.lower < 1e-6


# -- IX.145(f): the bracketed row -------------------------------------------------------------------------------


def test_f_row_brackets_on_the_infinite_row():
    g = cn.CountableGrammar(0, lambda r: geometric_terminals(share_scale=1, tail_charge_bound=lambda k: 1),
                            charge_floor=1, share_scale="one")
    e = cn.rule_cut_ends(g, 0, 20, tsc=1)
    rows = cn.cut_rows(e)
    for k, (lo, hi) in enumerate(rows.kept):  # P(t_k) = 2^{-(k+1)} at Γ̄ = 1
        assert lo <= F(1, 2 ** (k + 1)) <= hi
    assert rows.tail_hi >= F(1, 2**20) and rows.tail_lo <= F(1, 2**20)
    assert rows.tail_charge_per_node >= F(1, 2**20)


def test_f_refused_where_the_lower_end_is_not_below():
    g = one_rule([((), H, H), ((), Q, H)])
    e = cn.rule_cut_ends(g, 0, 0, tsc=1, kept=lambda N, r: 1)
    with pytest.raises(scfg.Refused, match="not shown below"):
        cn.cut_rows(e)


# -- IX.145(g): the error in the tail's share, before solving ---------------------------------------------------


def test_g_iii_region():
    b = cn.tail_error_bounds(c=1, y=2, tail_share_sup=F(1, 64))
    assert b.lower_gap == F(1, 64) * 2 / 1 / F(1, 2) and b.upper_gap == 4 * b.lower_gap
    assert cn.tail_error_bounds(c=1, y=2, tail_share_sup=F(1, 4)).upper_gap is None  # 4·(1/2) > 1/2


def test_g_i_ii():
    b = cn.tail_error_bounds(eps=F(1, 10), upsilon=F(1, 2))
    assert b.lower_gap == F(1, 6)  # ε/(υ + ε)
    assert b.upper_gap == F(19, 71)  # ε(1 − υε)/(υ(1 − ε + ε²) − ε); below ε/(υ − 2ε) = 1/3 and 4ε/υ = 4/5
    # beyond 4ε ≤ υ, and beyond 2ε < υ, up to the threshold ε < υ(1 − ε + ε²)
    assert cn.tail_error_bounds(eps=F(1, 5), upsilon=F(1, 2)).upper_gap == F(9, 11)
    assert cn.tail_error_bounds(eps=F(3, 10), upsilon=F(1, 2)).upper_gap == F(51, 19)
    # at 4ε = 3υ no bound: some cut with these two numbers is infinite
    assert cn.tail_error_bounds(eps=F(1, 2), upsilon=F(2, 3)).upper_gap is None
    assert cn.tail_error_bounds(eps=1, upsilon=1).upper_gap is None  # ε < 1 is read
    with pytest.raises(scfg.InvalidArgument):
        cn.tail_error_bounds(eps=F(1, 2), upsilon=2)


@pytest.mark.parametrize("eps,ups", [(F(1, 10), F(1, 2)), (F(3, 10), F(1, 2)), (F(1, 2), F(4, 5))])
def test_g_ii_one_rule_attains_the_bound(eps, ups):
    """`R → a | ⟨R⟩`, unit charge, normalised shares `x` on `a` and `y` on `⟨R⟩`: `Γ̄ = (1 − y)/(x + y)`. With `a`
    dropped and the tail stop's charge one, `ε = xΓ̄` and `υ = Φ(0)/Γ̄ = 1/((x + y)Γ̄)`; the cut solves `G = (1 + G)/y`."""
    # Γ̄ = g solves 1/g = x + y/(1 + g), with x = ε/g and υ = 1/((x + y)g)
    # from υ: (x + y)g = 1/υ, so y·g = 1/υ − ε; the equation gives y·g/(1 + g) = 1 − ε
    g = (1 / ups - eps) / (1 - eps) - 1
    x, y = eps / g, (1 / ups - eps) / g
    assert g > 0 and 1 / g == x + y / (1 + g)
    cut = 1 / (y - 1)
    assert cut == g * (1 + cn.tail_error_bounds(eps=eps, upsilon=ups).upper_gap)


# -- what a call may claim, and from what ---------------------

LOWER_CONVERGES = "increase and converge"


def test_productive_truncation_at_an_index_above_n_has_no_value_and_no_infinite_claim():
    # IX.145(d)(ii): nothing is said of a rule of index above N (the statement asks `e R ≤ N`); the refusal says so and does
    # not claim the productive kept family's least fixed point is infinite there (at R_2, N = 1 it keeps b and b′)
    g = cn.CountableGrammar(0, three_rules, charge_floor=1, share_scale="one")
    with pytest.raises(scfg.Refused) as ex:
        cn.productive_rule_truncation(g, 2, 1, index=int)
    assert "not a rule of the productive rule truncation" in str(ex.value) and "∞" not in str(ex.value)
    assert "not productive" not in str(ex.value)


def test_a_kept_row_carries_the_promised_tail_charge_bound():
    g = cn.CountableGrammar(0, lambda r: geometric_terminals(share_scale=1, tail_charge_bound=lambda k: 1))
    row = cn.kept_row(g, 0, 2)
    assert row.tail_charge_bound == 1 and row.tail_charge_bound_kind == "promised"


def tail_row_two(share_scale_bound=None, **kw):
    # one rule: terminal productions t_k of charge one at shares 2^{-(k+1)} (true share scale one, Γ̄ = 1)
    return cn.CountableGrammar(0, lambda r: geometric_terminals(share_scale_bound=share_scale_bound,
                                                                tail_charge_bound=lambda k: 1, **kw))


def test_a_false_bound_on_the_tail_share_is_the_callers_and_is_recorded_as_a_promise():
    # probe 1, P7: the bound 0.76 is below the true scale one; the module cannot see that, so the lower end 1.3158 is
    # above Γ̄ = 1: the claim is issued only as the caller's promise, never as a certified one
    e = cn.rule_cut_ends(tail_row_two(share_scale_bound=F(1, 2) + F(1, 4) + F(1, 100)), 0, 2, tsc=1)
    assert e.rows[0].tail_share_kind == cn.BOUND and e.hypotheses[cn.TAIL_SHARES] == "promised"
    claim = next(c for c in e.claims if c.startswith("IX.145(a): the lower end lies below"))
    assert "under the caller's promise that" in claim and cn.TAIL_SHARES in claim
    assert e.lower > 1  # the promise is false here, and the result carries it as a promise
    # a finite row's tail share is computed from the description: checked, no promise
    g = cn.CountableGrammar(0, lambda r: [((), 1, H), ((), 2, H)])
    f = cn.rule_cut_ends(g, 0, 0, tsc=1, kept=lambda N, r: 1)
    assert f.hypotheses[cn.TAIL_SHARES] == "checked"
    assert next(c for c in f.claims if c.startswith("IX.145(a)")) == "IX.145(a): the lower end lies below Γ̄_sp"


def test_joint_bracket_is_not_claimed_without_the_family():
    # probe 1, P4: a kept function nobody promised is not shown to be a family (increasing and exhausting)
    g = cn.CountableGrammar.chain(lambda n: [(0, 1, H), (1, 1, H)], charge_floor=1, share_scale="one")
    e = cn.rule_cut_ends(g, 0, 3, tsc=1, n=3, kept=lambda N, r: 2)
    assert e.hypotheses[cn.FAMILY] == "unknown" and not e.is_bracket
    assert not any("(iv)" in c or "decreases" in c or "converges" in c or LOWER_CONVERGES in c for c in e.claims)
    assert any(c.startswith("IX.145(e)(i): the lower system's least fixed point lies below") for c in e.claims)
    assert F(e.lower) ** 2 <= 2 <= F(e.upper) ** 2  # the pointwise order stays: an exact rational enclosure of √2
    p = cn.rule_cut_ends(g, 0, 3, tsc=1, n=3, kept=lambda N, r: 2, promised=(cn.FAMILY,))
    assert p.is_bracket and any("(iv)" in c and cn.FAMILY in c for c in p.claims)  # worded as the promise it is


def reached_through_a_dropped_production(r):
    # R_0 → a | ⟨R_1⟩ at shares 1/2; R_1 has one terminal row per k, charge 1/100, shares 2^{-(k+1)}: Γ̄(R_0) = 202/201
    if r == 0:
        return [((), 1, H), ((1,), 1, H)]
    return cn.InfiniteRow(lambda k: ((), F(1, 100), F(1, 2 ** (k + 1))), share_scale=1,
                          tail_charge_bound=lambda k: F(1, 100))


def test_no_convergence_claim_from_the_rows_read_at_one_n():
    # probe 2: at N = 0 the rule R_1 (charges 1/100 below tsc = 1) is reached only through a dropped production and is
    # never read; the claim that the lower ends converge is not issued, as "at most every charge at every rule" is
    # neither checked nor promised; the exact solved charge is 202/201 and the lower end at N = 1 lies above it
    g = cn.CountableGrammar(0, reached_through_a_dropped_production, share_scale="one")
    kept = lambda N, r: (1 if N == 0 else 2) if r == 0 else N  # noqa: E731
    e0 = cn.rule_cut_ends(g, 0, 0, tsc=1, kept=kept, promised=(cn.FAMILY,))
    assert e0.hypotheses[cn.TSC_BELOW] == "unknown" and 1 not in e0.rows
    assert not any(LOWER_CONVERGES in c for c in e0.claims)
    # promised: the claim is issued as the caller's, with the promise named
    p0 = cn.rule_cut_ends(g, 0, 0, tsc=1, kept=kept, promised=(cn.FAMILY, cn.TSC_BELOW, cn.TSC_POSITIVE))
    assert any(LOWER_CONVERGES in c and "under the caller's promise that" in c and cn.TSC_BELOW in c for c in p0.claims)
    # the row read at the next N violates the promise: the status records it and the claim is withdrawn
    p1 = cn.rule_cut_ends(g, 0, 1, tsc=1, kept=kept, promised=(cn.FAMILY, cn.TSC_BELOW, cn.TSC_POSITIVE))
    assert p1.hypotheses[cn.TSC_BELOW] == "fails" and not any(LOWER_CONVERGES in c for c in p1.claims)
    assert F(p1.lower) > F(202, 201)  # the lower end is above Γ̄ here, which the withdrawn claim would have denied


def test_hypotheses_at_every_rule_are_checked_only_where_the_check_covers_every_rule():
    # a constant tail stop's charge on a pattern, whose rows are all read, is checked; on a described grammar with a
    # declared floor it is the caller's promise; a function of the rule is read on the rows only
    half = H
    pat = cn.CountableGrammar.one_counter({(0, 0): [((), 1, half), (((1, 0), (1, 0)), 1, half)]},
                                          {0: [((), 1, half), (((1, 0), (1, 0)), 1, half)]}, 1)
    e = cn.rule_cut_ends(pat, (0, 0), 2, tsc=1, n=2)
    assert e.hypotheses[cn.TSC_BELOW] == "checked" and e.hypotheses[cn.TSC_POSITIVE] == "checked"
    assert e.hypotheses[cn.RF] == "checked"  # (RF) derived from the checked charge floor and finite share scale
    g = cn.CountableGrammar.chain(lambda n: [(0, 1, H), (1, 1, H)], charge_floor=1, share_scale="one")
    d = cn.rule_cut_ends(g, 0, 2, tsc=1, n=2)
    assert d.hypotheses[cn.TSC_BELOW] == "promised" and d.hypotheses[cn.RF] == "promised"
    f = cn.rule_cut_ends(g, 0, 2, tsc=lambda r: 1, n=2)
    assert f.hypotheses[cn.TSC_BELOW] == "unknown" and f.hypotheses[cn.TSC_POSITIVE] == "unknown"
    assert f.hypotheses["unnormalised shares"] == "the description's contract"
    h = cn.rule_cut_ends(g, 0, 2, tsc=2, n=2)  # above the charges: at most every dropped charge fails nowhere read, the rest not
    assert h.hypotheses["tail stop's charge at most every charge on the rows read"] == "fails" and h.hypotheses[cn.TSC_BELOW] == "fails"


def test_the_decrease_of_the_cut_along_the_family_needs_the_family():
    g = cn.CountableGrammar(0, lambda r: [((), 1, H), ((), 2, H)], charge_floor=1, share_scale="one")
    e = cn.rule_cut_ends(g, 0, 0, tsc=1, kept=lambda N, r: 1)
    assert claimed(e, "IX.12(d): the cut's least fixed point lies above Γ̄_sp")
    assert not any("decreases" in c for c in e.claims)
    p = cn.rule_cut_ends(g, 0, 0, tsc=1, kept=lambda N, r: 1, promised=(cn.FAMILY,))
    assert any("decreases" in c for c in p.claims)


def test_g_ii_hypotheses_name_the_tail_stop_below_the_dropped_charges():
    b = cn.tail_error_bounds(eps=F(1, 10), upsilon=F(1, 2))
    assert "tsc(R) at most the charge of every dropped production" in b.hypotheses[1]
    assert "weight" not in " ".join(b.hypotheses) and "weight" not in (cn.tail_error_bounds.__doc__ or "")


# -- IX.12(d): the renormalised cut is not monotone in the kept set (the book's witness, six numbers) -------------


def test_12d_witness_three_terminals():
    # one rule a | b | c at shares 1/3 each, charges 1, 3, 1/2, the first N kept: the renormalised cut is 1, 3/2, 9/10
    # and the cut 3, 9/4, 9/10 at N = 1, 2, 3, with Γ̄ = 9/10 (witness_threeTerminal_rescaled_chargedLfp_not_monotone)
    t = F(1, 3)
    g = cn.CountableGrammar(0, lambda r: [((), 1, t), ((), 3, t), ((), F(1, 2), t)], charge_floor=F(1, 2),
                            share_scale="one")
    stated = {1: (F(1), F(3)), 2: (F(3, 2), F(9, 4)), 3: (F(9, 10), F(9, 10))}
    for N, (f, c) in stated.items():
        e = cn.rule_cut_ends(g, 0, N, tsc=F(1, 2), kept=lambda N, r: N, renormalised=True, promised=(cn.FAMILY,))
        lo, hi = e.renormalised
        assert F(lo) <= f <= F(hi) and F(hi) - F(lo) < F(1, 10**9)
        assert c <= F(e.upper) < c + F(1, 10**9)
    # the renormalised values are not monotone in N (1 < 3/2 > 9/10), the cuts are antitone (3 > 9/4 > 9/10)
    assert stated[1][0] < stated[2][0] > stated[3][0] and stated[1][1] > stated[2][1] > stated[3][1]


# -- IX.145(e)(iii): the charge floor is needed (IX.W3 at c = 3, with a level) ------------------------------------


def park_upper_bound_w3(M=20):
    """An exact Park certificate for Γ̄(R_0) on IX.W3 at c = 3: x_n = 6·3^{-n} for n ≥ M is a supersolution of the
    charged operator (Φ(x)(R_n) = 2s/(s + 1) ≤ 2s with s = 3^{-n} + x_{n+1} = 3^{-n} + 6·3^{-n-1} = 3·3^{-n}, so Φ(x)(R_n) ≤ 6·3^{-n}),
    and below M, x_n = Φ(x)(R_n) rounded up to 1e-12 (the rounding is amplified by 2^M below M, hence M = 20), which keeps a
    supersolution (Φ is monotone)."""
    x = {M: F(6, 3**M)}
    for n in range(M - 1, -1, -1):
        v = 1 / (H + H / (F(1, 3**n) + x[n + 1]))
        x[n] = F(-((-v.numerator * 10**12) // v.denominator), 10**12)
    return x[0]


def test_e_iii_the_charge_floor_is_needed_on_w3_at_c3():
    c = F(3)
    g = cn.CountableGrammar.chain(lambda n: [(0, 1, H), (1, c**-n, H)])
    kept = lambda N, n: 2 if n < N else 1  # noqa: E731  (h)'s kept sets: the indexing by level
    tsc = lambda n: min(F(1), c**-n)  # noqa: E731
    gbar_hi = park_upper_bound_w3()  # Γ̄(R_0) ≤ it, in exact arithmetic
    # a certified lower end of the upper system's least fixed point: the module's finite solve of the cut system
    # (a finite system has a charge floor, IX.98(a), so its checked subsolution lies below its least fixed point)
    for N in (30, 60):
        e = cn.rule_cut_ends(g, 0, N, tsc=tsc, kept=kept, n=N, promised=(cn.FAMILY,))
        cut = cn._assemble(g, 0, N, kept, "cut", cn._tsc_of(tsc), int, N, 10**5)
        lo, hi, _ = cn._solve_finite(cut)
        # the module's vector is only a candidate: it is verified HERE as a subsolution s <= Φ(s), in exact rationals
        # (a subsolution lies below the greatest fixed point, the least on a finite system with positive charges at
        # share scale at most one), so the bound below does not rest on the module's solver
        sv = {r: F(float(v)) for r, v in zip(cut.rules, lo)}
        for i, r in enumerate(cut.rules):
            tot = sum((sh / (ch + sum(sv[cut.rules[j]] for j in refs))
                       for ro, refs, ch, sh in zip(cut.rule_of, cut.refs, cut.charge, cut.share) if ro == i), F(0))
            assert sv[r] <= 1 / tot
        assert sv[cut.rules[0]] > F(1368, 10**3) > gbar_hi + F(5, 10**2)  # the upper system stays above Γ̄ by about 0.06
        assert gbar_hi < F(1308, 10**3)
        assert F(e.lower) <= gbar_hi and F(e.upper) >= sv[cut.rules[0]]
        assert not any("IX.145(e)(iii)" in c_ or "(iv)" in c_ for c_ in e.claims) and not e.is_bracket
        assert e.hypotheses["charge floor"] == "unknown"


# -- the renormalised cut's rows are IX.145(c)'s, its convergence IX.12(d)'s --------------------------


def test_rows_cite_ix145c_and_the_convergence_ix12d_no_productive_skeleton():
    # R_0 -> a | R_1 is productive; R_1 -> R_1 (no terminal production) is not, and R_0 -> ... reaches it through the
    # second production of R_0: R_0 -> a | R_1, R_1 -> R_1; the tsc at the infinite rule is irrelevant (Γ̄(R_1) = ∞)
    g = cn.CountableGrammar(0, lambda r: [((), 1, H), ((1,), 1, H)] if r == 0 else [((1,), 1, 1)],
                            charge_floor=1, share_scale="one")
    e = cn.rule_cut_ends(g, 0, 2, tsc=1, renormalised=True, promised=())
    assert e.upper_values[1] == math.inf  # Γ̄ is infinite at R_1: IX.145(c) is worded "where Γ̄_sp is finite"
    d = [c for c in e.claims if c.startswith("IX.12(d): under the charge floor at a share profile")]
    r = [c for c in e.claims if c.startswith("IX.145(c)")]
    assert len(d) == 1 and len(r) == 1 and "productive skeleton" in r[0] and "pricing outputs" in r[0]
    assert "IX.145(c)" not in d[0] and "rows" not in d[0]  # IX.12(d) does not state the rows
    assert not any(c.startswith("IX.12(d), IX.145(c)") for c in e.claims)
    # share scale below one declared: neither is issued
    g2 = cn.CountableGrammar(0, lambda r: [((), 1, Q), ((0,), 1, Q)], charge_floor=1, share_scale="at most one")
    e2 = cn.rule_cut_ends(g2, 0, 2, tsc=1, renormalised=True)
    assert not any(c.startswith(("IX.145(c)", "IX.12(d): under the charge floor at a share")) for c in e2.claims)
