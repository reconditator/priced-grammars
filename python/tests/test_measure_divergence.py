"""The divergence between two pricings, the surprisal shift and Rényi divergences (G61)."""

import importlib
import itertools
import math

import numpy as np
import pytest
from measure_oracle import HARD, light_law, light_shares, probability, random_shares, wild_shares

import scfg
from grammars import BATTERY, branching, costs, mutual
from scfg import measure


def tolerance(tail):
    return 1e-9 + 1e4 * tail


def second_pricing(p, seed):
    """Another light pricing on the same skeleton: perturbed light shares at a fixed random charge
    (light too, so the enumerated list carries all but a negligible tail of both laws)."""
    g = p.grammar
    rng = np.random.default_rng(seed)
    m = light_shares(g) * rng.uniform(0.5, 2.0, len(g.productions))
    m = m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
    return g.price(charge=rng.uniform(0.5, 3.0, len(g.productions)), shares=m)


@pytest.mark.parametrize("make", BATTERY)
def test_divergence_matches_the_enumerated_law(make):
    """II.28(a): KL_s(P ‖ Q) = Σ_R v^P_s(R) KL_R = Σ_τ P(τ) ln(P(τ)/Q(τ))."""
    p, law, tail = light_law(make)
    q = second_pricing(p, 3)
    direct = sum(pr * math.log(pr / probability(q, d)) for d, pr in law)
    tol = tolerance(tail)
    assert measure.divergence(p, q) == pytest.approx(direct, rel=10 * tol, abs=10 * tol)
    shifts = [(pr, measure.surprisal_shift(p, q, d)) for d, pr in law]
    mean = sum(pr * x for pr, x in shifts)
    assert mean == pytest.approx(direct, rel=1e-9, abs=1e-12)  # II.28(b): the pointwise reading
    var = sum(pr * (x - mean) ** 2 for pr, x in shifts)
    assert measure.surprisal_shift_variance(p, q) == pytest.approx(var, rel=100 * tol, abs=100 * tol)


@pytest.mark.parametrize("make", BATTERY)
def test_row_divergence_pricing_form(make):
    g = make()
    p = g.price(shares=random_shares(g, 1))
    q = second_pricing(p, 2)
    P, Q = p.probabilities.array, q.probabilities.array
    direct = np.bincount(g.prod_rule, P * np.log(P / Q))
    assert np.allclose(measure.row_divergence(p, q).array, direct, atol=1e-12)
    assert np.all(measure.row_divergence(p, q).array >= -1e-14)


@pytest.mark.parametrize("make", BATTERY)
def test_divergence_zero_exactly_when_rows_agree(make):
    g = make()
    p = g.price()
    assert measure.divergence(p, g.price()) == pytest.approx(0, abs=1e-14)
    rescaled = g.price(charge=3.0 * p.charge.array)  # G5: same law
    assert measure.divergence(p, rescaled) == pytest.approx(0, abs=1e-12)
    other = g.price(shares=random_shares(g, 7))
    if any(len(g.rule(r)) > 1 for r in g.rules):
        assert measure.divergence(p, other) > 1e-8


@pytest.mark.parametrize("make", BATTERY)
def test_two_law_powered_sums_match_the_enumerated_law(make):
    """II.28(c): Z^{(α)}(s) = Σ_τ P(τ)^α Q(τ)^{1−α}, in (0, 1] on [0, 1]; Rényi monotone, → KL as α ↑ 1."""
    p, law, tail = light_law(make)
    q = second_pricing(p, 5)
    s = p.grammar.start
    tol = tolerance(tail)
    for alpha in (0.0, 0.3, 0.7, 1.0):
        direct = sum(pr**alpha * probability(q, d) ** (1 - alpha) for d, pr in law)
        Z = measure.two_law_powered_sums(p, q, alpha)[s]
        if alpha == 0:
            assert pytest.approx(1.0, rel=1e-9) == Z  # Q's whole mass on P's (full) support
        else:
            assert pytest.approx(direct, rel=100 * tol, abs=100 * tol) == Z
        assert 0 < Z <= 1 + 1e-12
    KL = measure.divergence(p, q)
    ladder = [measure.renyi_divergence(p, q, a) for a in (0.2, 0.5, 0.9, 0.999, 1.0)]
    for lower, upper in itertools.pairwise(ladder):
        assert lower <= upper + 1e-9
    assert ladder[-2] == pytest.approx(KL, rel=1e-2, abs=1e-6)
    assert ladder[-1] == KL


def test_one_rule_witness_closed_forms():
    """s → ⟨s⟩ | e with stay outputs p, q: Z^{(α)} = (1−p)^α(1−q)^{1−α}/(1 − p^α q^{1−α}); the order α_c."""
    g = scfg.Grammar.from_text('s -> s | "e"')
    a, b = 0.2, 0.8
    P = g.import_probabilities({"s": [a, 1 - a]})
    Q = g.import_probabilities({"s": [b, 1 - b]})
    for alpha in (0.0, 0.5, 1.0):
        closed = (1 - a) ** alpha * (1 - b) ** (1 - alpha) / (1 - a**alpha * b ** (1 - alpha))
        assert measure.two_law_powered_sums(P, Q, alpha)["s"] == pytest.approx(closed, rel=1e-12)
    assert measure.two_law_powered_sums(P, Q, 0.5)["s"] == pytest.approx(2 / 3)
    # α ≥ 1: Z^{(α)} finite iff the stay coefficient (first stay)^α (second stay)^{1−α} is below one
    assert measure.divergence_order(P, Q) == math.inf  # 0.8 (0.2/0.8)^α < 1 at every α ≥ 1
    alpha_c = math.log(1 / a) / math.log(b / a)  # 0.2 (0.8/0.2)^α < 1 iff α < ln 5 / ln 4
    assert measure.divergence_order(Q, P) == pytest.approx(alpha_c, rel=1e-8)
    assert measure.divergence_order_bound(Q, P) == pytest.approx(alpha_c, rel=1e-8)


@pytest.mark.parametrize("make", [branching, mutual, costs])
def test_divergence_order_is_bounded_by_the_radius_order(make):
    """II.33(c): α_c ≤ min_C α_C; past α_c the Rényi divergence is infinite."""
    g = make()
    p = g.price(shares=random_shares(g, 11))
    q = g.price(shares=random_shares(g, 12))
    alpha_c = measure.divergence_order(p, q)
    assert 1 < alpha_c <= measure.divergence_order_bound(p, q) * (1 + 1e-9)
    if math.isfinite(alpha_c):
        assert math.isinf(measure.renyi_divergence(p, q, alpha_c * 1.01 + 0.01))
        assert math.isfinite(measure.renyi_divergence(p, q, 1 + (alpha_c - 1) * 0.9))


def test_divergence_against_draws():
    g = costs()
    p, q = g.price(), g.price(charge=scfg.UnitCharge())
    draws = p.sample(3000, seed=4)
    shifts = np.array([measure.surprisal_shift(p, q, d) for d in draws])
    se = math.sqrt(measure.surprisal_shift_variance(p, q) / len(shifts))
    assert abs(shifts.mean() - measure.divergence(p, q)) < 5 * se


def test_two_skeletons_are_refused():
    with pytest.raises(scfg.InvalidArgument):
        measure.divergence(branching().price(), mutual().price())
    with pytest.raises(scfg.InvalidArgument):
        measure.renyi_divergence(branching().price(), branching().price(), -1)


# -- divergence order bound: no overflow, equal to alpha_c on the linear grammars
@pytest.mark.parametrize("trials", [2, pytest.param(20, marks=pytest.mark.slow)])
def test_divergence_order_bound_survives_overflow(trials):
    rng = np.random.default_rng(0)
    extra = [scfg.Grammar.from_text('S -> S S S S S | "a" | "b"'), scfg.Grammar.from_text(HARD)]
    for g in [make() for make in BATTERY] + extra:
        q = g.price(shares=np.ones(len(g.productions)))
        priced = 0
        for _ in range(trials):
            try:
                p = g.price(shares=wild_shares(g, rng))
            except scfg.SolveFailed:
                continue  # shares within a few e-300 of a face: past float64
            priced += 1
            for a, b in ((p, q), (q, p)):
                bound = measure.divergence_order_bound(a, b)
                order = measure.divergence_order(a, b)
                assert bound >= 1.0 and (order <= bound * (1 + 1e-6) or math.isinf(bound))
        assert 2 * priced >= trials


def test_the_divergence_order_past_what_the_solver_settles():
    """`A → a B | x`, `B → b A | y` at stay probabilities `(p_A, p_B)` against `(q_A, q_B)`: the sum at order `α` is finite
    below `ln(q_A q_B) / ln(q_A q_B / (p_A p_B))`, here 108.4. At 128 the coefficients lie `e^{±157}` apart and the solver
    settles nothing; the radius of the two-law matrix does."""
    g = scfg.Grammar.from_text('A -> "a" B | "x"\nB -> "b" A | "y"')
    p = g.price()
    q = g.price(shares=[0.45183153, 1.54816847, 1.99776842, 0.00223158])
    stay_p, stay_q = (r.probability("A", 0) * r.probability("B", 0) for r in (p, q))
    exact = math.log(stay_q) / math.log(stay_q / stay_p)
    assert 108 < exact < 109
    assert measure.divergence_order(p, q) == pytest.approx(exact, rel=1e-8)
    assert measure.divergence_order_bound(p, q) == pytest.approx(exact, rel=1e-8)


def test_an_order_no_probe_settles_is_undecided_and_not_infinite():
    crossing = importlib.import_module("scfg.measure.divergence")._crossing

    def unsettled(alpha):
        if alpha > 4:
            raise scfg.Undecided("within rounding")
        return False

    with pytest.raises(scfg.Undecided, match="above 4 "):
        crossing(unsettled)
    assert crossing(lambda alpha: False) == math.inf


def test_divergence_order_bound_equals_alpha_c_on_the_linear_grammar():
    g = scfg.Grammar.from_text('S -> S | "e"')
    p = g.import_probabilities({"S": [0.2, 0.8]}, charge=scfg.UnitCharge())
    q = g.import_probabilities({"S": [0.6, 0.4]}, charge=scfg.UnitCharge())
    exact = math.log(0.2) / math.log(0.2 / 0.6)
    assert measure.divergence_order_bound(q, p) == pytest.approx(exact, rel=1e-8)
    assert measure.divergence_order(q, p) == pytest.approx(exact, rel=1e-6)


# -- the skeleton forgets costs and tokens
def test_same_skeleton_ignores_costs_and_tokens():
    a = scfg.Grammar.from_text('S -> S S | "a"').price()
    b = scfg.Grammar.from_text('S -> S S [cost=3] | "bb" [cost=1]').price()
    assert measure.divergence(a, b) >= 0.0
    assert measure.row_divergence(a, b).array.shape == (1,)
    c = scfg.Grammar.from_text('S -> S S S | "a"').price()
    with pytest.raises(scfg.InvalidArgument):
        measure.divergence(a, c)
    d = scfg.Grammar.from_text('S -> S T | "a"\nT -> "a"').price()
    e = scfg.Grammar.from_text('S -> T S | "a"\nT -> "a"').price()
    with pytest.raises(scfg.InvalidArgument):
        measure.divergence(d, e)
