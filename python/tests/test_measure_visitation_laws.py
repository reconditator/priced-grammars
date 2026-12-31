"""`scfg.measure.visitation`: the one visitation at any proper law (II.42, II.43(a)), the pointed law and a
uniform node of a drawn derivation (II.41(b), (c)), and `M^k` (I.40), at their witness numbers."""

import math

import numpy as np
import pytest
from witnesses import W_II_41_c, W_II_42_d

import scfg
from scfg import measure
from scfg.errors import InvalidArgument


# ----------------------------------------------------------------------------------- II.42(d)'s witnesses
def test_critical_law_visits_are_infinite():
    """(i) `S → ⟨S⟩⟨S⟩ | ε` at `(1/2, 1/2)`: `q ≡ 1`, `v = ∞`, and (b) reads `∞ = ∞ · 1/2` at both productions."""
    g, law = W_II_42_d.critical()
    lv = measure.law_visits(g, law)
    assert lv.finishing["S"] == 1.0
    assert math.isinf(lv.visits["S"])
    assert all(math.isinf(lv.uses[("S", i)]) for i in range(2))


def test_supercritical_law_uses_are_not_visits_times_the_row():
    """(ii) `s → ⟨s⟩⟨s⟩ | a` at `Q(stay) = 0.6`: `q_s = 2/3`, `v = 10/3`, `t(a) = 2 ≠ 4/3 = v·Q(a)`."""
    g, law = W_II_42_d.supercritical()
    lv = measure.law_visits(g, law)
    assert lv.finishing["s"] == pytest.approx(2 / 3, rel=1e-12)
    assert lv.visits["s"] == pytest.approx(10 / 3, rel=1e-12)
    assert lv.uses[("s", 1)] == pytest.approx(2.0, rel=1e-12)
    assert lv.visits["s"] * 0.4 == pytest.approx(4 / 3, rel=1e-12)
    assert lv.mean(np.ones(2)) == pytest.approx(10 / 3, rel=1e-12)  # II.43(a) at f ≡ 1 (pointing)


def test_critical_law_with_a_zero_row_need_not_finish():
    """(iii) `s → ⟨A⟩ | b` at `(1/2, 1/2)`, `A → ⟨A⟩ | a` at `(1, 0)`: `q_A = 0`, `q_s = 1/2`,
    `t(s → ⟨A⟩) = 0 ≠ 1/4 = v_s(s)·1/2`."""
    g, law = W_II_42_d.zero_row()
    lv = measure.law_visits(g, law)
    assert lv.finishing["A"] == 0.0 and lv.finishing["s"] == pytest.approx(0.5, rel=1e-12)
    assert lv.visits["s"] == pytest.approx(0.5, rel=1e-12) and lv.visits["A"] == 0.0
    assert lv.uses[("s", 0)] == 0.0 and lv.visits["s"] * 0.5 == pytest.approx(0.25)


# --------------------------------------------------------------------------- II.42(b), (c) at ordinary laws
def test_subcritical_reading_is_the_visitation_of_II_2():
    """(c): at a pricing output `law_visits` is `visits` and `production_visits`; (b) `t = v × row` (`q_s = 1`)."""
    g = scfg.Grammar.from_text('S -> S S "x" | A | "a"\nA -> "b" A | S "c" | "d"')
    p = g.price(charge=scfg.UnitCharge(), shares={"S": [0.5, 1.0, 1.5], "A": [1.0, 0.5, 1.5]})
    for start in ("S", "A"):
        lv = measure.law_visits(p, start=start)
        assert np.allclose(lv.visits.array, measure.visits(p, start).array, rtol=1e-11)
        assert np.allclose(lv.uses.array, measure.production_visits(p, start).array, rtol=1e-11)
        table = {R: [p.probabilities[(R, i)] for i in range(len(g.rule(R)))] for R in g.rules}
        lv2 = measure.law_visits(g, table, start=start)
        assert np.allclose(lv2.visits.array, lv.visits.array, rtol=1e-10)


def test_law_with_zeros_is_read_at_itself():
    """II.42(c) at a law with a zero (a mask's output): read at `Q` itself, no pricing needed."""
    g = scfg.Grammar.from_text('S -> "a" S | B | "c"\nB -> "b" B | "e"')
    lv = measure.law_visits(g, {"S": [0.5, 0.0, 0.5], "B": [0.3, 0.7]})
    assert lv.visits["S"] == pytest.approx(2.0) and lv.visits["B"] == 0.0
    assert lv.mean({("S", 0): 1.0, ("S", 1): 0.0, ("S", 2): 0.0, ("B", 0): 0.0, ("B", 1): 0.0}) == pytest.approx(1.0)


def test_critical_law_strictly_positive_finishes():
    """II.42(b)'s parenthetical: a critical law strictly positive on a productive support finishes (`q = 1`)."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c" S S | "d"')
    lv = measure.law_visits(g, {"S": [0.25, 0.25, 0.25, 0.25]})
    assert lv.finishing["S"] == pytest.approx(1.0, abs=1e-12) and math.isinf(lv.visits["S"])


def test_law_visits_refuses_an_improper_row():
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    with pytest.raises(InvalidArgument, match=r"^law: the row of rule 'S' must be"):
        measure.law_visits(g, {"S": [0.5, 0.4]})


# ------------------------------------------------------------------------------------------- II.41(b), (c)
def test_pointed_law_and_uniform_node_of_W_II_41_c():
    """II.41(c)'s witness: the pointed law labels `(3/4, 1/4)`, a uniform node of a drawn derivation `(5/6, 1/6)`."""
    p = W_II_41_c.priced()
    v = measure.law_visits(p)
    assert v.visits["s"] == pytest.approx(1.0) and v.visits["A"] == pytest.approx(1 / 3)
    assert np.allclose(measure.pointed_label_law(p).array, [0.75, 0.25], atol=1e-12)
    assert np.allclose(measure.uniform_node_label_law(p).array, [5 / 6, 1 / 6], atol=1e-12)


def test_uniform_node_law_equals_pointed_law_at_one_size():
    """II.41(c): when `|τ|` takes one value on `Der(s)` the two laws agree."""
    g = scfg.Grammar.from_text('S -> A B | B A\nA -> "a" | "x"\nB -> "b" | "y"')
    p = g.price(charge=scfg.UnitCharge(), shares={"S": [0.7, 1.3], "A": [0.4, 1.6], "B": [1, 1]})
    assert np.allclose(measure.uniform_node_label_law(p).array, measure.pointed_label_law(p).array, atol=1e-12)


def test_uniform_node_law_against_monte_carlo_on_a_cyclic_grammar():
    """`𝔼[N_R/|τ|]` on an infinite `Der(s)` against seeded draws (6000, within 5 standard errors)."""
    g = scfg.Grammar.from_text('S -> "a" S | B | "c"\nB -> "b" B S | "e"')
    p = g.price(charge=scfg.UnitCharge())
    law = measure.uniform_node_label_law(p)
    draws = p.sample(6000, seed=7)
    frac = np.array([[sum(1 for u in d.nodes() if u.rule == R) / d.size for R in g.rules] for d in draws])
    se = frac.std(axis=0, ddof=1) / math.sqrt(len(draws))
    assert np.all(np.abs(frac.mean(axis=0) - law.array) <= 5 * se + 1e-12)
    assert law.array.sum() == pytest.approx(1.0, abs=1e-10)


# ------------------------------------------------------------------------------------------------- I.40
def test_generation_counts_are_powers_of_the_mean_matrix():
    """I.40: `M^0 = I`, `M^1 = M`, and `Σ_k M^k = (I − M)^{-1}`, whose row `s` is the visitation from `s`."""
    g = scfg.Grammar.from_text('S -> S S "x" | A | "a"\nA -> "b" A | S "c" | "d"')
    p = g.price(charge=scfg.UnitCharge())
    M = p.mean_matrix()
    assert np.array_equal(measure.generation_counts(p, 0), np.eye(2))
    assert np.allclose(measure.generation_counts(p, 1), M)
    total = sum(measure.generation_counts(p, k) for k in range(400))
    assert np.allclose(total[0], measure.visits(p, "S").array, rtol=1e-10)
    with pytest.raises(InvalidArgument):
        measure.generation_counts(p, -1)
