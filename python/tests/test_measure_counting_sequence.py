"""The pressure of the counting sequence, the discovery exponent and the divergence criterion (G15, G16, G73)."""

import math

import numpy as np
import pytest
from measure_oracle import size_stratum_sums
from scipy.optimize import brentq

import scfg
from grammars import BATTERY, branching, chain, costs, mutual, ternary
from scfg import measure


def growth_rate(S, lo, hi):
    """The slope `a` of `ln S_n ≈ a n + b ln n + c`, fitted on the occupied sizes in `[lo, hi]`."""
    n = np.arange(len(S))
    keep = (n >= lo) & (n <= hi) & (S > 0)
    A = np.column_stack([n[keep], np.log(n[keep]), np.ones(keep.sum())])
    return float(np.linalg.lstsq(A, np.log(S[keep]), rcond=None)[0][0])


@pytest.mark.parametrize("make", BATTERY)
def test_pressure_is_the_growth_rate_of_the_size_strata(make):
    """II.D8, II.22(b): n^{-1} ln S_n(β) → 𝒫(β), read off the size stratum recursion up to size 400."""
    p = make().price()
    reach_cyclic = any(c.cyclic for c in p.grammar.condensation)
    for beta in (0.0, 0.5, 1.0):
        P = measure.pressure(p, beta)
        if not reach_cyclic:
            assert -math.inf == P
            continue
        S = size_stratum_sums(p, beta, 400)
        assert pytest.approx(growth_rate(S, 200, 400), abs=2e-3) == P


@pytest.mark.parametrize("make", BATTERY)
def test_discovery_exponent_is_the_root_of_the_pressure(make):
    """II.15(d): β* is the root of 𝒫 when the counting sequence grows, else 0; G16: β* ≥ max_C β_C."""
    p = make().price()
    gamma_star = measure.discovery_exponent(p)
    criterion = measure.divergence_criterion(p)
    assert 0 <= criterion.bound <= gamma_star + 1e-9
    if measure.pressure(p, 0) > 1e-9:
        assert 0 < gamma_star < 1
        assert measure.pressure(p, gamma_star) == pytest.approx(0, abs=1e-8)
        assert measure.pressure(p, gamma_star - 0.01) > 0 > measure.pressure(p, gamma_star + 0.01)
    else:
        assert gamma_star == 0


def test_linear_closed_form_and_linear_grammar_equality():
    """II.23(d), II.26(a); II.21(a): one linear rule that references only itself, 𝒫(β) = ln Σ π_j^β."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S [cost=1] | "c"')
    p = g.price()
    pi = p.probabilities.row("S")[:2]
    for beta in (0.0, 0.3, 1.0, 2.0):
        assert measure.pressure(p, beta) == pytest.approx(math.log(np.sum(pi**beta)), abs=1e-10)
    root = brentq(lambda b: np.sum(pi**b) - 1, 0, 1, xtol=1e-14)
    assert measure.discovery_exponent(p) == pytest.approx(root, abs=1e-10)
    assert measure.divergence_criterion(p).bound == pytest.approx(root, abs=1e-10)
    assert -measure.pressure(p, 1) == pytest.approx(-math.log(measure.powered_matrix(p, 1)[0, 0]))


def test_linear_grammar_across_two_rules():
    g = scfg.Grammar.from_text('A -> "a" B | "c" B | "x"\nB -> "b" A | "y"')
    p = g.price()
    assert measure.discovery_exponent(p) == pytest.approx(
        measure.divergence_criterion(p).bound, abs=1e-10
    )


def test_branching_closed_form():
    """II.21(b): S → S S S | a | b: 𝒫(β) = ln F_β′(y_β), y_β the positive root of yF_β′ = F_β."""
    p = ternary().price()
    pi = p.probabilities.row("S")
    for beta in (0.0, 0.5, 1.0, 1.7):
        a, b = pi[0] ** beta, pi[1] ** beta + pi[2] ** beta
        tau = (b / (2 * a)) ** (1 / 3)
        assert measure.pressure(p, beta) == pytest.approx(math.log(3 * a * tau**2), abs=1e-10)


def test_witness_W_II_23_branching_criterion_is_strict():
    """A → ⟨A⟩⟨A⟩ | ε at the unit charge: β_A ≈ 0.419 < β* = ln 4 / ln(1/(p(1−p))) ≈ 0.742."""
    p = scfg.Grammar.from_text("A -> A A | ε").price(charge=scfg.UnitCharge())
    q = (3 - math.sqrt(5)) / 4
    assert p.probability("A", 0) == pytest.approx(q)
    assert measure.divergence_criterion(p).bound == pytest.approx(math.log(2) / math.log(1 / q), abs=1e-10)
    gamma_star = math.log(4) / math.log(1 / (q * (1 - q)))
    assert measure.discovery_exponent(p) == pytest.approx(gamma_star, abs=1e-10)
    assert measure.pressure(p, 0) == pytest.approx(math.log(2), abs=1e-10)


def corner_grammar(tau):
    """W-II.22: S → A | B, A → a1 A | a2 A | e, B → b1 B T | b2 B T | f, T → t, stays at τ/2."""
    g = scfg.Grammar.from_text('''
        S -> A | B
        A -> "a1" A | "a2" A | "e"
        B -> "b1" B T | "b2" B T | "f"
        T -> "t"
    ''')
    row = [tau / 2, tau / 2, 1 - tau]
    return g.import_probabilities({"S": [0.5, 0.5], "A": row, "B": row, "T": [1.0]})


def test_witness_W_II_22_corner():
    tau = 0.3
    p = corner_grammar(tau)
    gamma_star = math.log(2) / math.log(2 / tau)
    assert measure.discovery_exponent(p) == pytest.approx(gamma_star, abs=1e-10)
    for beta in (0.1, 0.5, 0.9):
        P_A = math.log(2) + beta * math.log(tau / 2)
        assert measure.pressure(p, beta) == pytest.approx(max(P_A, P_A / 2), abs=1e-9)


def test_witness_W_II_18_exponent_one_half():
    g = scfg.Grammar.from_text('''
        S -> A | B
        A -> "a1" A | "a2" A | "e"
        B -> "b1" B | "b2" B | "b3" B | "b4" B | "f"
    ''')
    p = g.import_probabilities({"S": [0.5, 0.5], "A": [0.25, 0.25, 0.5],
                                "B": [1 / 16] * 4 + [0.75]})
    assert measure.discovery_exponent(p) == pytest.approx(0.5, abs=1e-10)


def test_witness_W_II_20_affine_pressure():
    """𝒫(β) = max(β ln θ_γ, ln 2 + β ln(m^wit_{γ′}/2)) with a rigid A and a two-stay B."""
    g = scfg.Grammar.from_text('''
        S -> A | B
        A -> A | ε
        B -> "b1" B | "b2" B | "e1" | "e2" | "e3"
    ''')
    tA, tB = 0.6, 0.4
    p = g.import_probabilities({"S": [0.5, 0.5], "A": [tA, 1 - tA],
                                "B": [tB / 2, tB / 2] + [(1 - tB) / 3] * 3})
    for beta in (0.0, 0.5, 1.0, 1.5):
        expected = max(beta * math.log(tA), math.log(2) + beta * math.log(tB / 2))
        assert measure.pressure(p, beta) == pytest.approx(expected, abs=1e-9)


@pytest.mark.parametrize("text", ['S -> "a" S | "b"', 'A -> "a" B | "x"\nB -> "b" A | "y"',
                                  'S -> "s" S | T\nT -> "t" T | "d"'])
def test_rigid_reach_has_exponent_zero(text):
    """II.16(b): every reachable cyclic component rigid: b = 0 and β* = 0."""
    p = scfg.Grammar.from_text(text).price()
    assert measure.discovery_exponent(p) == 0.0
    assert measure.pressure(p, 0) == pytest.approx(0, abs=1e-9)


def test_acyclic_reach_has_exponent_zero_and_pressure_minus_infinity():
    p = scfg.Grammar.from_text('S -> A B | "c"\nA -> "x" | "y"\nB -> "z"').price()
    assert measure.discovery_exponent(p) == 0.0
    assert measure.pressure(p, 0.5) == -math.inf
    assert measure.divergence_criterion(p).bound == 0.0


@pytest.mark.parametrize("make", [branching, mutual, chain, costs])
def test_graded_pressure(make):
    """G73, II.35(b), (c): between 𝒫/C_B and 𝒫/c_B with its sign; constant B gives 𝒫/B; same β*."""
    p = make().price()
    B = p.charge.array  # the step charge as the grading
    gamma_star = measure.discovery_exponent(p)
    for beta in (0.0, 0.5, gamma_star + 0.05, 1.0):
        P = measure.pressure(p, beta)
        PB = measure.pressure(p, beta, grading=scfg.StepCharge())
        lo, hi = sorted((P / B.max(), P / B.min()))
        assert lo - 1e-9 <= PB <= hi + 1e-9
        assert np.sign(round(PB, 9)) == np.sign(round(P, 9))
        assert measure.pressure(p, beta, grading=np.full(len(B), 2.0)) == pytest.approx(P / 2, abs=1e-9)
    assert measure.pressure(p, gamma_star - 0.02, grading=scfg.StepCharge()) > 0
    assert measure.pressure(p, gamma_star + 0.02, grading=scfg.StepCharge()) < 0


def test_graded_pressure_closed_form():
    """One linear rule graded by a charge: 𝒫_{γ′}(β) is the root z of Σ_stays π_j^β e^{−z B_j} = 1."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S [cost=2] | "c"')
    p = g.price()
    pi, B = p.probabilities.row("S")[:2], p.charge.array[:2]
    for beta in (0.2, 0.8):
        root = brentq(lambda z: np.sum(pi**beta * np.exp(-z * B)) - 1, -20, 20, xtol=1e-14)
        assert measure.pressure(p, beta, grading=scfg.StepCharge()) == pytest.approx(root, abs=1e-10)


# -- rigid components: abscissa of convergence and pressure at order 0 are exactly 0
@pytest.mark.parametrize("text", ['S -> "a" S | "b"', 'S -> "a" S | T\nT -> "x" | "y" [cost=2]'])
def test_rigid_pressure_and_abscissa_are_exactly_zero(text):
    g = scfg.Grammar.from_text(text)
    p = g.price()
    assert measure.pressure(p, 0) == 0.0
    assert measure.pressure(p, 0, grading=scfg.StepCharge()) == 0.0
    assert measure.discovery_exponent(p) == 0.0
    law = measure.max_entropy(g, 2.5 if "T" in text else 3.0)
    assert law.abscissa == 0.0


# -- the grading parameter is `grading`
def test_pressure_takes_grading_not_charge():
    p = scfg.Grammar.from_text('S -> S S | "a"').price()
    assert measure.pressure(p, 0.5, grading="node") == measure.pressure(p, 0.5)
    assert measure.pressure(p, 0.5, grading=None) == measure.pressure(p, 0.5, grading=scfg.StepCharge())
    with pytest.raises(TypeError):
        measure.pressure(p, 0.5, charge="node")
    assert "grading" in measure.__doc__ and "charge=None" in measure.__doc__
