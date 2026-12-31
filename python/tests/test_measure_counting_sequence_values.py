"""`scfg.measure.counting_sequence`: the counting function and the discovery bounds (II.17–II.19), the component
objects (II.D12, II.D23, II.22), the entropy `h` (II.20), the branching gap and the decay-rate bound (II.26, II.46),
the stay-bound floor (V.15) and the certified pressure enclosure (III.22(c)), each at its witness numbers."""

import math

import numpy as np
import pytest
from witnesses import W_II_20, W_II_22, W_II_18_prime, W_II_20_slope, W_III_22_b

import scfg
from scfg import measure
from scfg.errors import InvalidArgument, Refused

LN2 = math.log(2)


# ------------------------------------------------------------------------------- the counting function (II.19)
def test_counting_function_jumps_of_W_II_18_prime():
    """II.18(d)'s witness: `ν` jumps from `2^m − 1` to `2^{m+1} − 1` between `2·4^m − 1` and `2·4^m`."""
    p = W_II_18_prime.priced()
    for m in range(9):
        assert measure.counting_function(p, 2 * 4**m) == 2 ** (m + 1) - 1
        assert measure.counting_function(p, 2 * 4**m - 1) == 2**m - 1
    assert measure.counting_function(p, 0.5) == 0


def test_counting_function_on_a_finite_counting_sequence_counts_every_derivation():
    """On an acyclic reach `ν(x)` reaches `|Der(s)|` and stays there (II.19(a): the ratio tends to 0)."""
    g = scfg.Grammar.from_text('S -> A A | "s"\nA -> "a" | "b" | "c"')
    p = g.price()
    assert measure.counting_function(p, 1e6) == 10
    assert measure.counting_function(p, 1.0) == 0  # no derivation is certain


def test_counting_function_against_depth_first_enumeration():
    """`ν(x)` on two branching shapes, against a leftmost-node depth-first enumeration written here."""
    for text in ('S -> S S | "a" | "b"', 'S -> S S S | "a" | A\nA -> "x" A | "y"'):
        g = scfg.Grammar.from_text(text)
        p = g.price(charge=scfg.UnitCharge())
        P = p.probabilities.array
        kids = [[S for S in range(len(g.rules)) for _ in range(int(g.C_sparse[q, S]))] for q in range(len(P))]
        for x in (3.0, 40.0, 700.0):
            count, stack = 0, [(1.0, (g.start_index,))]
            while stack:
                pr, pending = stack.pop()
                if not pending:
                    count += 1
                    continue
                for q in np.flatnonzero(g.prod_rule == pending[0]):
                    if pr * P[q] >= 1 / x * (1 - 1e-12):
                        stack.append((pr * P[q], tuple(kids[q]) + pending[1:]))
            assert measure.counting_function(p, x) == count


def test_counting_function_refusals():
    p = W_II_18_prime.priced()
    with pytest.raises(InvalidArgument):
        measure.counting_function(p, -1)
    with pytest.raises(Refused):
        measure.counting_function(p, 1e40)


# -------------------------------------------------------------------------- the discovery bounds (II.18(a))
def test_discovery_bounds_order_and_enclosure():
    """`(1 − e^{−1}) ν(N) ≤ 𝔼 U(N) ≤ N^β Y_β(s)` at `β ∈ (β*, 1)`, `ν(x) ≤ x^β Y_β`, and the enclosure of II.17(a)
    inside the bounds, on W-II.18′ (`β* = 1/2`, `Y_β = (1/2)^β/(1 − 2·4^{−β})`)."""
    p = W_II_18_prime.priced()
    for beta in (0.55, 0.8):
        Y = 0.5**beta / (1 - 2 * 0.25**beta)
        for N in (10, 100, 1000):
            b = measure.discovery_bounds(p, N, beta)
            assert b.powered_sum == pytest.approx(Y, rel=1e-9)
            assert b.counting == measure.counting_function(p, N)
            assert b.counting <= b.counting_ceiling
            assert b.lower <= b.expected[1] and b.expected[0] <= b.upper
            assert b.expected[0] <= b.expected[1] <= N
            assert b.lower == pytest.approx((1 - math.exp(-1)) * b.counting, rel=1e-12)


def test_expected_distinct_exact_on_a_finite_counting_sequence():
    """II.17(a) on a finite `Der(s)`: the enclosure closes on `Σ_τ (1 − (1 − P(τ))^N)` (the horizon passes every mass)."""
    g = scfg.Grammar.from_text('S -> A A | "s"\nA -> "a" | "b"')
    p = g.price(charge=scfg.UnitCharge())
    P_s = p.probabilities[("S", 1)]
    P_aa = p.probabilities[("S", 0)] * 0.25
    exact = (1 - (1 - P_s) ** 7) + 4 * (1 - (1 - P_aa) ** 7)
    lo, hi = measure.discovery_bounds(p, 7, 0.5).expected
    assert lo <= exact <= hi and hi - lo < 1e-12


def test_discovery_bounds_refused_at_or_below_the_exponent():
    p = W_II_18_prime.priced()
    with pytest.raises(Refused):
        measure.discovery_bounds(p, 100, 0.4)
    with pytest.raises(InvalidArgument):
        measure.discovery_bounds(p, 100, 1.0)


# ------------------------------------------------------------------------- component objects (II.D12, II.D23)
def test_component_radii_and_pressures_of_W_II_22():
    """W-II.22: `ρ_A = ρ_B = τ` (two stays at `τ/2`), `𝒫_A = ln 2 + β ln(τ/2)`, `𝒫_B = 𝒫_A/2`; spans `1` and `2`."""
    tau = W_II_22.TAU
    p = W_II_22.priced()
    radii = measure.component_radii(p)
    for key in (("A",), ("B",)):
        lo, hi = radii[key]
        assert lo <= tau <= hi and hi - lo < 1e-12
    for beta in (0.2, 0.5, 0.9):
        pr = measure.component_pressures(p, beta)
        a = LN2 + beta * math.log(tau / 2)
        assert pr[("A",)][0] <= a + 1e-11 and a - 1e-11 <= pr[("A",)][1]
        assert pr[("B",)][0] <= a / 2 + 1e-11 and a / 2 - 1e-11 <= pr[("B",)][1]
    assert measure.component_spans(p) == {("A",): 1, ("B",): 2}
    assert measure.occupied_residues(p, "B") == (2, frozenset({0}))
    assert measure.occupied_residues(p, "A") == (1, frozenset({0}))


def test_dominant_component_switches_at_the_corner_of_W_II_22():
    """Below `β* = 1/2` the dominant component is `A` (`𝒫_A > 0`), above it `B` (`𝒫_B = 𝒫_A/2 > 𝒫_A`)."""
    p = W_II_22.priced()
    assert measure.dominant_component(p, 0.3).lowest == (("A",),)
    assert measure.dominant_component(p, 0.8).lowest == (("B",),)
    d = measure.dominant_component(p, 0.3)
    assert d.pressure[0] <= LN2 + 0.3 * math.log(0.25) <= d.pressure[1] + 1e-12


def test_dominant_lists_the_lowest_below_an_upper_component():
    """II.D12: a component above a dominant one has the same pressure (its size strata contain the lower one's); the
    lowest dominant component is the one below."""
    g = scfg.Grammar.from_text('S -> "x" S | A\nA -> "a" A | "b" A | "c" A | "e"')
    p = g.import_probabilities({"S": [0.5, 0.5], "A": [0.2, 0.2, 0.2, 0.4]}, charge=scfg.UnitCharge())
    d = measure.dominant_component(p, 0.1)
    assert set(d.dominant) == {("S",), ("A",)} and d.lowest == (("A",),)


def test_span_of_a_branching_component_counts_hanging_subtrees():
    """`S → ⟨S⟩⟨S⟩ | a`: returns graft a complete subtree of odd size, so every return has even size: span 2."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    assert measure.component_spans(g) == {("S",): 2}
    assert measure.occupied_residues(g, "S") == (2, frozenset({1}))
    g = scfg.Grammar.from_text('S -> S S | "a" | "b" "c" T\nT -> "t"')
    assert measure.component_spans(g) == {("S",): 1}


def test_occupied_residues_refuses_an_acyclic_rule():
    g = scfg.Grammar.from_text('S -> "a" S | T\nT -> "t"')
    with pytest.raises(Refused):
        measure.occupied_residues(g, "T")


# --------------------------------------------------------------------------------------- the entropy h
def test_legendre_entropy_of_W_II_20_is_zero_at_one():
    """W-II.20: `𝒫` affine near 1 with intercept 0, so `h(1) = 0` although `b = ln 2 > 0`."""
    p = W_II_20.priced()
    h = measure.legendre_entropy_interval(p)
    assert h.lower <= 0 <= h.upper and h.upper - h.lower < 1e-9
    assert measure.pressure(p, 0) == pytest.approx(LN2, abs=1e-11)
    assert h.exponent_floor is not None and h.exponent_floor <= measure.discovery_exponent(p)


def test_legendre_entropy_slope_witness_at_three():
    """II.20(a): one linear rule at `(0.6, 0.3; 0.1)`: `h(3) ≈ 0.349` below `𝒫(1) − b_∞ ≈ 0.405`."""
    p = W_II_20_slope.priced()
    h = measure.legendre_entropy_interval(p, 3.0)
    assert abs(h.lower - 0.349) < 1e-3 and abs(h.upper - 0.349) < 1e-3
    gap = measure.pressure(p, 1.0) - math.log(0.6)
    assert abs(gap - 0.405) < 1e-3 and h.upper < gap


def test_legendre_entropy_one_sided_at_the_corner_of_W_II_22():
    """At `β*` of W-II.22: `−β*𝒫′_−(β*) = ln 2` and `−β*𝒫′_+(β*) = (ln 2)/2`, both inside the interval."""
    beta_star = LN2 / math.log(2 / W_II_22.TAU)
    h = measure.legendre_entropy_interval(W_II_22.priced(), beta_star)
    assert h.lower <= LN2 / 2 and h.upper >= LN2
    assert h.lower == pytest.approx(LN2 / 2, abs=1e-6) and h.upper == pytest.approx(LN2, abs=1e-6)


def test_legendre_entropy_exponent_floor_on_W_II_18_prime():
    """II.20(b) on a linear `𝒫(β) = ln 2 − β ln 4`: `h = ln 2`, `λ(1) = ln 4`, `r = ln 2`, floor `1/2 = β*`."""
    h = measure.legendre_entropy_interval(W_II_18_prime.priced())
    assert h.lower <= LN2 <= h.upper
    assert h.exponent_floor == pytest.approx(0.5, abs=1e-9)
    assert h.exponent_floor <= 0.5


# ------------------------------------------------------------------- the stay-bound floor and the enclosure
def test_stay_exponent_bound_on_W_II_18_prime():
    """V.15: `P_st = 1/4`, `ρ = 1/2`: `1 − ln 2/ln 4 = 1/2 = β*` (sharp on this witness)."""
    b = measure.stay_exponent_bound(W_II_18_prime.priced())
    assert b.stay_bound[("A",)] == pytest.approx(0.25, rel=1e-12)
    assert b.bound == pytest.approx(0.5, abs=1e-12) and b.bound <= 0.5


def test_pressure_bounds_linear_grammar_encloses():
    """III.22(c) on the linear grammars: `ln ρ(M̲_β) ≤ 𝒫(β) ≤ ln ρ(M̄_β)`, tight; `r` enclosed at `β = 1`."""
    p = W_II_18_prime.priced()
    for beta in (0.3, 1.0, 2.0):
        e = measure.pressure_bounds(p, beta)
        exact = math.log(2 * 0.25**beta)
        assert e.linear_grammar and e.lower <= exact <= e.upper and e.upper - e.lower < 1e-12
    lo, hi = measure.pressure_bounds(p, 1.0).decay_rate
    assert lo <= math.log(2) <= hi


def test_pressure_bounds_gap_of_W_III_22_b_takes_both_signs():
    """W-III.22(b): `𝒫(1) − ln ρ(M_1) ≈ +0.151`, `𝒫(2) − ln ρ(M_2) ≈ −0.162`; off the linear grammars only order one
    is bounded (from below), and other orders are refused."""
    p = W_III_22_b.priced()
    for beta, gap in ((1.0, 0.151), (2.0, -0.162)):
        rho = max(hi for _, hi in measure.component_radii(p, beta).values())
        assert abs(measure.pressure(p, beta) - math.log(rho) - gap) < 1e-3
    e = measure.pressure_bounds(p, 1.0)
    assert not e.linear_grammar and e.upper is None and not e.strict
    assert e.lower <= measure.pressure(p, 1.0)
    with pytest.raises(Refused):
        measure.pressure_bounds(p, 2.0)


def test_pressure_bounds_branching_gap_is_strict():
    """II.26(b): W-II.23's `A → ⟨A⟩⟨A⟩ | ε` is irreducible and branching: `𝒫(1) > ln ρ(M)` strictly."""
    p = scfg.Grammar.from_text('A -> A A | ""').price(charge=scfg.UnitCharge())
    e = measure.pressure_bounds(p, 1.0)
    assert e.strict and e.lower < measure.pressure(p, 1.0) - 1e-3
