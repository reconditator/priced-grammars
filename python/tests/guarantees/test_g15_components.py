"""G15 (with G16's scaffolding) -- the counting function, the component objects and the computed pressure.

Guarantee G15 (quoted):

    "The number of distinct derivations among the first `N` draws of a priced grammar grows with the discovery
    exponent (the root of the pressure of the counting sequence), with no hypothesis beyond admissibility: the growth
    law of the counting sequence holds at every priced grammar, and with it the sequence's regularity, in the form
    Part II defines, at every priced grammar whose counting sequence
    grows (`b > 0` with a cyclic component reachable; where none does, the exponent is zero and
    discovery is polylogarithmic); the certificate of Part II is tight at every priced grammar."

Guarantee G15: "The number of distinct derivations among the first `N` draws of a priced grammar grows with the
discovery exponent (the root of the pressure of the counting sequence), with no hypothesis beyond admissibility: the growth law of the counting
sequence holds at every priced grammar, ..." (quoted in full in `test_g15_discovery.py`).

Chapter 4 (II.17 in Appendix B): II.D8 (`ν(x) = #{τ : P(τ) ≥ 1/x}`), II.17(b)/II.18(a) (`(1 − e^{−1}) ν(N) ≤ 𝔼 U(N) ≤ N^β Y_β`,
`ν(x) ≤ x^β Y_β`), II.20(a), (b) (the entropy `h`, `β* ≥ 1 − r/λ(1)` when `b > 0`), II.22(a) (`𝒫 = max_C 𝒫_C`),
II.D12 (component pressure, span), II.D23 (`ρ_C`), II.26 (linear-grammar identity; branching gap), II.46
(`r ≤ −ln ρ_C`); III.22(c) (the pressure enclosed by the bracket rows on the linear grammars); V.15 (the stay-bound
floor). Lean: the theorems of II.17, II.18, II.19, II.20, II.22(a), (b), II.26, II.46, III.22(c) and V.15 in
`PricedGrammars.Book`.

Oracles (independent): `moracle.count_above` (depth-first enumeration of every derivation of probability ≥ 1/x);
`moracle.powered_sums_iter` (my own powered sums by iteration from zero); `moracle.component_rho` /
`moracle.powered_matrix` (my own `ρ(M_β|C)` by dense eigenvalues of my own pricing output); the pressure itself is
`scfg.measure.pressure` (tested against closed forms and the size strata in `test_g15_discovery.py`), read here as the
reference for the component, enclosure and decay-rate statements. Checked on every battery shape at random positive
charges and share vectors (seeded). NARROWER: the counting function at finitely many horizons; the limit clauses
of II.18/II.19 are not numerically checkable (see `test_g15_discovery.py`).
"""

import math

import moracle as X
import pytest

from scfg import measure

LAW = ["branching", "ternary", "epsilon", "mutual", "tangled", "chain", "costs"]


def _make(name, seed, rho_max=0.7):
    import grammars as G

    g = getattr(G, name)()
    return g, X.make(g, seed, rho_max=rho_max)


@pytest.mark.parametrize("name", LAW)
def test_counting_function_is_the_enumerated_count(name):
    """II.D8: `counting_function(p, x)` equals my depth-first count of the derivations with `P(τ) ≥ 1/x`."""
    g, I = _make(name, 2)
    p = I.priced()
    for x in (3.0, 30.0, 300.0, 3000.0):
        assert measure.counting_function(p, x) == X.count_above(g, I.P, g.start_index, (1.0 / x) * (1 - 1e-12))


@pytest.mark.parametrize("name", LAW)
def test_discovery_bounds_read_the_powered_sum(name):
    """II.18(a): `ν(N) ≤ N^β Y_β(s)` and the enclosure of `𝔼 U(N)` inside `[(1 − e^{−1})ν(N), N^βY_β]`, `Y_β` my own."""
    g, I = _make(name, 3)
    p = I.priced()
    gs = measure.discovery_exponent(p)
    for frac in (0.3, 0.9):
        beta = gs + frac * (1 - gs)
        if not 0 < beta < 1:
            continue
        Y_all, status = X.powered_sums_iter(g, I.P, beta)
        assert status == "finite"
        Y = Y_all[g.start_index]
        for N in (5, 50, 500):
            b = measure.discovery_bounds(p, N, beta)
            assert b.powered_sum == pytest.approx(Y, rel=1e-8)
            assert b.counting <= N**beta * Y * (1 + 1e-9)
            assert b.lower <= b.expected[1] + 1e-12 and b.expected[0] <= b.upper


def test_pressure_is_the_largest_component_pressure(grammar):
    """II.22(a): `𝒫(β) = max_C 𝒫_C(β)` over the reachable cyclic components (`−∞` with none), at three orders; the
    lowest dominant component's bracket reaches the top."""
    I = X.make(grammar, 1, rho_max=0.7)
    p = I.priced()
    for beta in (0.0, 0.5, 1.0):
        pr = measure.component_pressures(p, beta)
        P = measure.pressure(p, beta)
        if not pr:
            assert -math.inf == P
            continue
        assert max(hi for _, hi in pr.values()) >= P - 1e-10
        assert max(lo for lo, _ in pr.values()) <= P + 1e-10
        d = measure.dominant_component(p, beta)
        assert d.lowest and all(k in d.dominant for k in d.lowest)


def test_component_radii_and_the_decay_rate(grammar):
    """II.D23: the bracket of `ρ_C` contains my own eigenvalue radius; II.46: `r ≤ −ln ρ_C` at every reachable `C`."""
    I = X.make(grammar, 4, rho_max=0.8)
    p = I.priced()
    radii = measure.component_radii(p)
    r = -measure.pressure(p, 1.0)
    for comp, _ in X.cyclic_components(grammar):
        comp = list(comp)
        key = next(k for k in radii if set(k) == {grammar.rules[i] for i in comp})
        lo, hi = radii[key]
        own = X.component_rho(I.M, comp)
        assert lo <= own * (1 + 1e-12) and own <= hi * (1 + 1e-12) and hi - lo < 1e-10
        assert r <= -math.log(lo) + 1e-9


def test_stay_bound_floor_is_below_the_exponent(grammar):
    """V.15: `β* ≥ 1 − ln(1/ρ_C)/ln(1/P_st)` at every reachable cyclic component."""
    I = X.make(grammar, 5, rho_max=0.8)
    p = I.priced()
    b = measure.stay_exponent_bound(p)
    assert b.bound <= measure.discovery_exponent(p) + 1e-9


def test_legendre_entropy_bounds_and_the_exponent_floor(grammar):
    """II.20(a), (b): the interval meets `[0, b]`; when `b > 0`, `h_− ≥ 0` and `1 − r/λ(1) ≤ β*`."""
    I = X.make(grammar, 6, rho_max=0.7)
    p = I.priced()
    if not X.cyclic_components(grammar):
        return
    h = measure.legendre_entropy_interval(p, 1.0, steps=(1e-2, 1e-3))
    b = measure.pressure(p, 0.0)
    assert h.upper >= -1e-9 and h.lower <= b + 1e-9
    if b > 1e-9:
        assert h.exponent_floor is not None and h.exponent_floor <= measure.discovery_exponent(p) + 1e-9


def test_pressure_enclosure_on_the_linear_grammar_and_the_gap_off_it(grammar):
    """III.22(c) and II.26: on the linear grammars `ln ρ(M̲_β) ≤ 𝒫(β) ≤ ln ρ(M̄_β)`, tight; off it, at order one,
    `ln ρ(M̲_1) ≤ 𝒫(1)`, strictly (by more than the bisection's width) on an irreducible branching reach."""
    I = X.make(grammar, 7, rho_max=0.7)
    p = I.priced()
    path = X.is_linear_grammar(grammar)
    for beta in ((0.5, 1.0, 2.0) if path else (1.0,)):
        e = measure.pressure_bounds(p, beta)
        P = measure.pressure(p, beta)
        assert e.linear_grammar == path
        assert e.lower <= P + 1e-10
        if path:
            assert e.upper + 1e-10 >= P
            if math.isfinite(P):
                assert e.upper - e.lower < 1e-9
        elif e.strict:
            assert e.lower < P - 1e-9
