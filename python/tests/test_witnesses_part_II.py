"""Chapters 4 and 9: the witness grammars and the clauses no other test reproduces, each at its statement's numbers.

W-II.4 (II.4 witness), II.41(c)'s pricing numbers, W-II.18′ (II.18(d) witness), W-II.20's pressure formula
(II.20 witness), II.20(c)′ pointwise and II.20(c) complement (II.20(c) witnesses), II.38(e)'s margin witness, II.40(c) and
(d), II.42(d)'s mean-matrix radii, and II.46 (the decay rate below every component radius). Clauses reproduced
elsewhere are not repeated here (see `test_measure_counting_sequence_values.py`, `test_measure_visitation_laws.py`,
`test_measure_siblings.py`, `guarantees/test_g83_escort.py`). Every law enters by `price` or by the chart
(`import_probabilities`); nothing edits a row.
"""

import functools
import itertools
import math

import numpy as np
import pytest
from witnesses import (
    W_II_4,
    W_II_20,
    W_II_22,
    W_II_18_prime,
    W_II_20_c,
    W_II_20_c_rigid,
    W_II_38_e_margin,
    W_II_40_c,
    W_II_40_d,
    W_II_41_c,
    W_II_42_d,
    W_III_22_b,
)

import scfg
from scfg import measure
from scfg.moves import escort_certificate

LN2 = math.log(2)


# ------------------------------------------------------------------------------------------------- W-II.4
def _fringe_totals(p, cap=90):
    """Over every derivation to `cap` nodes (tail mass below `cap²·2^{−cap}`): 𝔼 Σ_u χ(τ_u) for χ = |σ|·[|σ| ≥ 2],
    for χ = [|σ| ≥ 2], for χ = |σ| (every node), and 𝔼|τ|."""
    restricted = count = every = size = 0.0
    for d in scfg.enumerate(p, count=cap):
        w = measure.derivation_probability(p, d)
        sub = [u.size for u in d.nodes()]
        restricted += w * sum(n for n in sub if n >= 2)
        count += w * sum(1 for n in sub if n >= 2)
        every += w * sum(sub)
        size += w * d.size
    return restricted, count, every, size


def test_W_II_4_the_node_set_must_be_chosen_by_ancestry():
    """II.4, witness: output `(1/2, 1/2)`, `Γ̄ = 2`; over the S-nodes whose subtree has at least two applications the
    expected total subtree size is `3`, against expected count `1` × expected size `2` = `2`. The fringe decomposition
    itself (II.4) holds: `v_s(S)·χ̄(S)` is `2·3/2 = 3` for the restricted χ and `2·2 = 4` for χ = size."""
    p = W_II_4.priced()
    assert p.probability("S", 0) == pytest.approx(0.5, abs=1e-12)
    assert p.probability("S", 1) == pytest.approx(0.5, abs=1e-12)
    assert p.solved_charge["S"] == pytest.approx(2.0, abs=1e-12)
    restricted, count, every, size = _fringe_totals(p)
    assert restricted == pytest.approx(3.0, abs=1e-12)
    assert count == pytest.approx(1.0, abs=1e-12)
    assert size == pytest.approx(2.0, abs=1e-12)
    assert abs(restricted - count * size) == pytest.approx(1.0, abs=1e-12)        # 3 ≠ 1 · 2
    v = measure.visits(p)["S"]
    assert v == pytest.approx(2.0, abs=1e-12)
    chi_bar = sum(measure.derivation_probability(p, d) * d.size for d in scfg.enumerate(p, count=90) if d.size >= 2)
    assert restricted == pytest.approx(v * chi_bar, abs=1e-12)                     # II.4 at the restricted χ
    assert every == pytest.approx(v * size, abs=1e-12) and every == pytest.approx(4.0, abs=1e-12)


# --------------------------------------------------------------------------------------------- II.41(c)
def test_II_41_c_pricing_numbers():
    """II.41(c), witness: `Γ̄(A) = 1`, `Γ̄(s) = 4/3`, the row of `s` is `(2/3, 1/3)`, `v_s = (1, 1/3)`,
    `𝔼|τ| = 4/3` (the pointed and uniform-node laws are in `test_measure_visitation_laws.py`)."""
    p = W_II_41_c.priced()
    assert p.solved_charge["A"] == pytest.approx(1.0, abs=1e-12)
    assert p.solved_charge["s"] == pytest.approx(4 / 3, abs=1e-12)
    assert p.probability("s", 0) == pytest.approx(2 / 3, abs=1e-12)
    assert p.probability("s", 1) == pytest.approx(1 / 3, abs=1e-12)
    v = measure.visits(p)
    assert v["s"] == pytest.approx(1.0, abs=1e-12) and v["A"] == pytest.approx(1 / 3, abs=1e-12)
    assert p.expected_size() == pytest.approx(4 / 3, abs=1e-12)


# ------------------------------------------------------------------------------------------------ W-II.18′
def test_W_II_18_prime_pricing_counting_sequence_and_exponent():
    """II.18(d), witness: admissible at the unit charge; outputs `(1/4, 1/4, 1/2)`, `Γ̄ = 2`, `b = ln 2 > 0`, a cyclic
    component reachable, `β* = 1/2`; a derivation with `j` stays has probability `½·4^{−j}` and there are `2^j`."""
    p = W_II_18_prime.priced()
    for i, want in enumerate((0.25, 0.25, 0.5)):
        assert p.probability("A", i) == pytest.approx(want, abs=1e-12)
    assert p.solved_charge["A"] == pytest.approx(2.0, abs=1e-12)
    assert measure.pressure(p, 0) == pytest.approx(LN2, abs=1e-10)
    assert measure.discovery_exponent(p) == pytest.approx(0.5, abs=1e-9)
    by_stays = {}
    for d in scfg.enumerate(p, count=2**6 - 1):
        j = d.size - 1
        by_stays.setdefault(j, []).append(measure.derivation_probability(p, d))
    for j, probs in by_stays.items():
        assert len(probs) == 2**j and np.allclose(probs, 0.5 * 4.0**-j, rtol=1e-12)


def test_W_II_18_prime_ratio_has_no_limit_on_a_seeded_run():
    """II.18(d), witness, on one seeded run (an illustration of the a.s. clause, which no finite run proves): across
    every jump of `ν` at `N = 2·4^m` the ratio `U(N)/ν(N)` falls by a factor near two (`U` grows by at most one per
    draw while `ν` goes from `2^m − 1` to `2^{m+1} − 1`), and it stays above a positive floor between jumps, so it
    cannot settle at a positive limit, and the floor rules out a zero limit."""
    p = W_II_18_prime.priced()
    M = 6
    draws = p.sample(2 * 4**M, seed=11)
    seen, distinct = set(), []
    for d in draws:
        seen.add(d.text)
        distinct.append(len(seen))
    for m in range(2, M + 1):
        n = 2 * 4**m
        before = distinct[n - 2] / measure.counting_function(p, n - 1)
        after = distinct[n - 1] / measure.counting_function(p, n)
        assert distinct[n - 1] - distinct[n - 2] <= 1
        assert measure.counting_function(p, n - 1) == 2**m - 1 and measure.counting_function(p, n) == 2 ** (m + 1) - 1
        assert after <= before * (2**m) / (2 ** (m + 1) - 1) + 1e-12        # ≈ before / 2
        assert after >= 0.5                                                  # the floor `U ≥ c·ν`, here c = 1/2


# ------------------------------------------------------------------------------------------------- W-II.20
@pytest.mark.parametrize("theta", [(0.6, 0.4), (0.8, 0.3)])
def test_W_II_20_pressure_is_the_maximum_of_two_lines(theta):
    """II.20, witness: `𝒫(β) = max(β ln θ_A, ln 2 + β ln(θ_B/2))` at every order, `b = ln 2`, `𝒫` affine (`β ln θ_A`)
    near `1` (`h(1) = 0` is in `test_measure_counting_sequence_values.py`)."""
    ta, tb = theta
    p = W_II_20.priced(ta, tb)
    for beta in (0.0, 0.3, 0.7, 0.95, 1.0, 1.05, 2.0, 3.5):
        want = max(beta * math.log(ta), LN2 + beta * math.log(tb / 2))
        assert measure.pressure(p, beta) == pytest.approx(want, abs=1e-9)
    assert measure.pressure(p, 0) == pytest.approx(LN2, abs=1e-10)
    for beta in (0.9, 1.0, 1.1):
        assert measure.pressure(p, beta) == pytest.approx(beta * math.log(ta), abs=1e-9)


# ---------------------------------------------------------------------------------------------- II.20(c), II.20(c)′, II.20(c)′
def _root(a, delta):
    """`β*`: the root in `(0, 1)` of `a^γ + δ^γ = 1` (bisection, my own)."""
    lo, hi = 1e-15, 1.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if a**mid + delta**mid > 1:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


@functools.cache
def _readings(eps):
    """`(r, h at order one, β*)` at the row of `ε`, read once per `ε`."""
    p = W_II_20_c.priced(eps)
    return -measure.pressure(p, 1.0), measure.legendre_entropy_interval(p, 1.0), measure.discovery_exponent(p)


@pytest.mark.parametrize("eps", W_II_20_c.EPSILONS)
def test_W_II_20_c_pointwise(eps):
    """II.20(c), pointwise witness: at the row `(a, δ, ε)`, `δ = e^{−1/ε²}`: `𝒫(β) = ln(a^β + δ^β)`,
    `r = −ln(1 − ε)`, `h_− = H((a, δ)/(1 − ε)) > 0` (enclosed), `b = ln 2`, `√a + √δ < 1` and `β* ≤ 1/2`."""
    a, delta, _ = W_II_20_c.row(eps)
    p = W_II_20_c.priced(eps)
    assert p.probability("A", 1) == pytest.approx(delta, rel=1e-9)
    for beta in (0.25, 0.5, 1.0, 2.0):
        assert measure.pressure(p, beta) == pytest.approx(math.log(a**beta + delta**beta), abs=1e-9)
    assert -measure.pressure(p, 1.0) == pytest.approx(-math.log(1 - eps), abs=1e-9)
    assert measure.pressure(p, 0) == pytest.approx(LN2, abs=1e-10)
    x, y = a / (1 - eps), delta / (1 - eps)
    h_minus = -x * math.log(x) - y * math.log(y)
    _, h, beta_star = _readings(eps)
    assert h_minus > 0 and h.lower <= h_minus * (1 + 1e-6) and h_minus * (1 - 1e-6) <= h.upper
    assert h.lower > 0                                            # the enclosure separates h_− from zero
    assert math.sqrt(a) + math.sqrt(delta) < 1
    assert beta_star <= 0.5 and beta_star == pytest.approx(_root(a, delta), abs=1e-9)


def test_W_II_20_c_family_tends_to_zero():
    """II.20(c), pointwise witness, along `ε ↓ 0`: `r_k`, `h_{−,k}` and `β*_k` decrease strictly towards `0`
    (`β*` at `ε = 0.2` below `0.14`), each `h_{−,k} > 0`: a pointwise positive entropy `h` does not force linear discovery."""
    rows = [_readings(e) for e in W_II_20_c.EPSILONS]
    rs = [r for r, _, _ in rows]
    hs = [h.upper for _, h, _ in rows]
    bs = [b for _, _, b in rows]
    assert all(r1 > r2 > 0 for r1, r2 in itertools.pairwise(rs))
    assert all(h1 > h2 for h1, h2 in itertools.pairwise(hs)) and all(h.lower > 0 for _, h, _ in rows)
    assert all(b1 > b2 > 0 for b1, b2 in itertools.pairwise(bs)) and bs[-1] < 0.14
    assert hs[-1] < 1e-9


@pytest.mark.parametrize("k", [2, 5, 1000])
def test_W_II_20_c_rigid_complement(k):
    """II.20(c), complement witness: on the rigid `A → ⟨A⟩ | ε` with stay output `1 − 1/k` (alternately at the unit
    and the step charge), `𝒫(β) = β ln P(stay)`, `r_k = −ln(1 − 1/k) → 0`, `h_{−,k} = 0`, `β*_k = 0`, `b = 0`."""
    stay = 1 - 1 / k
    p = W_II_20_c_rigid.priced(stay, charge=scfg.UnitCharge() if k % 2 else None)
    assert p.probability("A", 0) == pytest.approx(stay, rel=1e-12)
    for beta in (0.5, 1.0, 2.0):
        assert measure.pressure(p, beta) == pytest.approx(beta * math.log(stay), abs=1e-9)
    assert -measure.pressure(p, 1.0) == pytest.approx(-math.log(stay), abs=1e-9)
    assert measure.pressure(p, 0) == 0.0
    h = measure.legendre_entropy_interval(p, 1.0)
    assert h.lower <= 0 <= h.upper and h.upper - h.lower < 1e-9
    assert measure.discovery_exponent(p) == 0.0


# --------------------------------------------------------------------------------------- II.38(e) margin
def test_II_38_e_margin_cannot_be_dropped():
    """II.38(e), witness margin: at `P = ((2 − √3)/4, (2 + √3)/4)`, `β* = 1/2`; at `β = 1/2` the plain supersolution
    `b = Y_{1/2} = 1/(2√P(stay))` has `T_{P^{1/2}}(b) = b` (margin one), the escort row there is `(1/2, 1/2)` (critical:
    mean `2·1/2 = 1`), and it is refused: by the escort, by the margin certificate and by the chart at the unit charge.
    Above `β*` the certificate exists and the escort's stay rises towards `1/2`."""
    p = W_II_38_e_margin.priced()
    stay, ex = W_II_38_e_margin.STAY, W_II_38_e_margin.EXIT
    assert p.probability("A", 0) == pytest.approx(stay, rel=1e-12)
    assert stay * ex == pytest.approx(1 / 16, rel=1e-12)
    assert measure.discovery_exponent(p) == pytest.approx(0.5, abs=1e-9)
    b = 1 / (2 * math.sqrt(stay))
    T = math.sqrt(stay) * b**2 + math.sqrt(ex)
    assert pytest.approx(b, rel=1e-12) == T                                   # a plain supersolution, x = 1
    escort_stay = math.sqrt(stay) * b**2 / b                                  # Q_β(stay) = P^β Y² / Y
    assert escort_stay == pytest.approx(0.5, rel=1e-12) and 2 * escort_stay == pytest.approx(1.0, rel=1e-12)
    with pytest.raises(scfg.Refused):
        p.escort(0.5)
    with pytest.raises(scfg.Refused):
        escort_certificate(p, 0.5)
    with pytest.raises(scfg.Refused):
        p.grammar.import_probabilities({"A": [0.5, 0.5]}, charge=scfg.UnitCharge())
    stays = []
    for beta in (0.6, 0.52, 0.505):
        c = escort_certificate(p, beta)
        assert c.x > 1 and c.check_slack >= 0
        stays.append(p.escort(beta).probability("A", 0))
    assert stays[0] < stays[1] < stays[2] < 0.5


# ------------------------------------------------------------------------------------------- II.40(c), (d)
def test_II_40_c_a_mixture_of_two_pricings_can_be_a_pricing():
    """II.40(c), witness: on `s → a | a′` the rows `(1/5, 4/5)`, `(4/5, 1/5)` are the pricings of the shares
    `(2/5, 8/5)`, `(8/5, 2/5)` at the unit charge (each the only share vector there, and at the step charge too); their
    mixture at `λ = 1/2` is `(1/2, 1/2)`, the equal-share pricing at the unit charge, derivation by derivation."""
    P = W_II_40_c.priced(W_II_40_c.ROW_P)
    Q = W_II_40_c.priced(W_II_40_c.ROW_Q)
    assert np.allclose(P.shares.array, [2 / 5, 8 / 5], atol=1e-12)
    assert np.allclose(Q.shares.array, [8 / 5, 2 / 5], atol=1e-12)
    for pr, row in ((P, W_II_40_c.ROW_P), (Q, W_II_40_c.ROW_Q)):
        again = W_II_40_c.grammar().price(charge=scfg.UnitCharge(), shares={"s": list(pr.shares.array)})
        assert np.allclose([again.probability("s", i) for i in range(2)], row, atol=1e-12)
        stepped = W_II_40_c.priced(row, charge=scfg.StepCharge())
        assert np.allclose([stepped.probability("s", i) for i in range(2)], row, atol=1e-12)
    E = W_II_40_c.grammar().price(charge=scfg.UnitCharge())
    for d in scfg.enumerate(E, count=2):
        mix = 0.5 * measure.derivation_probability(P, d) + 0.5 * measure.derivation_probability(Q, d)
        assert mix == pytest.approx(measure.derivation_probability(E, d), abs=1e-12) and mix == pytest.approx(0.5)


def test_II_40_d_the_one_rule_stay_mixture_is_no_grammar():
    """II.40(d), witness: on `s → ⟨s⟩ | ε` (no production with two references) every pricing has `P(τ_1)² = P(τ_0)P(τ_2)`,
    while the mixture has `mix(τ_0)mix(τ_2) − mix(τ_1)² = λ(1 − λ)(1 − q_P)(1 − q_Q)(q_P − q_Q)² > 0` at every
    `λ ∈ (0, 1)`: the law of no proper assignment."""
    P, Q = W_II_40_d.pricing_p(), W_II_40_d.pricing_q()
    qP, qQ = P.probability("s", 0), Q.probability("s", 0)
    assert qP == pytest.approx(1 - 1 / math.sqrt(2), abs=1e-12) and qQ == pytest.approx(0.5, abs=1e-12)
    assert all(len(prod.refs) <= 1 for prod in P.grammar.productions)
    tau = {d.size - 1: d for d in scfg.enumerate(P, count=3)}                # τ_k: k stays
    for pr in (P, Q):
        m = [measure.derivation_probability(pr, tau[k]) for k in range(3)]
        assert m[1] ** 2 == pytest.approx(m[0] * m[2], rel=1e-12)
    for lam in (0.1, 0.5, 0.9):
        mix = [lam * measure.derivation_probability(P, tau[k]) + (1 - lam) * measure.derivation_probability(Q, tau[k])
               for k in range(3)]
        gap = mix[0] * mix[2] - mix[1] ** 2
        want = lam * (1 - lam) * (1 - qP) * (1 - qQ) * (qP - qQ) ** 2
        assert gap == pytest.approx(want, rel=1e-9) and gap > 0


# ------------------------------------------------------------------------------------------------ II.42(d)
def _radius(g, law):
    rows = np.concatenate([np.asarray(law[R], float) for R in g.rules])
    C = g.C_sparse.toarray()
    M = np.zeros((len(g.rules), len(g.rules)))
    for k, r in enumerate(g.prod_rule):
        M[r] += rows[k] * C[k]
    return float(max(abs(np.linalg.eigvals(M))))


def test_II_42_d_the_laws_are_critical_supercritical_critical():
    """II.42(d), witnesses: the kinds II.42(d) states, read from my own mean matrix of each literal law: (i) radius `1`
    (critical), (ii) radius `1.2 > 1` (supercritical), (iii) radius `1` (critical, with a zero row). The visitation
    numbers are in `test_measure_visitation_laws.py`."""
    assert _radius(*W_II_42_d.critical()) == pytest.approx(1.0, abs=1e-12)
    assert _radius(*W_II_42_d.supercritical()) == pytest.approx(1.2, abs=1e-12)
    assert _radius(*W_II_42_d.zero_row()) == pytest.approx(1.0, abs=1e-12)


# ------------------------------------------------------------------------------------------------- II.46
class _FixedComponentCharge(scfg.ComponentCharge):
    """A component-supplied charge read as data: `values[(rule, i)]` (default 1), so the pricing is a cut pricing."""

    def __init__(self, values):
        self.values = dict(values)

    def of_component(self, grammar, component, below):
        inside = set(component)
        return np.array([self.values.get((p.rule, p.index), 1.0) for p in grammar.productions
                         if grammar.rule_index(p.rule) in inside])


def _cut_pricing():
    g = scfg.Grammar.from_text('A -> A T | "a"\nT -> "t1" | "t2"')
    p = g.price(charge=_FixedComponentCharge({("A", 0): 0.5}))
    assert p.cut
    return p


@pytest.mark.parametrize("make", [W_II_22.priced, W_III_22_b.priced, W_II_18_prime.priced, W_II_20.priced,
                                  W_II_41_c.priced, _cut_pricing],
                         ids=["W_II_22", "W_III_22_b", "W_II_18_prime", "W_II_20", "acyclic", "cut"])
def test_II_46_decay_rate_below_every_component_radius(make):
    """II.46: the size decay rate `r = −𝒫(1)` is at most `−ln ρ_C` at every reachable cyclic component `C`, a cut law
    of a cut pricing included (W-II.27's). On W-II.22 both components have `ρ = τ` and `r = −ln τ/2` (strict); on an
    acyclic reach there is no component and `𝒫 = −∞`."""
    p = make()
    r = -measure.pressure(p, 1.0)
    radii = measure.component_radii(p)
    if not radii:
        assert r == math.inf
        return
    for lo, hi in radii.values():
        assert r <= -math.log(hi) + 1e-9
    if make is W_II_22.priced:
        assert r == pytest.approx(-math.log(W_II_22.TAU) / 2, abs=1e-9) and r < -math.log(W_II_22.TAU) - 0.1
