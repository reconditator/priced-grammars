"""Chapters 1 and 2 (and the Chapter 5 chain and gap): the book's witness grammars at their stated numbers.

I.12(b), I.12(c) (both witnesses), I.25(b), W-I.32, W-I.32′ and I.32's bounded-gain witness, W-I.39 (I.39′), W-III.21 and W-III.22(b).
Each fixture is built in `tests/witnesses/` by its label; every row enters by the pricing (a charge and a share
vector) or by IMPORT (the chart). Unnormalised shares (I.12) are no share vector: they reach only the hand-built
fixed-point system (`solve.System`, `solve.global_system`), and their pricing output and its expected charge
are read off that system's fixed point here, as measurements.
"""

import itertools
import math
from fractions import Fraction

import numpy as np
import pytest
from witnesses import (
    W_I_32,
    W_I_39,
    W_III_21,
    W_I_12_c_overweight,
    W_I_12_c_self_loop,
    W_I_25_b,
    W_I_32_gain,
    W_I_32_prime,
    W_III_22_b,
)

import scfg
from scfg import graph, measure, operator, solve


# ------------------------------------------------------------------- unnormalised shares: readings off a system
def _output(sys: solve.System, x: np.ndarray) -> np.ndarray:
    """The pricing output `P(p|R) = m_p Γ̄(R)/(n_R Γ̄(p))` at the fixed point `x` of a hand-built system."""
    return sys.m * x[sys.rule_of] / (sys.n[sys.rule_of] * operator.through(sys, x))


def _mean_matrix(sys: solve.System, P: np.ndarray) -> np.ndarray:
    C = np.asarray(sys.C.toarray() if hasattr(sys.C, "toarray") else sys.C, dtype=float)
    M = np.zeros((sys.size, sys.size))
    np.add.at(M, sys.rule_of, P[:, None] * C)
    return M


def _accumulated_charge(sys: solve.System, P: np.ndarray) -> np.ndarray:
    """The expected charge of the output law (I.D11 read at the output): `E = (I − M)⁻¹ b`,
    `b(R) = Σ_p P(p|R) γ(p)`."""
    b = np.bincount(sys.rule_of, P * sys.gamma, minlength=sys.size)
    return np.linalg.solve(np.eye(sys.size) - _mean_matrix(sys, P), b)


# ------------------------------------------------------------------------------------------- I.12(c), witness one
@pytest.mark.parametrize("gamma", [0.3, 1.0, 7.5])
def test_I_12_c_self_loop_converges_to_gamma_on_a_non_productive_skeleton(gamma):
    """I.12(c), first witness: `R → ⟨R⟩` at `m = 2` is not productive, `m` is not a share vector
    (`Σ m = 2 > 1 = n_R`), `γ` is a fixed point, and the fair iteration from `0` converges to it."""
    sys = W_I_12_c_self_loop.system(gamma)
    depth, _ = graph.productivity(sys.C, sys.rule_of, sys.size)
    assert depth[0] == -1                                             # not productive
    assert sys.m.sum() == 2 and sys.m.sum() > sys.n[0]                # unnormalised, not a share vector
    assert operator.operator(sys, np.array([gamma]))[0] == pytest.approx(gamma, rel=1e-15)
    x, _ = solve.fair_iteration(sys, np.zeros(1), 1e-12 * gamma)
    assert x[0] == pytest.approx(gamma, rel=1e-11)


# ------------------------------------------------------------------------------------------- I.12(c), witness two
def test_I_12_c_overweight_is_supercritical_at_positive_shares():
    """I.12(c), second witness: `R → ε | ⟨R⟩⟨R⟩` at `m = (1, 4)`, `γ ≡ 1`: productive, `Σ m = 5 > 2`, the fair
    iteration converges to `(√17 − 1)/4`, and the output's mean offspring is `≈ 1.219 > 1` (not subcritical)."""
    g = W_I_12_c_overweight.grammar()
    sys = W_I_12_c_overweight.system()
    depth, _ = graph.productivity(sys.C, sys.rule_of, sys.size)
    assert depth[0] >= 1                                              # productive
    assert sys.m.sum() == 5 > g.n[0] == 2
    root = (math.sqrt(17) - 1) / 4
    assert operator.operator(sys, np.array([root]))[0] == pytest.approx(root, rel=1e-14)
    x, _ = solve.fair_iteration(sys, np.zeros(1), 1e-13)
    assert x[0] == pytest.approx(root, rel=1e-12)
    M = _mean_matrix(sys, _output(sys, x))
    assert M[0, 0] == pytest.approx(4 * root / (1 + 2 * root), rel=1e-12)
    assert round(M[0, 0], 3) == 1.219 and M[0, 0] > 1


def test_I_12_a_floor_and_bound_hold_at_the_overweight_witness():
    """I.12(a) at the overweight witness: `n_R γ_min/Σ m = 2/5 ≤ Γ̄ ≤ bnd_{γ,m}` (`solve.structural_bound`)."""
    sys = W_I_12_c_overweight.system()
    x, _ = solve.fair_iteration(sys, np.zeros(1), 1e-13)
    bound = solve.structural_bound(W_I_12_c_overweight.grammar(), sys.gamma, sys.m)
    assert 2 * 1.0 / 5 <= x[0] <= bound[0]


# ------------------------------------------------------------------------------------------------------- I.12(b)
@pytest.mark.parametrize("shares", [(0.5, 1.0), (1.5, 0.25), (0.2, 0.2), (1.0, 1.0), (0.6, 1.4)])
def test_I_12_b_subnormal_shares_price_subcritically_below_the_expected_charge(shares):
    """I.12(b): with `Σ_p m_p ≤ n_R` the pricing output is subcritical and its expected charge is
    `≤ Γ̄`, with equality iff `Σ_p m_p = n_R` (the last two share rows sum to `2 = n_R`)."""
    sys = W_I_12_c_overweight.system(shares)
    x, _, _ = solve.solve_system(sys)
    P = _output(sys, x)
    assert np.max(np.abs(np.linalg.eigvals(_mean_matrix(sys, P)))) < 1
    E = _accumulated_charge(sys, P)
    if math.isclose(sum(shares), 2.0):
        assert E[0] == pytest.approx(x[0], rel=1e-12)
        assert P.sum() == pytest.approx(1.0, rel=1e-14)
    else:
        assert E[0] < x[0] * (1 - 1e-9)


def test_I_12_b_divergence_off_the_productive_set_persists():
    """I.12(b), first clause: `R → ε | ⟨R⟩⟨R⟩`, `Q → ⟨Q⟩ | ⟨Q⟩⟨R⟩` at shares `(0.5, 0.5)` each (`Σ m = 1 ≤ 2`):
    the fair iteration from `0` stays bounded at the productive `R` and diverges at the non-productive `Q`."""
    C = np.array([[0, 0], [2, 0], [0, 1], [1, 1]], dtype=float)  # productions R→ε, R→RR, Q→Q, Q→QR
    sys = solve.System(np.ones(4), C, np.full(4, 0.5), np.array([2.0, 2.0]), np.array([0, 0, 1, 1]))
    depth, _ = graph.productivity(sys.C, sys.rule_of, sys.size)
    assert depth[0] >= 1 and depth[1] == -1
    x = np.zeros(2)
    trace = []
    for _ in range(400):
        x = operator.operator(sys, x)
        trace.append(x.copy())
    assert np.all(np.diff([t[1] for t in trace]) > 0) and trace[-1][1] > 1e6
    assert abs(trace[-1][0] - trace[-2][0]) < 1e-12                  # R has converged


# ------------------------------------------------------------------------------------------------------- I.25(b)
@pytest.mark.parametrize("charge", [None, np.array([0.3, 2.0, 5.0, 0.7])])
def test_I_25_b_row_sum_tends_to_two_while_every_pricing_is_subcritical(charge):
    """I.25(b): the whole skeleton is one component; the support skeleton of the closed share vector
    `{R₁ → ⟨R₂⟩⟨R₂⟩, R₂ → ε}` is productive; along `(2 − t, t; t, 2 − t)`, `t → 0`, every pricing is subcritical
    (`ρ(M) < 1`) and `R₁`'s row sum tends to `2`."""
    g = W_I_25_b.grammar()
    comps = graph.condensation(g.references(False), g.prod_rule, len(g.rules))
    assert len(comps) == 1
    face = scfg.Grammar.from_text('R1 -> R2 R2\nR2 -> ""')
    depth, _ = graph.productivity(face.references(False), face.prod_rule, len(face.rules))
    assert np.all(depth >= 1)
    sums = []
    for k in range(1, 9):
        p = W_I_25_b.priced(10.0 ** -k, charge)
        assert p.spectral_radius() < 1
        sums.append(p.mean_matrix()[g.rules.index("R1")].sum())
    assert all(b > a for a, b in itertools.pairwise(sums))
    assert sums[-1] == pytest.approx(2.0, abs=1e-6) and sums[-1] > 1


# --------------------------------------------------------------------------------------------- I.32: bounded gain
@pytest.mark.parametrize("a", [0.01, 0.5, 13 / 6, 7.0, 40.0])
def test_I_32_gain_witness_closed_forms(a):
    """I.32, witness (closed forms): `Γ̄(S) = 1`, `Γ̄(R → ⟨S⟩) = 2`, `Γ̄(R) = ((6 − a) + √((a + 2)(a + 18)))/4`,
    `P(p|R) = Γ̄(R)/(2(a + 2Γ̄(R))) < 1/4`."""
    p = W_I_32_gain.priced(a)
    gr = p.solved_charge["R"]
    assert p.solved_charge["S"] == pytest.approx(1.0, rel=1e-13)
    assert p.solved_charge_through[("R", 0)] == pytest.approx(2.0, rel=1e-13)
    assert gr == pytest.approx(W_I_32_gain.gbar_r(a), rel=1e-12)
    assert p.probability("R", 1) == pytest.approx(gr / (2 * (a + 2 * gr)), rel=1e-12)
    assert p.probability("R", 1) < 0.25


def test_I_32_gain_witness_exact_points_and_the_quarter():
    """I.32, witness (two exact points): `a = 7`: `Γ̄(R) = 7/2`, `P(p|R) = 1/8`; `a = 13/6`: `Γ̄(R) = 13/4`,
    `P(p|R) = 3/16` (a strict gain); and `P(p|R) → 1/4`, `Γ̄(R) → 3` as `a → 0`."""
    p7, p13 = W_I_32_gain.priced(7.0), W_I_32_gain.priced(13 / 6)
    assert p7.solved_charge["R"] == pytest.approx(7 / 2, rel=1e-13)
    assert p7.probability("R", 1) == pytest.approx(1 / 8, rel=1e-13)
    assert p13.solved_charge["R"] == pytest.approx(13 / 4, rel=1e-13)
    assert p13.probability("R", 1) == pytest.approx(3 / 16, rel=1e-13)
    small = W_I_32_gain.priced(1e-6)
    assert small.solved_charge["R"] == pytest.approx(3.0, abs=1e-5)
    assert small.probability("R", 1) == pytest.approx(0.25, abs=1e-6) and small.probability("R", 1) < 0.25


# ---------------------------------------------------------------------------------------------------- W-I.32
def test_W_I_32_per_production_cut_lowers_the_derivation():
    """I.32, W-I.32 (`PricedGrammars.Book.ChapterI.witness_rechargeDerivationGrammar_derivation_values`, `PricedGrammars.Book.ChapterI.witness_rechargeDerivationGrammar_cutCharge_lowers`): `P(t) = 15050/20301 = 0.74134…`, the rows
    `P(a|T) = 301/402`, `P(b|R) = 100/101`; after the cut `P(a|T) = 120100/219199`, `P(b|R) = 1000/1001` and
    `P_cut(t) = 120100000/219418199 = 0.54736… < P(t)`."""
    p, c = W_I_32.priced(), W_I_32.priced(W_I_32.CUT)
    assert p.probability("T", 1) == pytest.approx(301 / 402, rel=1e-14)
    assert p.probability("R", 0) == pytest.approx(100 / 101, rel=1e-14)
    assert c.probability("T", 1) == pytest.approx(120100 / 219199, rel=1e-14)
    assert c.probability("R", 0) == pytest.approx(1000 / 1001, rel=1e-14)
    assert W_I_32.prob_t(p) == pytest.approx(15050 / 20301, rel=1e-14)
    assert W_I_32.prob_t(c) == pytest.approx(120100000 / 219418199, rel=1e-14)
    assert f"{W_I_32.prob_t(p):.5f}" == "0.74134" and f"{W_I_32.prob_t(c):.5f}" == "0.54736"
    assert W_I_32.prob_t(c) < W_I_32.prob_t(p)


@pytest.mark.parametrize("x", [1e-3, 0.1, 0.5, 0.9, 0.999])
def test_W_I_32_cutting_R_to_b_alone_lowers_it_too(x):
    """I.32, W-I.32 (`PricedGrammars.Book.ChapterI.witness_rechargeDerivationGrammar_singleCharge_lowers`, (a)'s own case): re-charging `R → b` alone to `x ∈ (0, 1)` draws `b` more
    often at `R`, `a` less often at `T`, and `P_x(t) = 100(100 + 201x)/((100 + x)(200 + 202x)) < P(t)`."""
    p, q = W_I_32.priced(), W_I_32.priced(W_I_32.single(x))
    assert q.probability("R", 0) == pytest.approx(100 / (100 + x), rel=1e-13)
    assert q.probability("R", 0) > p.probability("R", 0)
    assert q.probability("T", 1) < p.probability("T", 1)
    closed = 100 * (100 + 201 * x) / ((100 + x) * (200 + 202 * x))
    assert W_I_32.prob_t(q) == pytest.approx(closed, rel=1e-13)
    assert W_I_32.prob_t(q) < W_I_32.prob_t(p)
    # the same move through RE-CHARGE, the program's operation for it
    r = p.recharge({("R", 0): math.log(x)})
    assert W_I_32.prob_t(r) == pytest.approx(closed, rel=1e-12)


# ---------------------------------------------------------------------------------------------------- W-I.39
def test_W_I_39_share_transfer_values_and_growth_chain():
    """I.39′, W-I.39 (`PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_transfer`, `PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_values_before`,
    `PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_values_after`, `PricedGrammars.Book.ChapterI.witness_shareTransferGrammar_growth`): on `R → ⟨T⟩ | r`,
    `T → t | u` at charges `1, 2, 1, 3`, the transfer of `1/2` from `u` to `t` at `T` (charges held) moves `Γ̄(T)`
    `3/2 → 6/5`, `Γ̄(R → ⟨T⟩)` `5/2 → 11/5`, `Γ̄(R)` `20/9 → 44/21`, `P(t|T)` `3/4 → 9/10`, `P(⟨T⟩|R)` `4/9 → 10/21`,
    with `g(T) = 4/5 < g(R → ⟨T⟩) = 22/25 < g(R) = 33/35 < g(R → r) = 1`."""
    p, q = W_I_39.before(), W_I_39.after()
    assert q.shares.array == pytest.approx([1.0, 1.0, 1.5, 0.5], rel=1e-15) and q.charge.array.tolist() == p.charge.array.tolist()
    for pricing, values in ((p, W_I_39.BEFORE), (q, W_I_39.AFTER)):
        for rule, v in values["rule"].items():
            assert pricing.solved_charge[rule] == pytest.approx(float(v), rel=1e-14)
        for key, v in values["through"].items():
            assert pricing.solved_charge_through[key] == pytest.approx(float(v), rel=1e-14)
        for key, v in values["law"].items():
            assert pricing.probability(*key) == pytest.approx(float(v), rel=1e-14)
    growth = {k: (q.solved_charge[k] / p.solved_charge[k] if isinstance(k, str)
                  else q.solved_charge_through[k] / p.solved_charge_through[k]) for k in W_I_39.GROWTH}
    for k, v in W_I_39.GROWTH.items():
        assert growth[k] == pytest.approx(float(v), rel=1e-14)
    assert growth["T"] < growth[("R", 0)] < growth["R"] < growth[("R", 1)]
    assert q.probability("R", 0) > p.probability("R", 0)       # R's row, its shares untouched, leans toward ⟨T⟩
    # the rival identity of I.39(a) at R (the rule of the transfer is T; at R it is I.39(c)'s row identity)
    assert q.probability("R", 0) / p.probability("R", 0) == pytest.approx(growth["R"] / growth[("R", 0)], rel=1e-14)


# ---------------------------------------------------------------------------------------------------- W-I.32′
ZS = (0.0, 1.0, 2.0, 4.0, 8.0)


def test_W_I_32_prime_set_recharge_is_not_monotone():
    """I.32, W-I.32′ (`PricedGrammars.Book.ChapterI.witness_rechargedSetGrammar_logSum_chart_not_monotone`, `PricedGrammars.Book.ChapterI.witness_rechargedSetGrammar_chart_falls`): along `z = 0, 1, 2, 4, 8`, `P_z(⟨R3⟩|R2)` falls
    `0.2237, 0.2044, 0.1649, 0.1012, 0.0825` and `Σ ln P` over the set is `−5.41, −4.81, −4.55, −4.57, −4.65`:
    `L(0) < L(1) < L(2)`, `L(4) < L(2)`, `L(8) < L(4)`, never below `L(0)`."""
    falls, logs = [], []
    for z in ZS:
        q = W_I_32_prime.at(z)
        falls.append(q.probability("R2", 1))
        logs.append(sum(math.log(q.probability(*k)) for k in W_I_32_prime.SET))
    assert [round(v, 4) for v in falls] == [0.2237, 0.2044, 0.1649, 0.1012, 0.0825]
    assert [round(v, 2) for v in logs] == [-5.41, -4.81, -4.55, -4.57, -4.65]
    assert all(b < a for a, b in itertools.pairwise(falls))
    L = dict(zip(ZS, logs))
    assert L[0] < L[1] < L[2] and L[4] < L[2] and L[8] < L[4]
    assert all(L[0] < L[z] for z in ZS[1:])


def test_W_I_32_prime_is_one_component_and_admissible_at_every_z():
    """I.32, W-I.32′ (`PricedGrammars.Book.ChapterI.witness_rechargedSetGrammar_not_forall_uses`, first clause): one component, priced (admissible, subcritical) at every
    listed `z`; the set holds `R0`'s only production that does not finish, `R0 → ⟨R0⟩⟨R1⟩`, so no derivation using
    only the set reaches `R0` and the set is the production set of no derivation."""
    g = W_I_32_prime.grammar()
    assert len(graph.condensation(g.references(False), g.prod_rule, len(g.rules))) == 1
    for z in ZS:
        assert W_I_32_prime.at(z).spectral_radius() < 1
    # the set's restriction, one production per rule: R0 → ⟨R0⟩⟨R1⟩ cannot finish inside it
    C = g.references(False).toarray()
    keys = [p.key for p in g.productions]
    rows = [keys.index(k) for k in W_I_32_prime.SET]
    sub = solve.System(np.ones(4), C[rows], np.ones(4), np.ones(4), np.array([0, 1, 2, 3]))
    depth, _ = graph.productivity(sub.C, sub.rule_of, sub.size)
    assert depth[0] == -1


# ---------------------------------------------------------------------------------------------------- W-III.21
@pytest.mark.parametrize("n", [1, 2, 3, 5, 8, 12])
def test_W_III_21_square_root_prime_chain(n):
    """III.21 (W-III.21): `n + 1` rules, `2n + 2` productions, rational shares `a/b` with `0 < b ≤ 2^{n+1}`, and
    `Γ̄(X_i) = √q_i·(1 + Γ̄(X_{i−1}))`, i.e. `Γ̄(X_n)` expands in the `ℚ`-basis `√(q_n q_{n−1} ⋯ q_k)` of
    `ℚ(√q_1, …, √q_n)` with coefficients `1, …, 1, 2`. (The degree `2^n` is the independence of square roots of
    distinct primes; it is not computed here.)"""
    g = W_III_21.grammar(n)
    assert len(g.rules) == n + 1 and int(g.n.sum()) == 2 * n + 2
    for row in W_III_21.shares(n).values():
        assert sum(row) == 2
        assert all(isinstance(v, Fraction) and 0 < v.denominator <= 2 ** (n + 1) for v in row)
    p = W_III_21.priced(n)
    gbar = p.solved_charge
    assert gbar["X0"] == pytest.approx(1.0, rel=1e-14)
    for i in range(1, n + 1):
        q = W_III_21.PRIMES[i - 1]
        assert gbar[f"X{i}"] == pytest.approx(math.sqrt(q) * (1 + gbar[f"X{i - 1}"]), rel=1e-12)
        expansion = sum(math.sqrt(math.prod(W_III_21.PRIMES[k - 1:i])) for k in range(2, i + 1))
        expansion += 2 * math.sqrt(math.prod(W_III_21.PRIMES[:i]))
        assert gbar[f"X{i}"] == pytest.approx(expansion, rel=1e-12)


# ---------------------------------------------------------------------------------------------------- W-III.22(b)
def test_W_III_22_b_installed_shares_and_reducibility():
    """III.22(b) witness: the output `(4/5, 1/5; 1/2, 1/2)` is installed as the share vector
    `(128/65, 2/65; 3/2, 1/2)` with `Γ̄ = (13, 2)`; branching (`A → ⟨A⟩⟨B⟩`) and reducible (`M(B, A) = 0`).
    (The gap signs `+0.151`, `−0.162` are reproduced in `test_measure_counting_sequence_values.py`.)"""
    p = W_III_22_b.priced()
    assert np.allclose(p.shares.array, [128 / 65, 2 / 65, 3 / 2, 1 / 2], rtol=1e-12)
    assert p.solved_charge["A"] == pytest.approx(13.0, rel=1e-12)
    assert p.solved_charge["B"] == pytest.approx(2.0, rel=1e-12)
    M = p.mean_matrix()
    a, b = p.grammar.rules.index("A"), p.grammar.rules.index("B")
    assert M[b, a] == 0 and M[a, b] > 0
    def gap(q, beta):
        return measure.pressure(q, beta) - math.log(max(hi for _, hi in measure.component_radii(q, beta).values()))
    assert gap(p, 1.0) > 0 > gap(p, 2.0)


@pytest.mark.parametrize("beta", [0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0])
def test_W_III_22_b_equal_shares_gap_is_positive_at_every_order(beta):
    """III.22(b) witness, last clause: at the unit charge and equal shares (a1) the gap
    `𝒫(β) − ln ρ(M_β)` is positive at every `β ≥ 0` (here on a grid of orders)."""
    q = W_III_22_b.grammar().price(charge=scfg.UnitCharge())
    rho = max(hi for _, hi in measure.component_radii(q, beta).values())
    assert measure.pressure(q, beta) - math.log(rho) > 0.1
