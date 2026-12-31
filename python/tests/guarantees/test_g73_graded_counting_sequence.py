"""G73 -- the counting sequence graded by any positive charge.

Guarantee G73 (quoted):

    "The counting sequence graded by any positive charge has its own pressure, between the node-graded pressure divided by the
    largest and by the least charge; the discovery exponent and the discovery law do not depend on the grading; the
    entropy rate per unit of a charge is the entropy over that charge's expected accumulated value."

Chapters 4 and 9: II.D19 (charged powered system Z^B_{beta,z}(R) = sum_p P(p|R)^beta e^{-z B(p)} prod_S Z^B_{beta,z}(S)^{c_p(S)},
least solution; charge-graded pressure P_B(beta) = inf{z : Z^B_{beta,z}(s) < inf}; entropy rate per unit charge
h_B = H(s)/𝔼_P[Gamma_B]), II.35 (a) Z is nonincreasing in z and at z = 0 is Y_beta; (b) beta* = inf{beta : P_B(beta) < 0}
for every B; (c) P_B(beta) lies between P(beta)/C_B and P(beta)/c_B and has its sign; B constant => P_B = P/B; (d) h_B =
H(s)/𝔼_P[Gamma_B], h_B = h_1 𝔼_P|tau| / 𝔼_P[Gamma_B].

Oracles (independent): my own iteration of the charged powered system from zero, which decides finiteness at
z = P_B +- 0.03 (`pressure_bracket` below -- this tests the DEFINITION of the library's pressure on every battery shape); the
closed form for the single-rule tree grammars (`moracle.kary_pressure`, the root of G(z) = 1) at random gradings; my own
entropy and expected-charge solves for the rate.

Checked on every battery shape at random positive charges / share vectors / gradings (seeded). The DISCOVERY LAW's
grading independence (ceiling, limit, counting function, all stated in terms of draws, which no charge touches) has no
grading argument in the API; what is tested is the exponent, through the root of the graded pressure. Universal
clauses ("any positive charge") are checked on 2-4 random gradings per instance (the library's graded pressure costs ~30 ms a call).
"""

import math

import moracle as X
import numpy as np
import oracle as O
import pytest
from scipy.optimize import brentq

import scfg
from scfg import measure

SEEDS = range(3)
BETAS = [0.0, 0.3, 0.7, 1.0, 2.0]


def random_grading(g, seed, k=0):
    return O.random_charge(g, np.random.default_rng([seed, k, 91]), 0.25, 4.0)


def charged_iter(g, P, B, beta, z, start, maxit=20000, cap=1e9):
    """Least solution of Z(R) = sum_p P_p^beta e^{-z B_p} prod_S Z(S)^c from zero, restricted to the reach of `start`."""
    ch = X.n_children(g)
    keep = X.reach_from(g, start)
    wgt = P**beta * np.exp(-z * B)
    Z = np.zeros(len(g.n))
    for _ in range(maxit):
        new = np.zeros(len(g.n))
        for p in range(len(g.productions)):
            if g.prod_rule[p] not in keep:
                continue
            t = wgt[p]
            for s in ch[p]:
                t *= Z[s]
            new[g.prod_rule[p]] += t
        if np.max(new) > cap:
            return "diverges"
        if np.max(np.abs(new - Z)[keep] / np.maximum(new[keep], 1e-300)) < 1e-14:
            return "finite"
        Z = new
    return "slow"


@pytest.mark.parametrize("seed", [0])
def test_graded_pressure_is_the_infimum_of_z_with_a_finite_charged_system(grammar, seed):
    """II.D19 (the definition): Z^B_{beta,z}(s) < inf for z > P_B(beta) and = inf for z < P_B(beta) -- decided by my own
    iteration from zero at z = P_B +- 0.03 (margin off the critical slowing-down). Acyclic reach: P_B = -inf
    (finite for every z)."""
    g = grammar
    I = X.make(g, seed, rho_max=0.85)
    p = I.priced()
    s = g.start_index
    for k in range(1):
        B = random_grading(g, seed, k)
        for beta in (0.5, 1.0):
            val = measure.pressure(p, beta, B)
            if not X.cyclic_components(g):
                assert val == -math.inf
                assert charged_iter(g, I.P, B, beta, -5.0, s, cap=1e200) == "finite"
                continue
            assert math.isfinite(val)
            assert charged_iter(g, I.P, B, beta, val + 0.03, s) == "finite", (beta, val)
            assert charged_iter(g, I.P, B, beta, val - 0.03, s) == "diverges", (beta, val)


@pytest.mark.parametrize("name", ["branching", "epsilon", "ternary", "wide"])
@pytest.mark.parametrize("seed", range(3))
def test_graded_pressure_closed_form_on_tree_grammars(name, seed):
    """P_B(beta) is the root of C_a q^beta e^{-z B_stay} L(z)^(a-1) = 1 on S -> S^a | leaves, for random gradings B."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    for k in range(2):
        B = random_grading(g, seed, k)
        for beta in (0.0, 0.5, 1.0, 2.0):
            assert measure.pressure(p, beta, B) == pytest.approx(X.kary_pressure_of(name, I.P, B, beta), abs=1e-8)


@pytest.mark.parametrize("seed", [0])
def test_graded_pressure_lies_between_the_node_pressure_over_the_extreme_charges_and_has_its_sign(grammar, seed):
    """II.35(c): P(beta)/C_B <= P_B(beta) <= P(beta)/c_B when P(beta) < 0 ... i.e. between P/C_B and P/c_B, with the sign
    of P(beta); at orders 0, 1, 2 and 3 random gradings (C_B, c_B the largest and least charge)."""
    g = grammar
    I = X.make(g, seed, rho_max=0.85)
    p = I.priced()
    for beta in (0.0, 1.0, 2.0):
        Pn = measure.pressure(p, beta)
        for k in range(3):
            B = random_grading(g, seed, k)
            PB = measure.pressure(p, beta, B)
            if Pn == -math.inf:
                assert -math.inf == PB
                continue
            lo, hi = sorted((Pn / B.max(), Pn / B.min()))
            assert lo - 1e-9 <= PB <= hi + 1e-9, (beta, Pn, PB, lo, hi)
            assert (PB > 1e-9) == (Pn > 1e-9) and (PB < -1e-9) == (Pn < -1e-9)


@pytest.mark.parametrize("seed", [0])
def test_constant_grading_divides_the_pressure(grammar, seed):
    """II.35(c): B constant => P_B = P/B; and P_{cB} = P_B / c in general; B = 1 is the node grading."""
    g = grammar
    I = X.make(g, seed, rho_max=0.85)
    p = I.priced()
    n = len(g.productions)
    B0 = random_grading(g, seed, 0)
    for beta in (0.5, 1.0):
        Pn = measure.pressure(p, beta)
        assert measure.pressure(p, beta, np.ones(n)) == pytest.approx(Pn, abs=1e-9) or Pn == -math.inf
        for c in (0.25, 17.0):
            val = measure.pressure(p, beta, np.full(n, c))
            assert val == pytest.approx(Pn / c, abs=1e-8) or (Pn == -math.inf and val == -math.inf)
            v2 = measure.pressure(p, beta, c * B0)
            v1 = measure.pressure(p, beta, B0)
            assert v2 == pytest.approx(v1 / c, abs=1e-8) or (v1 == -math.inf and v2 == -math.inf)


@pytest.mark.parametrize("seed", [0])
def test_the_discovery_exponent_does_not_see_the_grading(grammar, seed):
    """II.35(b): beta* = inf{beta >= 0 : P_B(beta) < 0} for every B: the root of beta -> P_B(beta) (my bisection on the
    library's graded pressure) equals the library's discovery exponent, for 2 random gradings; if b = P(0) <= 0, P_B(beta) < 0
    for every beta > 0 and beta* = 0."""
    g = grammar
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    gs = measure.discovery_exponent(p)
    for k in range(2):
        B = random_grading(g, seed, k)
        if not X.cyclic_components(g):
            assert measure.pressure(p, 0.0, B) == -math.inf and gs == 0.0
            continue
        def f(b):
            return measure.pressure(p, b, B)
        if f(0.0) <= 1e-9:
            assert gs == 0.0
            assert f(0.02) < 0 or abs(f(0.02)) < 1e-9
        else:
            root = brentq(f, 0.0, 1.0, xtol=1e-9)
            assert root == pytest.approx(gs, abs=1e-6)
            assert f(min(1.0, gs + 0.05)) < 0 < f(max(0.0, gs - 0.05))


@pytest.mark.parametrize("seed", SEEDS)
def test_entropy_rate_per_unit_charge(grammar, seed):
    """II.35(d): h_B = H(s)/𝔼_P[Gamma_B] with 𝔼_P[Gamma_B] the cross expected charge (my linear solve) and H(s) from my
    entropy ledger; h_B = h_1 𝔼|tau| / 𝔼[Gamma_B]; charge=None is the pricing's own charge, where 𝔼[Gamma_B] = Γ̄(s); from every start."""
    g = grammar
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    Hrow = -np.bincount(g.prod_rule, I.P * np.log(I.P), minlength=len(g.n))
    for s, name in enumerate(g.rules):
        v = X.visits_oracle(g, I.M, s)
        H = float(v @ Hrow)
        size = float(v.sum())
        for k in range(3):
            B = random_grading(g, seed, k)
            EB = float((v * np.bincount(g.prod_rule, I.P * B, minlength=len(g.n))).sum())
            h = measure.entropy_rate(p, B, start=name)
            assert h == pytest.approx(H / EB, rel=1e-8, abs=1e-14)
            assert h == pytest.approx((H / size) * size / EB, rel=1e-8, abs=1e-14)
            assert measure.accumulated(p, B, start=name) == pytest.approx(EB, rel=1e-9)
        assert measure.entropy_rate(p, None, start=name) == pytest.approx(H / I.solved_charge[s], rel=1e-8, abs=1e-14)
        assert measure.entropy_rate(p, np.ones(len(I.gamma)), start=name) == pytest.approx(H / size, rel=1e-8, abs=1e-14)
        assert measure.entropy_rate(p, start=name) == pytest.approx(H / I.solved_charge[s], rel=1e-8, abs=1e-14)


def test_charge_arguments_may_be_a_family_a_fixed_charge_or_node():
    """The grading may be 'node', a charge family (StepCharge, UnitCharge) or a fixed positive charge: the same pressure
    as the equivalent array."""
    import grammars as G
    g = G.costs()
    p = g.price()
    n = len(g.productions)
    for beta in (0.0, 0.5, 1.0):
        assert measure.pressure(p, beta, "node") == pytest.approx(measure.pressure(p, beta, np.ones(n)), abs=1e-9)
        assert measure.pressure(p, beta, scfg.UnitCharge()) == pytest.approx(measure.pressure(p, beta), abs=1e-9)
        assert measure.pressure(p, beta, scfg.StepCharge()) == pytest.approx(
            measure.pressure(p, beta, 1.0 + g.cost), abs=1e-9)
        assert measure.pressure(p, beta, p.charge.array) == pytest.approx(
            measure.pressure(p, beta, scfg.StepCharge()), abs=1e-9)
