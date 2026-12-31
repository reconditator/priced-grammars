"""SAFE MOVES: mixing, assembly, shrink, softmax, temper, escort, geometric mixture, gradient.

Oracles are independent of the code under test: brute-force derivation enumeration (`measure_oracle`),
a plain Picard iteration for the powered sums, finite differences for the gradients, and the
book's witnesses (VI.15(c), II.38(d), II.39(d)).
"""

import math

import numpy as np
import pytest
from measure_oracle import enumerate_law, random_shares

import scfg
from grammars import BATTERY, branching, mutual, mutual_linear, right_linear
from scfg import Grammar, InvalidArgument, Refused, UnitCharge, moves, solve
from scfg.estimation import em_round
from scfg.systems import mean_matrix, spectral_radius


def pricing(make, seed, charge=None):
    g = make()
    return g.price(charge=charge, shares=random_shares(g, seed))


# -- mixing and assembly (G44) -----------------------------------------------------------------------


@pytest.fixture(scope="module")
def two_cycle():
    """The G44 witness skeleton: A -> B B | x, B -> A A | y, at the unit charge, and its mirror pair."""
    g = Grammar.from_text('A -> B B | "x"\nB -> A A | "y"')
    u = UnitCharge()
    p = g.price(u, {"A": [1.98, 0.02], "B": [1.68, 0.32]})
    q = g.price(u, {"A": [1.68, 0.32], "B": [1.98, 0.02]})
    return g, p, q


def test_g44_probability_moves_are_unsafe_share_moves_are_safe(two_cycle):
    g, p, q = two_cycle
    assert p.spectral_radius() == pytest.approx(math.sqrt(0.72))
    midpoint = (p.probabilities.array + q.probabilities.array) / 2
    assert spectral_radius(mean_matrix(g, midpoint)) == pytest.approx(1.1)
    row_B = g.prod_rule == 1
    assembled = np.where(row_B, q.probabilities.array, p.probabilities.array)
    assert spectral_radius(mean_matrix(g, assembled)) == pytest.approx(1.8)
    # the same moves on shares stay subcritical along the whole segment, max at the midpoint
    rho = [scfg.mix(p, q, t).spectral_radius() for t in np.linspace(0, 1, 101)]
    assert max(rho) == pytest.approx((15 - math.sqrt(42)) / 10)
    assert rho[50] == pytest.approx(max(rho))
    for t in np.linspace(0, 1, 11):
        assert moves.assemble({"B": q}, base=p).spectral_radius() < 1
        assert scfg.mix(p, q, t).spectral_radius() < 1


@pytest.mark.parametrize("make", BATTERY)
def test_mix_is_a_share_vector_and_safe(make):
    p, q, r = (pricing(make, s) for s in (1, 2, 3))
    g = p.grammar
    for m in (scfg.mix(p, q, 0.3), scfg.mix(p, q, r), scfg.mix(p, q, r, coefficients=[0.5, 0.25, 0.25])):
        assert np.allclose(np.bincount(g.prod_rule, m.shares.array), g.n)
        assert np.all(m.shares.array > 0) and m.spectral_radius() < 1
    expected = 0.7 * p.shares.array + 0.3 * q.shares.array
    assert np.allclose(scfg.mix(p, q, coefficients=[0.7, 0.3]).shares.array, expected)
    assert np.allclose(scfg.mix(p, q, 0.7).shares.array, expected)          # the number is the first pricing's weight
    assert np.allclose(scfg.mix(p, q, 1.0).shares.array, p.shares.array)
    assert np.allclose(scfg.mix(p, q, 0.0).shares.array, q.shares.array)


def test_mix_refuses_what_it_cannot_read():
    p, q = pricing(branching, 1), pricing(branching, 2)
    with pytest.raises(InvalidArgument):
        scfg.mix(p, q, coefficients=[0.5, 0.6])           # not a convex combination
    with pytest.raises(InvalidArgument):
        scfg.mix(p, q, coefficients=[1.5, -0.5])
    with pytest.raises(InvalidArgument):
        scfg.mix(p, q, 1.2)
    with pytest.raises(InvalidArgument):
        scfg.mix(p, q.recharge({("S", 1): 0.5}))     # another charge: share vectors do not compare
    with pytest.raises(InvalidArgument):
        scfg.mix(p, pricing(right_linear, 1))        # another skeleton


def test_assemble_takes_each_rule_from_its_source():
    a, b = pricing(mutual, 1), pricing(mutual, 2)
    g = a.grammar
    out = moves.assemble({"A": a, "B": b})
    assert np.allclose(out.shares.array[g.prod_rule == 0], a.shares.array[g.prod_rule == 0])
    assert np.allclose(out.shares.array[g.prod_rule == 1], b.shares.array[g.prod_rule == 1])
    out = moves.assemble({"B": b}, base=a)
    assert np.allclose(out.shares.array[g.prod_rule == 0], a.shares.array[g.prod_rule == 0])
    assert np.allclose(out.shares.array[g.prod_rule == 1], b.shares.array[g.prod_rule == 1])
    assert np.allclose(moves.assemble({"B": b}).shares.array[g.prod_rule == 0], 1.0)  # equal shares elsewhere
    with pytest.raises(scfg.UnknownName):
        moves.assemble({"Nope": b}, base=a)


# -- shrink (G45, G53) -------------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_shrink_floor_and_a_priori_margin(make):
    g = make()
    rng = np.random.default_rng(5)
    for lam in (0.05, 0.3, 1.0):
        margin = moves.shrink_margin(g, lam)
        assert margin.coefficient == pytest.approx(lam / g.n.max())
        assert margin.spectral_radius_bound == pytest.approx(
            (1 - margin.coefficient ** len(g.rules)) ** (1 / len(g.rules)))
        # an adversarial closed share vector: all mass on one production per rule, nearly
        for shares in (random_shares(g, 1), _vertex(g, rng)):
            for charge in (None, UnitCharge()):
                s = g.price(charge=charge, shares=_nearly(g, shares)).shrink(lam)
                assert np.all(s.shares.array >= lam - 1e-12)
                assert s.spectral_radius() <= margin.spectral_radius_bound + 1e-9


def _vertex(g, rng):
    """All of a rule's mass on one finishing-or-not production (a face of the simplex, then nudged)."""
    m = np.zeros(len(g.productions))
    for k in range(len(g.rules)):
        rows = np.flatnonzero(g.prod_rule == k)
        m[rng.choice(rows)] = g.n[k]
    return m


def _nearly(g, m, eps=1e-6):
    """Pull a closed share vector into the open simplex by `eps` (the shrink then does the real work)."""
    m = m + eps
    return m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]


def test_shrink_toward_equal_shares_formula_and_values():
    p = pricing(branching, 1)
    s = p.shrink(0.4)
    assert np.allclose(s.shares.array, 0.6 * p.shares.array + 0.4)
    assert moves.shrink(p, 1.0).shares.array == pytest.approx(np.ones(2))
    for bad in (0.0, -0.1, 1.5):
        with pytest.raises(InvalidArgument):
            p.shrink(bad)


def test_shrink_toward_a_base_keeps_the_base_margin():
    g = mutual()
    base = g.price(shares={"A": [1.9, 0.1], "B": [0.1, 1.0, 1.9]})
    p = g.price(shares=_nearly(g, _vertex(g, np.random.default_rng(2))))
    lam = 0.25
    s = moves.shrink(p, lam, toward=base)
    assert np.all(s.shares.array >= lam * base.shares.array - 1e-12)
    assert np.allclose(s.shares.array, (1 - lam) * p.shares.array + lam * base.shares.array)
    margin = moves.shrink_margin(g, lam, toward=base)
    # the witness share (III.D11): A lowers the depth by x only (0.1/2), B by y only (1.9/3): 0.05
    assert moves.witness_share(g, base.shares.array) == pytest.approx(0.05)
    assert margin.coefficient == pytest.approx(lam * moves.witness_share(g, base.shares.array))
    assert s.spectral_radius() <= margin.spectral_radius_bound + 1e-9
    assert margin.margin > 0


def test_witness_share_is_the_depth_lowering_share():
    """III.D11: the best over depth-lowering choices (I.D1), not over every finishing selection."""
    g = branching()                                    # S -> S S | a: only `a` lowers the depth
    assert moves.witness_share(g, np.array([1.9, 0.1])) == pytest.approx(0.05)
    assert moves.witness_share(g, np.array([0.2, 1.8])) == pytest.approx(0.9)
    g = Grammar.from_text('A -> "a" B | "x"\nB -> "b" A | "y"')
    # both rules have depth 1; only x and y lower the depth
    assert moves.witness_share(g, np.array([1.0, 1.0, 1.0, 1.0])) == pytest.approx(0.5)
    g = Grammar.from_text('S -> A | "x"\nA -> S | "y"')
    m0 = np.array([1.9, 0.1, 1.0, 1.0])
    # the selection {S -> A, A -> y} finishes with min 0.5, but S -> A does not lower the depth: 0.05
    assert moves.witness_share(g, m0) == pytest.approx(0.05)
    margin = moves.shrink_margin(g, 1.0, toward=m0)
    assert margin.coefficient == pytest.approx(0.05)
    assert margin.margin == pytest.approx(1 - math.sqrt(1 - 0.05**2), rel=1e-12)  # δ_ret(0.05), |V| = 2
    from scfg.moves.mixing import ceiling_bound
    assert ceiling_bound(g, m0).witness_share == moves.witness_share(g, m0)


# -- softmax and temper (G46, G52) ---------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_softmax_gauge_and_round_trip(make):
    p = pricing(make, 4)
    g = p.grammar
    eta = moves.to_logits(p)
    assert np.allclose(np.bincount(g.prod_rule, np.exp(eta.array)), 1.0)       # the gauge representative
    back = moves.from_logits(p, eta)
    assert np.allclose(back.shares.array, p.shares.array, rtol=1e-12)
    shift = np.random.default_rng(1).normal(size=len(g.rules))[g.prod_rule]    # per-rule shifts: the gauge
    assert np.allclose(moves.softmax_shares(g, eta.array + shift), p.shares.array, rtol=1e-12)
    assert np.allclose(moves.center_logits(g, eta.array + shift), eta.array)
    other = np.random.default_rng(2).normal(size=len(g.productions)) * 3       # every real vector is safe
    assert moves.from_logits(p, other).spectral_radius() < 1
    if np.any(g.n > 1):                                                       # a non-gauge move changes it
        bump = np.zeros(len(g.productions))
        bump[int(np.flatnonzero(g.n[g.prod_rule] > 1)[0])] = 0.1
        assert not np.allclose(moves.softmax_shares(g, eta.array + bump), p.shares.array)


def test_logits_must_be_finite_and_whole():
    p = pricing(branching, 1)
    with pytest.raises(InvalidArgument):
        moves.from_logits(p, [0.0, np.inf])
    with pytest.raises(scfg.GrammarError):
        moves.from_logits(p, {("S", 0): 0.0})


@pytest.mark.parametrize("make", BATTERY)
def test_temper_limits_and_safety(make):
    p = pricing(make, 6)
    assert np.allclose(p.temper(1.0).shares.array, p.shares.array, rtol=1e-12)
    for T in (0.2, 0.5, 3.0, 50.0):
        t = p.temper(T)
        assert np.all(t.shares.array > 0) and t.spectral_radius() < 1
    assert np.allclose(p.temper(math.inf).shares.array, 1.0)
    hot = p.temper(1e8).shares.array
    assert np.allclose(hot, 1.0, atol=1e-6)
    assert np.allclose(moves.temper(p, 2.0, toward=p).shares.array, p.shares.array)   # about itself: fixed
    with pytest.raises(InvalidArgument):
        p.temper(0.0)


def test_temper_formula_and_cold_limit_is_a_face_not_a_share_vector():
    g = Grammar.from_text('L -> "a" | "b" | "c"')
    p = g.price(shares={"L": [1.5, 1.0, 0.5]})
    t = p.temper(2.0)
    # a lexical rule at equal token charges: P(t|L) ∝ m_t^{1/T}  (VI.25(d))
    expected = np.array([1.5, 1.0, 0.5]) ** 0.5
    assert np.allclose(t.probabilities.array, expected / expected.sum())
    # base-relative form: m^T = n m0 (m/m0)^{1/T} / Σ m0 (m/m0)^{1/T}
    base = g.price(shares={"L": [0.5, 1.0, 1.5]})
    x = p.shares.array / base.shares.array
    want = 3 * base.shares.array * x ** 0.5 / (base.shares.array * x ** 0.5).sum()
    assert np.allclose(moves.temper(p, 2.0, toward=base).shares.array, want)
    cold = Grammar.from_text('S -> S S | "a"').price(shares={"S": [1.2, 0.8]})
    with pytest.raises(InvalidArgument, match="underflows"):
        cold.temper(1e-4)                                   # share of one production underflows: no floor


# -- escort (G83) --------------------------------------------------------------------------------------


def picard(priced, beta, rounds=20000):
    """Y_β by plain iteration of the powered system from zero, `Y ← Σ_p P^β Π Y^c` (independent of Newton)."""
    g = priced.grammar
    a = priced.probabilities.array ** beta
    Y = np.zeros(len(g.rules))
    for _ in range(rounds):
        new = np.bincount(g.prod_rule, a * np.prod(Y[None, :] ** g.C, axis=1), minlength=len(g.rules))
        if np.allclose(new, Y, rtol=1e-15, atol=0):
            break
        Y = new
    return Y


def light(make, stay_share=0.15):
    """A pricing whose law is concentrated on small derivations, so enumeration to size 11 is complete enough."""
    g = make()
    m = np.ones(len(g.productions))
    for k in range(len(g.rules)):
        rows = np.flatnonzero(g.prod_rule == k)
        finishing = [r for r in rows if not g.productions[r].refs]
        w = np.where(np.isin(rows, finishing), 1.0, stay_share)
        m[rows] = w * g.n[k] / w.sum()
    return g.price(shares=m)


@pytest.mark.parametrize("make", [branching, mutual, mutual_linear, right_linear])
@pytest.mark.parametrize("beta", [1.5, 2.0, 4.0])
def test_escort_law_is_the_normalised_power_of_every_derivation(make, beta):
    p = light(make)
    assert beta > p.discovery_exponent()
    e = p.escort(beta)
    assert e.spectral_radius() < 1 and np.all(e.probabilities.array > 0)
    law_p = dict(enumerate_law(p, max_size=11))
    law_e = dict(enumerate_law(e, max_size=11))
    assert law_p.keys() == law_e.keys()
    Y = picard(p, beta)[p.grammar.start_index]
    for tau, prob in law_p.items():
        assert law_e[tau] == pytest.approx(prob**beta / Y, rel=1e-8)   # P_β(τ) = P(τ)^β / Y_β(s)


def test_escort_order_one_is_the_pricing_and_it_is_installed_as_shares():
    p = pricing(mutual, 3)
    e = p.escort(1.0)
    assert np.allclose(e.shares.array, p.shares.array, rtol=1e-8)
    big = p.escort(3.0)
    assert np.allclose(np.bincount(p.grammar.prod_rule, big.shares.array), p.grammar.n)   # a share vector
    assert big.charge.array == pytest.approx(p.charge.array)                              # same charge
    assert big.probabilities.array.max() > p.probabilities.array.max() - 1e-12            # concentrates


def test_escort_is_not_the_row_wise_power():
    g = Grammar.from_text('S -> S | "e"')                  # II.38(d) witness: stay output q = 1/2, β = 2
    p = g.import_probabilities({"S": [0.5, 0.5]}, charge=UnitCharge())
    e = p.escort(2.0)
    assert e.probabilities[("S", 0)] == pytest.approx(0.25)          # q^β, not q^β/(q^β + (1-q)^β) = 1/2


def test_escort_abscissa_is_refused_with_the_exponent():
    p = pricing(branching, 3)
    abscissa = p.discovery_exponent()
    assert 0 < abscissa < 1
    for beta in (abscissa, abscissa - 0.05, 0.1, 0.0, -1.0):
        with pytest.raises(Refused, match="beta\\* = ") as err:
            p.escort(beta)
        assert f"{abscissa:.6g}"[:5] in str(err.value)
    assert p.escort(abscissa + 0.05).spectral_radius() < 1               # just above the abscissa: admitted
    assert p.escort(abscissa + 0.05).spectral_radius() > p.escort(abscissa + 1.0).spectral_radius()   # radius → 1 at the abscissa


def test_square_root_escort_is_admissible_exactly_below_one_half():
    low = Grammar.from_text('S -> S S | "a"').price(shares={"S": [0.1, 1.9]})
    high = Grammar.from_text('S -> S S | "a"').price(shares={"S": [1.2, 0.8]})
    assert low.discovery_exponent() < 0.5 < high.discovery_exponent()
    assert low.escort(0.5).spectral_radius() < 1
    with pytest.raises(Refused):
        high.escort(0.5)


def test_acyclic_escort_exists_at_every_positive_order():
    p = BATTERY[0]().price()
    assert p.discovery_exponent() == 0.0
    assert p.escort(0.5).spectral_radius() < 1
    with pytest.raises(Refused):
        p.escort(0.0)


# -- geometric mixture (G89) ---------------------------------------------------------------------------


def two_pricings(make):
    g = make()
    return light(make, 0.15), g.price(shares=_stayish(g, 0.3))


def _stayish(g, stay):
    m = np.ones(len(g.productions))
    for k in range(len(g.rules)):
        rows = np.flatnonzero(g.prod_rule == k)
        w = np.array([1.0 if not g.productions[r].refs else stay for r in rows])
        m[rows] = w * g.n[k] / w.sum()
    return m


def picard_two(p, q, alpha, rounds=20000):
    g = p.grammar
    a = p.probabilities.array**alpha * q.probabilities.array ** (1 - alpha)
    Z = np.zeros(len(g.rules))
    for _ in range(rounds):
        new = np.bincount(g.prod_rule, a * np.prod(Z[None, :] ** g.C, axis=1), minlength=len(g.rules))
        if np.allclose(new, Z, rtol=1e-15, atol=0):
            break
        Z = new
    return Z


@pytest.mark.parametrize("make", [branching, mutual, mutual_linear, right_linear])
@pytest.mark.parametrize("alpha", [0.0, 0.25, 0.5, 0.9, 1.0])
def test_geometric_mixture_is_the_normalised_geometric_mean_of_derivation_laws(make, alpha):
    p, q = two_pricings(make)
    mix = scfg.geometric_mix(p, q, alpha)
    assert mix.spectral_radius() < 1 and np.all(mix.probabilities.array > 0)
    law_p, law_q, law_m = (dict(enumerate_law(x, max_size=11)) for x in (p, q, mix))
    Z = picard_two(p, q, alpha)[p.grammar.start_index]
    assert 0 < Z <= 1 + 1e-12
    for tau in law_p:
        assert law_m[tau] == pytest.approx(law_p[tau] ** alpha * law_q[tau] ** (1 - alpha) / Z, rel=1e-8)


def test_geometric_mixture_ends_return_the_two_laws_at_the_first_charge():
    p, q = two_pricings(mutual)
    assert np.allclose(scfg.geometric_mix(p, q, 1.0).shares.array, p.shares.array, rtol=1e-8)
    assert np.allclose(scfg.geometric_mix(p, q, 0.0).shares.array, q.shares.array, rtol=1e-8)
    assert np.allclose(scfg.geometric_mix(p, q, 0.0).probabilities.array, q.probabilities.array, rtol=1e-8)


def test_g89_witness_is_not_the_row_wise_geometric_mean():
    g = Grammar.from_text('S -> S | "e"')                      # stay outputs p = 1/5, q = 4/5, α = 1/2
    u = UnitCharge()
    p = g.import_probabilities({"S": [0.2, 0.8]}, charge=u)
    q = g.import_probabilities({"S": [0.8, 0.2]}, charge=u)
    m = scfg.geometric_mix(p, q, 0.5)
    assert m.probabilities[("S", 0)] == pytest.approx(0.4)     # p^α q^{1-α}, against the row-wise 1/2
    assert m.shares.array == pytest.approx([32 / 25, 18 / 25])
    assert picard_two(p, q, 0.5)[0] == pytest.approx(2 / 3)    # Z_{1/2}(s)


def test_geometric_mixture_refuses_what_it_cannot_read():
    p, q = pricing(branching, 1), pricing(branching, 2)
    for alpha in (float("nan"), float("inf")):                  # every finite order is read (II.39(e))
        with pytest.raises(InvalidArgument):
            scfg.geometric_mix(p, q, alpha)
    with pytest.raises(InvalidArgument):
        scfg.geometric_mix(p, pricing(right_linear, 1), 0.5)
    q2 = q.recharge({("S", 1): 0.5})                          # another charge on the second law is fine
    assert scfg.geometric_mix(p, q2, 0.5).spectral_radius() < 1


@pytest.mark.parametrize("make", BATTERY)
def test_escort_and_geometric_mixture_are_safe_on_the_battery(make):
    p, q = pricing(make, 1), pricing(make, 2)
    assert scfg.geometric_mix(p, q, 0.4).spectral_radius() < 1
    beta = max(1.0, p.discovery_exponent() + 0.5)
    e = p.escort(beta)
    assert e.spectral_radius() < 1
    assert np.allclose(np.bincount(p.grammar.prod_rule, e.probabilities.array), 1.0)


# -- gradients (G47) -----------------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_logit_gradient_matches_finite_differences(make):
    p = pricing(make, 8)
    g = p.grammar
    eta = moves.to_logits(p).array
    rule = g.rules[-1]
    for coefficients in (None, rule, {rule: 0.5, g.start: -1.0}):
        grad = moves.charge_gradient(p, coefficients)
        a = np.zeros(len(g.rules))
        if coefficients is None:
            a[g.start_index] = 1
        elif isinstance(coefficients, str):
            a[g.rule_index(coefficients)] = 1
        else:
            a[g.rule_index(rule)], a[g.rule_index(g.start)] = 0.5, -1.0
        h = 1e-6
        for q in range(len(g.productions)):
            up, dn = eta.copy(), eta.copy()
            up[q] += h
            dn[q] -= h
            fd = a @ (moves.from_logits(p, up).solved_charge.array - moves.from_logits(p, dn).solved_charge.array) / (2 * h)
            assert grad.array[q] == pytest.approx(fd, abs=1e-6, rel=1e-5)
        sums = np.bincount(g.prod_rule, grad.array)               # the gauge: per-rule sums vanish
        assert np.allclose(sums, 0.0, atol=1e-9 * (1 + np.abs(grad.array).max()))


@pytest.mark.parametrize("make", [branching, mutual, BATTERY[8]])
def test_share_gradient_and_jacobian_match_finite_differences(make):
    p = pricing(make, 9, UnitCharge())
    g, gamma, m = p.grammar, p.charge.array, p.shares.array
    jac = moves.charge_jacobian(p, wrt="shares")
    jac_eta = moves.charge_jacobian(p, wrt="logits")
    grad = moves.charge_gradient(p, wrt="shares")
    assert grad.array == pytest.approx(jac[g.start_index])
    h = 1e-6
    for q in range(len(g.productions)):
        up, dn = m.copy(), m.copy()
        up[q] += h * m[q]
        dn[q] -= h * m[q]                                      # free coordinates: the row sum is not imposed
        fd = (solve.solve(g, gamma, up).solved_charge - solve.solve(g, gamma, dn).solved_charge) / (2 * h * m[q])
        assert np.allclose(jac[:, q], fd, rtol=1e-4, atol=1e-7)
    # the gauge: the columns of one rule sum to zero in the logit Jacobian
    for k in range(len(g.rules)):
        rows = g.prod_rule == k
        assert np.allclose(jac_eta[:, rows].sum(axis=1), 0, atol=1e-9)


def test_target_objective_gradient_is_the_adjoint_of_the_residual():
    """∇_η ½‖Γ̄(η) − Γ̄^tgt‖² = J_resᵀ e_η (VI.20(a)), one adjoint solve."""
    p = pricing(mutual, 12)
    g = p.grammar
    target = p.solved_charge.array * np.array([1.3, 0.8])
    e = p.solved_charge.array - target
    grad = moves.charge_gradient(p, coefficients=e)
    assert np.allclose(grad.array, moves.charge_jacobian(p).T @ e, rtol=1e-9)
    eta = moves.to_logits(p).array
    def f(x):
        return 0.5 * np.sum((moves.from_logits(p, x).solved_charge.array - target) ** 2)
    h = 1e-6
    for q in range(len(g.productions)):
        up, dn = eta.copy(), eta.copy()
        up[q] += h
        dn[q] -= h
        assert grad.array[q] == pytest.approx((f(up) - f(dn)) / (2 * h), abs=1e-6, rel=1e-5)


def test_gradient_refuses_bad_arguments():
    p = pricing(branching, 1)
    with pytest.raises(InvalidArgument):
        moves.charge_gradient(p, wrt="probabilities")
    with pytest.raises(InvalidArgument):
        moves.charge_gradient(p, coefficients=[1.0, 2.0])
    with pytest.raises(scfg.UnknownName):
        moves.charge_gradient(p, coefficients="Nope")


def test_thin_methods_delegate():
    p = pricing(branching, 1)
    assert np.allclose(p.shrink(0.2).shares.array, moves.shrink(p, 0.2).shares.array)
    assert np.allclose(p.temper(2.0).shares.array, moves.temper(p, 2.0).shares.array)
    assert np.allclose(p.escort(2.0).shares.array, moves.escort(p, 2.0).shares.array)


# -- closed share vectors: moves take an Estimate (VI.9(e)(ii), VI.15(a), VI.17, VI.26) -------------------


def test_shrink_of_a_closed_share_vector_is_vi17_on_the_full_skeleton():
    from scfg import Derivation
    from scfg.estimation import install

    g = Grammar.from_text('S -> S S | "e"')
    p = g.price(charge=UnitCharge())
    est = scfg.estimate(p, [Derivation(g.production("S", 1))])
    assert est.shares.array.tolist() == [0.0, 2.0] and len(est.priced.grammar.productions) == 1
    s = scfg.shrink(est, 0.5)
    assert s.priced.shares.array == pytest.approx([0.5, 1.5])          # (1 − λ) m + λ·1 on the FULL skeleton
    assert len(s.priced.grammar.productions) == 2 and s.masked == () and s.priced.spectral_radius() < 1
    assert est.base is p
    toward = scfg.shrink(install(p, np.array([0.0, 2.0])), 0.5, toward=np.array([1.0, 1.0]))
    assert toward.priced.shares.array == pytest.approx([0.5, 1.5])
    both = scfg.shrink(est, 0.5, toward=est)                           # a closed target keeps the zero: a mask
    assert both.masked == (("S", 0),)
    with pytest.raises(InvalidArgument):
        scfg.shrink(p, 0.5, toward=np.array([1.5, 1.0]))               # rows must sum to n_R


def test_damped_em_round_is_a_share_mixture_vi9e_ii():
    """The witness VI.9(e)(ii): S -> A A | '' | A, A -> a | b; the damped round has fit 1665107099/3899563151."""
    from scfg.estimation import em_round

    g = Grammar.from_text('S -> A A [cost=0] | "" [cost=49] | A [cost=49]\nA -> "a" [cost=0] | "b" [cost=49]')
    m = g.price(shares={"S": [0.5, 1.5, 1.0], "A": [0.5, 1.5]})
    P = m.probabilities.array
    w1, w2 = P[1], P[2] * P[3]
    assert w1 + w2 == pytest.approx(40921 / 92177)
    N = np.zeros(5)
    N[1], N[2], N[3] = w1 / (w1 + w2), w2 / (w1 + w2), w2 / (w1 + w2)
    step = em_round(m, N)
    assert step.shares.array == pytest.approx([0, 171 / 91, 102 / 91, 2, 0])
    assert step.masked == (("S", 0), ("A", 1))
    damped = scfg.mix(step, m, 0.1)                                    # (9/10) m + (1/10) m⁺, closed: priced by its mask
    assert damped.priced.shares.array == pytest.approx([9 / 20, 2799 / 1820, 921 / 910, 13 / 20, 27 / 20])
    Pd = damped.priced.probabilities.array
    assert Pd[1] + Pd[2] * Pd[3] == pytest.approx(1665107099 / 3899563151)
    assert damped.masked == () and damped.priced.spectral_radius() < 1
    # a mixture that keeps a zero is priced through the mask
    half = scfg.mix(step, step, 0.5)
    assert half.masked == (("S", 0), ("A", 1))
    with pytest.raises(InvalidArgument, match="pass its Estimate"):
        scfg.mix(m, step.priced, 0.1)                                  # a masked pricing has its own skeleton


def test_assemble_takes_closed_rows():
    from scfg.estimation import install

    g = Grammar.from_text('A -> B B | "x"\nB -> A A | "y"')
    p = g.price(UnitCharge())
    closed = install(p, np.array([2.0, 0.0, 1.0, 1.0]))
    out = moves.assemble({"A": closed}, base=p)
    assert out.masked == (("A", 1),) and out.priced.spectral_radius() < 1


def test_mix_of_junk_is_a_type_error_and_levels_of_charge_refusal_are_one_class():
    p = pricing(branching, 1)
    with pytest.raises(scfg.WrongType):
        scfg.mix(p, "junk", 0.3)
    with pytest.raises(scfg.WrongType):
        scfg.mix(p, 3.5, 0.3)


class OnesPerComponent(scfg.ComponentCharge):
    def of_component(self, grammar, component, below):
        return np.ones(int(sum(grammar.n[k] for k in component)))


def test_cut_pricing_moves_and_the_refusals_kept():
    """At a component-supplied family the pricing is a cut pricing at a frozen charge (IV.19(a)): the
    moves that act on shares through the chart work there; so do the estimators, EM and expected-count
    targets (their cut arm, IV.20(d), VI.24(f)); solved-charge targets too (VI.29's cut
    arm, the targets being the solved charges `Γ̄^cut` of the piece)."""
    from scfg.target import from_expected_counts, solved_charge_targets

    g = Grammar.from_text('S -> S S | "a"')
    comp = OnesPerComponent()
    p = g.price(comp)
    assert p.cut and isinstance(p.family, OnesPerComponent)
    e = scfg.escort(p, 2.0)
    assert e.cut and e.spectral_radius() < 1
    assert scfg.geometric_mix(p, e, 0.5).cut
    assert np.all(np.isfinite(moves.charge_gradient(p).array))
    q = g.import_probabilities({"S": [0.4, 0.6]}, charge=comp)
    assert q.cut and np.allclose(q.probabilities.array, [0.4, 0.6])
    assert scfg.estimate(p, []).priced.cut                       # the empty corpus: the base itself
    step = em_round(p, [1.0, 2.0])                               # counts with root mass one: rows (1/3, 2/3)
    assert step.priced.cut and np.allclose(step.priced.probabilities.array, [1 / 3, 2 / 3])
    t = from_expected_counts(g, {("S", 0): 0.5, ("S", 1): 1.5}, charge=comp)
    assert t.cut and np.allclose(t.probabilities.array, [0.25, 0.75])
    member = solved_charge_targets(g, {"S": 3.0}, charge=comp).member()
    assert member.cut and member.solved_charge["S"] == pytest.approx(3.0, rel=1e-9)


def test_top_level_names():
    for name in ("em", "shrink", "temper", "escort", "mix", "geometric_mix", "estimate"):
        assert name in scfg.__all__ and callable(getattr(scfg, name))
    assert "em_round" not in scfg.__all__  # reachable as scfg.estimation.em_round


# -- escort: underflow and the acyclic wording ----------------------------------------------------------


def test_escort_below_the_float_range_is_read_in_logs_and_acyclic_wording_is_plain():
    p = BATTERY[0]().price()
    e = p.escort(300.0)  # rows far below 1e-308: installed through the chart in logs, nothing refused
    assert np.any(e.probabilities.array == 0.0) and np.all(np.isfinite(e.probabilities.log))
    # S -> A B | "c" at P = (1/4, 3/4), A two ways at 1/2, B three at 1/3: the escort's S row in closed form
    b = 300.0
    log_ab = b * np.log(0.25) + (np.log(2) + b * np.log(0.5)) + (np.log(3) + b * np.log(1 / 3))
    log_c = b * np.log(0.75)
    top = np.logaddexp(log_ab, log_c)
    np.testing.assert_allclose(e.probabilities.log[:2], [log_ab - top, log_c - top], rtol=1e-12)
    with pytest.raises(Refused, match=r"beta must be positive here \(beta\* = 0"):
        p.escort(0.0)
    assert p.escort(2.0).spectral_radius() < 1


@pytest.mark.parametrize("make", BATTERY)
def test_witness_share_is_the_brute_max_over_depth_lowering_choices(make):
    import itertools

    from scfg import graph
    from scfg.moves.mixing import witness_share

    g = make()
    depth, _ = graph.productivity(g.C_sparse, g.prod_rule, len(g.rules))
    C = np.asarray(g.C)
    lowering = [[p for p in np.flatnonzero(g.prod_rule == r)
                 if np.all(depth[np.flatnonzero(C[p])] < depth[r])] for r in range(len(g.rules))]
    for seed in range(3):
        rng = np.random.default_rng(seed)
        m = rng.uniform(0.05, 1.0, len(g.productions))
        m = m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
        ratio = m / g.n[g.prod_rule]
        expected = max(min(ratio[list(c)]) for c in itertools.product(*lowering))
        assert witness_share(g, m) == pytest.approx(expected, rel=1e-15)
        finishing = next(t for t in sorted(set(ratio.tolist()), reverse=True)
                         if np.all(graph.productivity(g.C[ratio >= t], g.prod_rule[ratio >= t], len(g.rules))[0] >= 0))
        assert witness_share(g, m) <= finishing  # never above the best finishing selection
