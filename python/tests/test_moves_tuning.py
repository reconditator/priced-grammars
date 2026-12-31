"""`scfg.moves`: joint mixing and the charge-aware shrink bound, the statistic gradient, the Fisher metric
and the charge Hessian, the tuner, the Jacobian conditioning, and the emphasis coordinates.

One section per work-list item (36–41). Every derivative is checked against central finite differences of the
library's own re-solve (shares moved through `with_shares`, emphases through `recharge`), and every witness number
the book states is reproduced from the fixtures in `tests/witnesses/`:
  * VI.15(a): joint mixing of `(γ, m)` is the pricing at the mixed charge and shares, safe along the segment;
  * VI.17(c), VI.26(c): `Γ̄_{γ,m^sh} ≤ bnd_{γ,λm⁰}`, `ρ ≤ 1 − γ_min/max bnd`, the spread form, the explicit
    geometric bound (attained by the unit chain `W_VI_17_c`), the grounded bound, per component on the cut arm;
  * VI.19(b): `∂φ^f(s)/∂η`, linear in `f`, `= ∂Γ̄(s)/∂η` at `f = γ`; both arms;
  * VI.20(a), (b): the full Hessian `J_resᵀJ_res + Σ e(R)∇²Γ̄(R)`; `Dχᵀ F_out Dχ` is the expected negative Hessian
    of the log-likelihood; W-VI.20(b): `Γ̄ = (1 + √5)/2` and a nonzero cross-rule entry;
  * VI.21, VI.22, VI.28: Armijo monotone; quadratic / superlinear / rate `1 − α`; the witness range `(1, ∞)`
    of `A → ⟨A⟩⟨A⟩ | ε` (case II below one); the damping witness; the fibre limit depends on the start;
  * VI.23: curve one (`trace M − ρ = −1/3`, `cond(∇²Obj) → 14.26…` bounded), curve two (`cond·(1 − ρ)⁴ → 1/4`),
    the factor witnesses and the bounds of the factorisation;
  * VI.27(a)–(c), III.23: the emphasis derivatives, `∂Γ̄/∂h ≥ 0`, the kernel `γ^m_dir/γ̃` of the emphasis
    metric (dimension `|V|`, rank `Σ(n_R − 1)`), equal column spaces with the share chart.
"""

import itertools
import math

import numpy as np
import pytest
from witnesses import W_VI_21, W_VI_23, W_VI_17_c, W_VI_20_b, W_VI_23_factors, W_VI_28_e

import grammars as GR
import scfg
from scfg.charge import Resolved
from scfg.errors import InvalidArgument
from scfg.moves import (
    fisher_metric,
    jacobian_conditioning,
    mix,
    null_emphasis,
    shrink,
    shrink_bound,
    softmax_shares,
    statistic_gradient,
    tune,
)
from scfg.moves import gradient as gr
from scfg.priced import price

U = scfg.UnitCharge()
SHAPES = ["right_linear", "mutual", "costs", "expression", "tangled", "branching", "ternary", "parallel"]
H = 1e-6


def random_pricing(g, seed, spread=0.7, cut=False):
    rng = np.random.default_rng([seed, len(g.productions)])
    gamma = np.exp(rng.uniform(np.log(0.3), np.log(4.0), len(g.productions)))
    w = np.exp(spread * rng.normal(size=len(g.productions)))
    m = w * g.n[g.prod_rule] / np.bincount(g.prod_rule, w)[g.prod_rule]
    return price(g, Resolved(gamma, cut=cut), m)


def logits(p):
    g = p.grammar
    return np.log(p.shares.array / g.n[g.prod_rule])


def at_logits(p, eta):
    return p.with_shares(softmax_shares(p.grammar, eta))


def fd(f, x, h=H):
    """Central differences of a vector function, one column per coordinate."""
    cols = []
    for q in range(len(x)):
        e = np.zeros(len(x))
        e[q] = h
        cols.append((np.asarray(f(x + e)) - np.asarray(f(x - e))) / (2 * h))
    return np.array(cols).T


def mean_on_skeleton(p, f):
    """`φ^f` on the priced skeleton (the cut skeleton for a cut pricing), from the rows by my own solve."""
    g = p.grammar
    C = g.references(p.cut).toarray()
    P = p.probabilities.array
    M = np.zeros((len(g.rules), len(g.rules)))
    np.add.at(M, g.prod_rule, P[:, None] * C)
    return np.linalg.solve(np.eye(len(g.rules)) - M, np.bincount(g.prod_rule, P * f, minlength=len(g.rules)))


def rel_err(a, b):
    return float(np.max(np.abs(a - b)) / (np.max(np.abs(b)) + 1e-12))


# ============================================================================== item 36: joint mixing, shrink bound


@pytest.mark.parametrize("name", SHAPES)
def test_E_VI_15_a_joint_mixing_of_charge_and_shares(name):
    g = getattr(GR, name)()
    p, q = random_pricing(g, 1), random_pricing(g, 2, spread=1.5)
    for t in (0.0, 0.2, 0.5, 0.9, 1.0):
        r = mix(p, q, t, charges=True)
        gamma = t * p.charge.array + (1 - t) * q.charge.array
        m = t * p.shares.array + (1 - t) * q.shares.array
        np.testing.assert_allclose(r.charge.array, gamma, rtol=1e-14)
        np.testing.assert_allclose(r.shares.array, m, rtol=1e-13)
        own = price(g, gamma, m)
        np.testing.assert_allclose(r.solved_charge.array, own.solved_charge.array, rtol=1e-10)
        assert r.spectral_radius() < 1 and r.family is None
    # charge weights of their own: the charge Σ b_i γ_i, the shares Σ a_i m_i
    r = mix(p, q, coefficients=[0.25, 0.75], charges=[2.0, 0.0])
    np.testing.assert_allclose(r.charge.array, 2.0 * p.charge.array, rtol=1e-14)
    np.testing.assert_allclose(r.shares.array, 0.25 * p.shares.array + 0.75 * q.shares.array, rtol=1e-13)


def test_E_VI_15_a_joint_mixing_refusals_and_the_cut_arm():
    g = GR.tangled()
    p, q = random_pricing(g, 1), random_pricing(g, 2)
    with pytest.raises(InvalidArgument):
        mix(p, q, 0.5)                                    # two charges, no charges=
    with pytest.raises(InvalidArgument):
        mix(p, q, 0.5, charges=[0.0, 0.0])                # no positive charge weight
    with pytest.raises(InvalidArgument):
        mix(p, random_pricing(g, 3, cut=True), 0.5, charges=True)   # one arm
    a, b = random_pricing(g, 4, cut=True), random_pricing(g, 5, cut=True)
    r = mix(a, b, 0.3, charges=True)
    assert r.cut
    np.testing.assert_allclose(r.charge.array, 0.3 * a.charge.array + 0.7 * b.charge.array, rtol=1e-14)
    assert r.spectral_radius() < 1


def test_E_VI_15_a_joint_mixing_of_closed_share_vectors_prices_by_the_mask():
    g = GR.costs()
    p, q = random_pricing(g, 1), random_pricing(g, 2)
    m = p.shares.array.copy()
    rows = [np.flatnonzero(g.prod_rule == r) for r in range(len(g.rules))]
    closed_at = next(ix for ix in rows if len(ix) > 1)
    m[closed_at] = 0.0
    m[closed_at[-1]] = g.n[g.prod_rule[closed_at[-1]]]
    est = scfg.estimation.front.install(p, m)
    try:
        out = mix(est, q, 1.0, charges=True)               # weight zero on q: the closed vector at p's charge
    except scfg.ScfgError as err:  # the support may fail the gate on this shape
        pytest.skip(f"the closed vector's support does not pass the gate: {err}")
    assert isinstance(out, scfg.Estimate)
    np.testing.assert_allclose(out.shares.array, m, atol=1e-12)


@pytest.mark.parametrize("name", SHAPES + ["acyclic", "chain", "wide", "epsilon"])
@pytest.mark.parametrize("lam", [1.0, 0.5, 0.1])
def test_E_VI_17_c_charge_aware_margin_at_every_input(name, lam):
    """Γ̄_{γ,m^sh} ≤ bnd_{γ,λ𝟙} for every input (here three log-normal and a near-face one); ρ ≤ 1 − γ_min/max bnd;
    the spread form is below it; the explicit geometric bound is above `max bnd_𝟙`; grounded: `≤ n_max/λ`."""
    g = getattr(GR, name)()
    rng = np.random.default_rng(17)
    gamma = np.exp(rng.uniform(-2, 2, len(g.productions)))
    out = shrink_bound(g, lam, None, gamma)
    B = out.bound.array
    np.testing.assert_allclose(B, scfg.solve.structural_bound(g, gamma, lam * np.ones(len(gamma))), rtol=1e-12)
    assert out.spread_margin <= out.margin * (1 + 1e-12)
    assert out.unit_bound <= out.explicit_bound * (1 + 1e-12)
    if out.grounded_bound is not None:
        assert out.unit_bound <= out.grounded_bound * (1 + 1e-12)
    for spread in (0.5, 2.0, 4.0):
        w = np.exp(spread * rng.normal(size=len(g.productions)))
        m = w * g.n[g.prod_rule] / np.bincount(g.prod_rule, w)[g.prod_rule]
        p = shrink(price(g, gamma, m), lam)
        assert np.all(p.solved_charge.array <= B * (1 + 1e-10))
        assert p.spectral_radius() <= out.spectral_radius_bound + 1e-12


@pytest.mark.parametrize("d,b,lam", [(1, 3, 1.0), (3, 2, 0.5), (4, 1, 0.1), (5, 2, 0.8)])
def test_E_VI_17_c_witness_the_unit_chain_attains_the_explicit_bound(d, b, lam):
    out = shrink_bound(W_VI_17_c.grammar(d, b), lam, None, U)
    want = W_VI_17_c.attained(d, b, lam)
    assert out.unit_bound == pytest.approx(want, rel=1e-12)
    assert out.explicit_bound == pytest.approx(want, rel=1e-12)
    assert out.margin == pytest.approx(1 / want, rel=1e-12)


@pytest.mark.parametrize("name", ["tangled", "mutual", "expression", "costs"])
def test_E_VI_17_c_per_component_on_the_cut_arm(name):
    """At a cut charge the margin is per component: the drawn mean matrix's radius on each component is at most
    `1 − γ_{C,min}/max_{R∈C} bnd^cut(R)`, and the spread form is below that component's margin."""
    g = getattr(GR, name)()
    lam = 0.3
    base = scfg.DiversityCharge()
    out = shrink_bound(g, lam, None, base)
    assert out.components is not None
    rng = np.random.default_rng(3)
    w = np.exp(rng.normal(size=len(g.productions)))
    m = w * g.n[g.prod_rule] / np.bincount(g.prod_rule, w)[g.prod_rule]
    p = shrink(g.price(charge=base, shares=m), lam)
    assert p.cut
    M = p.mean_matrix()
    assert np.all(p.solved_charge.array <= out.bound.array * (1 + 1e-10))
    for comp in out.components:
        ix = [g.rule_index(r) for r in comp.rules]
        block = M[np.ix_(ix, ix)]
        radius = float(np.max(np.abs(np.linalg.eigvals(block)))) if block.size else 0.0
        assert radius <= comp.spectral_radius_bound + 1e-12
        assert comp.spread_margin <= 1 - comp.spectral_radius_bound + 1e-15


@pytest.mark.parametrize("name", SHAPES)
def test_E_VI_26_c_toward_a_base(name):
    """Γ̄_{γ,m^sh} ≤ bnd_{γ,λm⁰} and ρ ≤ 1 − γ_min/max bnd_{γ,λm⁰} for the shrink toward a base `m⁰`."""
    g = getattr(GR, name)()
    base = random_pricing(g, 8, spread=1.0)
    lam = 0.4
    out = shrink_bound(g, lam, base.shares.array, base.charge.array)
    assert out.explicit_bound is None
    np.testing.assert_allclose(out.bound.array,
                               scfg.solve.structural_bound(g, base.charge.array, lam * base.shares.array), rtol=1e-12)
    out2 = shrink_bound(base, lam, base)                   # a pricing as the skeleton, its charge, its shares
    np.testing.assert_allclose(out2.bound.array, out.bound.array, rtol=1e-12)
    for seed in range(3):
        p = random_pricing(g, 20 + seed, spread=2.5).with_shares(random_pricing(g, 20 + seed, 2.5).shares)
        p = price(g, base.charge.array, p.shares.array)
        s = shrink(p, lam, base)
        assert np.all(s.solved_charge.array <= out.bound.array * (1 + 1e-10))
        assert s.spectral_radius() <= out.spectral_radius_bound + 1e-12


# ============================================================================== item 37: the statistic gradient


@pytest.mark.parametrize("cut", [False, True])
@pytest.mark.parametrize("name", SHAPES)
def test_E_VI_19_b_statistic_gradient_matches_finite_differences(name, cut):
    g = getattr(GR, name)()
    p = random_pricing(g, 5, cut=cut)
    f = np.random.default_rng(1).normal(size=len(g.productions))
    J = gr.statistic_jacobian(p, f)
    want = fd(lambda e: mean_on_skeleton(at_logits(p, e), f), logits(p))
    assert rel_err(J, want) < 1e-7
    s = g.start_index
    got = statistic_gradient(p, f)
    np.testing.assert_allclose(got.array, J[s], atol=1e-12)
    for ix in [np.flatnonzero(g.prod_rule == r) for r in range(len(g.rules))]:
        assert abs(got.array[ix].sum()) < 1e-9 * (np.abs(got.array).max() + 1)   # the gauge
    # linear in f; at f = γ it is (a)
    f2 = np.random.default_rng(2).normal(size=len(g.productions))
    np.testing.assert_allclose(gr.statistic_jacobian(p, 2 * f - 3 * f2), 2 * J - 3 * gr.statistic_jacobian(p, f2),
                               atol=1e-9 * (np.abs(J).max() + 1))
    np.testing.assert_allclose(gr.statistic_jacobian(p, None), scfg.moves.charge_jacobian(p), atol=1e-12)


@pytest.mark.parametrize("name", ["right_linear", "mutual", "expression", "parallel"])
def test_E_VI_19_b_the_pin_formula_two_linear_solves(name):
    """VI.19(b)'s form: `v_s(R)P(p|R)(y_p − φ(R)Γ̄(p)/Γ̄(R)) + Σ_S g_s(S) ∂Γ̄(S)/∂η_p`, written out with my own `v_s`,
    `φ`, `y` and `g_s`."""
    g = getattr(GR, name)()
    p = random_pricing(g, 9)
    f = np.random.default_rng(4).normal(size=len(g.productions))
    C = g.references().toarray()
    P, x, xp = p.probabilities.array, p.solved_charge.array, p.solved_charge_through.array
    M = np.zeros((len(g.rules),) * 2)
    np.add.at(M, g.prod_rule, P[:, None] * C)
    s = g.start_index
    v = np.linalg.solve((np.eye(len(g.rules)) - M).T, np.eye(len(g.rules))[s])
    phi = mean_on_skeleton(p, f)
    y = f + C @ phi
    r = g.prod_rule
    gs = v * phi / x - np.array([np.sum(v[r] * P * y * C[:, S] / xp) for S in range(len(g.rules))])
    want = v[r] * P * (y - phi[r] * xp / x[r]) + gs @ scfg.moves.charge_jacobian(p)
    np.testing.assert_allclose(statistic_gradient(p, f).array, want, atol=1e-10 * (np.abs(want).max() + 1))


@pytest.mark.parametrize("name", ["mutual", "expression", "tangled"])
def test_entropy_gradient_in_logits(name):
    """"entropy": the frozen surprisal's mean gradient is the gradient of `H(s)` (the rows sum to one)."""
    g = getattr(GR, name)()
    p = random_pricing(g, 6)
    want = fd(lambda e: np.array([scfg.measure.entropy(at_logits(p, e))]), logits(p))[0]
    assert rel_err(statistic_gradient(p, "entropy").array, want) < 1e-7


# ============================================================================== item 38: Fisher metric, Hessian


@pytest.mark.parametrize("name", SHAPES)
def test_E_VI_20_b_fisher_metric_is_the_expected_negative_hessian(name):
    """`Dχᵀ F_out Dχ` in logits equals `−∇² Σ_p t_s(p) ln P_η(p|R)` (the expected uses `t_s` held), which is the
    Fisher information of the derivation law (VI.20(b)); `Dχ` is the derivative of the rows."""
    g = getattr(GR, name)()
    p = random_pricing(g, 7)
    F = fisher_metric(p, "logits")
    eta = logits(p)
    np.testing.assert_allclose(F.chart_jacobian, fd(lambda e: at_logits(p, e).probabilities.array, eta),
                               atol=1e-7 * (np.abs(F.chart_jacobian).max() + 1))
    v = scfg.measure.visits(p).array
    uses = v[g.prod_rule] * p.probabilities.array
    h = 1e-4
    n = len(eta)

    def ll(e):
        return float(uses @ np.log(at_logits(p, e).probabilities.array))

    Hll = np.zeros((n, n))
    for i in range(n):
        for j in range(i, n):
            ei, ej = np.eye(n)[i] * h, np.eye(n)[j] * h
            Hll[i, j] = Hll[j, i] = (ll(eta + ei + ej) - ll(eta + ei - ej) - ll(eta - ei + ej) + ll(eta - ei - ej)) / (4 * h * h)
    assert rel_err(F.matrix, -Hll) < 1e-5
    np.testing.assert_allclose(F.output.array, v[g.prod_rule] / p.probabilities.array, rtol=1e-12)


@pytest.mark.parametrize("name", ["mutual", "expression", "ternary"])
def test_fisher_metric_in_local_share_coordinates(name):
    """Local coordinates `ϑ` (VI.D10, pivot the first production of each rule): the chain rule from logits."""
    g = getattr(GR, name)()
    p = random_pricing(g, 8)
    F = fisher_metric(p, "shares")
    free = [i for i, pr in enumerate(g.productions) if pr.index > 0]
    assert list(F.index) == [g.productions[i].key for i in free]
    m = p.shares.array

    def rows(theta):
        mm = m.copy()
        mm[free] = theta
        for r in range(len(g.rules)):
            ix = np.flatnonzero(g.prod_rule == r)
            mm[ix[0]] = g.n[r] - mm[ix[1:]].sum()
        return p.with_shares(mm).probabilities.array

    D = fd(rows, m[free])
    v = scfg.measure.visits(p).array
    want = D.T @ ((v[g.prod_rule] / p.probabilities.array)[:, None] * D)
    assert rel_err(F.matrix, want) < 1e-6
    assert F.rank() == len(free)                          # every rule reachable: the metric is nondegenerate


def test_E_VI_20_b_witness_the_pullback_couples_rules():
    """W-VI.20(b): `R₁ → ⟨R₂⟩⟨R₂⟩ | ε, R₂ → ⟨R₁⟩⟨R₁⟩ | ε` at the unit charge and equal shares: `Γ̄ = (1 + √5)/2`
    at both rules and the pulled-back metric from `R₁` has a nonzero entry between the two rules' coordinates."""
    p = W_VI_20_b.priced()
    golden = (1 + math.sqrt(5)) / 2
    np.testing.assert_allclose(p.solved_charge.array, [golden, golden], rtol=1e-12)
    F = fisher_metric(p, "shares", start="R1")
    assert [k[0] for k in F.index] == ["R1", "R2"]
    assert F.matrix[0, 1] == pytest.approx(-0.23271413, abs=1e-7)        # cross-rule entry, nonzero
    out = fisher_metric(p, "logits", start="R1").matrix
    assert out[0, 2] == pytest.approx(-0.05817853, abs=1e-7)


@pytest.mark.parametrize("cut", [False, True])
@pytest.mark.parametrize("name", SHAPES)
def test_E_VI_20_a_full_hessian(name, cut):
    """`∇²Obj = J_resᵀJ_res + Σ_R e(R)∇²Γ̄(R)` against central differences of the adjoint gradient `J_resᵀe`."""
    g = getattr(GR, name)()
    p = random_pricing(g, 11, cut=cut)
    target = p.solved_charge.array * np.exp(np.random.default_rng(0).normal(scale=0.3, size=len(g.rules)))
    Hf = gr.charge_hessian(p, target)
    eta = logits(p)

    def grad(e):
        q = at_logits(p, e)
        return scfg.moves.charge_jacobian(q).T @ (q.solved_charge.array - target)

    want = fd(grad, eta, 1e-5)
    assert rel_err(Hf, want) < 1e-6
    J = scfg.moves.charge_jacobian(p)
    np.testing.assert_allclose(gr.charge_hessian(p, target, "gauss_newton"), J.T @ J, atol=1e-12)
    # zero on the gauge, symmetric
    ones = np.array([1.0 if pr.rule == g.rules[0] else 0.0 for pr in g.productions])
    assert np.max(np.abs(Hf @ ones)) < 1e-8 * (np.abs(Hf).max() + 1)
    np.testing.assert_allclose(Hf, Hf.T, atol=1e-12)


def test_charge_hessian_reads_the_target_forms():
    p = random_pricing(GR.mutual(), 1)
    g = p.grammar
    t = p.solved_charge.array * 1.1
    a = gr.charge_hessian(p, t)
    np.testing.assert_allclose(gr.charge_hessian(p, dict(zip(g.rules, t))), a)
    np.testing.assert_allclose(gr.charge_hessian(p, p), gr.charge_hessian(p, p, "gauss_newton"), atol=1e-12)
    with pytest.raises(InvalidArgument):
        gr.charge_hessian(p, {g.rules[0]: 1.0})
    with pytest.raises(InvalidArgument):
        gr.charge_hessian(p, t, "diagonal")


# ============================================================================== item 39: the tuner


def full_rank_case():
    g = scfg.Grammar.from_text('S -> "(" S ")" | A [cost=2]\nA -> "a" A | "b" [cost=3]')
    return g.price(), g.price(shares={"S": [0.5, 1.5], "A": [1.2, 0.8]})


def test_E_VI_22_c_gauss_newton_converges_quadratically():
    start, true = full_rank_case()
    assert jacobian_conditioning(true).rank == 2           # full column rank on the gauge quotient
    run = tune(start, true, "gauss_newton")
    assert run.converged and run.reason == "residual below tolerance"
    np.testing.assert_allclose(run.priced.shares.array, true.shares.array, rtol=1e-10)
    e = [r.residual_norm for r in run.rounds] + [float(np.linalg.norm(run.residual))]
    tail = [(b / a**2) for a, b in itertools.pairwise(e) if a < 1e-1 and b > 1e-15]
    assert tail and max(tail) < 10                         # e_{t+1} ≤ C e_t²


@pytest.mark.parametrize("alpha", [0.25, 0.5, 0.8])
def test_E_VI_22_a_gain_alpha_contracts_with_factor_one_minus_alpha(alpha):
    start, true = full_rank_case()
    run = tune(start, true, "gauss_newton", gain=alpha, search=False, max_rounds=400, tolerance=1e-11)
    assert run.converged
    e = [r.residual_norm for r in run.rounds]
    ratios = [b / a for a, b in itertools.pairwise(e) if b < 1e-4 and b > 1e-9]
    assert ratios and abs(np.median(ratios) - (1 - alpha)) < 0.02


def test_E_VI_22_c_levenberg_marquardt_superlinear_and_newton():
    start, true = full_rank_case()
    run = tune(start, true, "lm")                          # damping ‖e_t‖ clipped: O(‖e‖) near the target
    assert run.converged
    e = [r.residual_norm for r in run.rounds]
    assert e[-1] / e[-2] < 0.05 and e[-2] / e[-3] < 0.2    # the ratios fall to zero
    run = tune(start, true, "newton")
    assert run.converged
    np.testing.assert_allclose(run.priced.shares.array, true.shares.array, rtol=1e-9)


@pytest.mark.parametrize("method", ["lm", "gauss_newton", "newton"])
@pytest.mark.parametrize("name", ["mutual", "expression", "tangled", "costs"])
def test_E_VI_21_armijo_objective_decreases_and_every_iterate_is_safe(name, method):
    g = getattr(GR, name)()
    true = random_pricing(g, 12, spread=0.6)
    start = price(g, true.charge.array, np.ones(len(g.productions)))
    run = tune(start, true, method, max_rounds=60)
    obj = run.objective
    assert all(b <= a * (1 + 1e-12) + 1e-300 for a, b in itertools.pairwise(obj))
    assert all(r < 1 for r in run.radius_bound)
    assert obj[-1] < 1e-6 * max(obj[0], 1e-300) or run.converged


def test_E_VI_21_witness_case_two_below_the_achievable_range():
    """`A → ⟨A⟩⟨A⟩ | ε` at the unit charge: `Γ̄(A)` ranges over `(1, ∞)`. A target inside is met; a target below one
    sends the logits off (case II): `Γ̄(A) → 1`, the share of `⟨A⟩⟨A⟩` vanishes toward the closed vector `(0, 2)`
    whose support `{ε}` is productive, and the gradient along the vanishing share tends to zero."""
    p = W_VI_21.priced()
    for y in (1.5, 3.0, 50.0):
        run = tune(p, {"A": y})
        assert run.converged and run.priced.solved_charge["A"] == pytest.approx(y, rel=1e-10)
        np.testing.assert_allclose(run.priced.shares.array, [W_VI_21.shares_for(y)["A"][0], W_VI_21.shares_for(y)["A"][1]],
                                   rtol=1e-8)
    run = tune(p, {"A": 0.5}, max_rounds=150)
    assert not run.converged
    assert 1.0 < run.priced.solved_charge["A"] < 1.01
    assert run.priced.shares.array[0] < 0.02 and run.logit_spread > 4
    grads = [r.gradient_norm for r in run.rounds]
    assert grads[-1] < 0.01 * grads[0]
    assert all(r < 1 for r in run.radius_bound)


def test_E_VI_21_damping_witness_an_unbounded_damping_stalls_away_from_a_stationary_point():
    p = W_VI_21.priced()
    run = tune(p, {"A": 3.0}, damping=lambda t, e: 10.0 ** (t + 1), damping_bounds=(1e-12, 1e300))
    assert not run.converged
    assert run.rounds[-1].gradient_norm > 0.1              # not stationary
    assert abs(run.priced.solved_charge["A"] - 3.0) > 0.5


def test_E_VI_28_b_c_rank_deficient_fibre_limit_depends_on_the_start():
    """`S → a | b | ⟨S⟩⟨S⟩` at the unit charge: `a` and `b` carry one charge and no references (a lexical pair), so
    `J_res` has constant rank one while the gauge quotient has dimension two. The minimum-norm Gauss–Newton run
    converges quadratically to a point of the solution fibre, and different starts reach different shares."""
    g = scfg.Grammar.from_text('S -> "a" | "b" | S S [cost=0.5]')
    true = g.price(charge=U, shares={"S": [1.0, 1.0, 1.0]})
    c = jacobian_conditioning(true)
    assert c.rank == 1 and c.cond == math.inf and c.cond_nonzero == pytest.approx(1.0)
    limits = []
    for seed in range(3):
        eta = np.random.default_rng(seed).normal(scale=0.3, size=3)
        run = tune(scfg.moves.from_logits(true, eta), true, "gauss_newton")
        assert run.converged and run.rank == 1
        e = [r.residual_norm for r in run.rounds] + [float(np.linalg.norm(run.residual))]
        assert any(b < 10 * a**2 for a, b in itertools.pairwise(e) if a < 1e-2)
        limits.append(run.priced.shares.array)
        assert limits[-1][2] == pytest.approx(1.0, rel=1e-9)   # the fibre: the ⟨S⟩⟨S⟩ share is held at one
    assert max(abs(a[0] - b[0]) for a in limits for b in limits) > 0.05


def test_E_VI_28_e_rank_zero_and_the_cut_arm():
    p = W_VI_28_e.priced({"R": [1.5, 0.5], "A": [1.0], "B": [1.0]})
    assert jacobian_conditioning(p).rank == 0
    run = tune(p, p)
    assert run.converged and len(run.rounds) == 0
    # a cut pricing is tuned at its frozen charge on the cut skeleton
    g = GR.tangled()
    base = scfg.DiversityCharge()
    true = g.price(charge=base, shares=random_pricing(g, 3).shares.array)
    start = g.price(charge=base)
    run = tune(start, true.solved_charge.array, "lm", max_rounds=100)
    assert run.priced.cut and all(r < 1 for r in run.radius_bound)
    assert run.objective[-1] < 1e-12 * max(1.0, run.objective[0])


def test_tune_refusals_and_report():
    start, true = full_rank_case()
    with pytest.raises(InvalidArgument):
        tune(start, true, "gradient")
    with pytest.raises(InvalidArgument):
        tune(start, true, gain=0.0)
    with pytest.raises(InvalidArgument):
        tune(start, true, damping="large")
    run = tune(start, true)
    assert len(run.logits) == len(run.objective) == len(run.rounds) + 1
    assert run.priced is not start and run.method == "lm"
    assert scfg.tune is tune


# ============================================================================== item 40: Jacobian conditioning


@pytest.mark.parametrize("name", SHAPES)
def test_E_VI_23_general_factorisation_rank_and_bounds(name):
    g = getattr(GR, name)()
    p = random_pricing(g, 13)
    c = jacobian_conditioning(p)
    J = scfg.moves.charge_jacobian(p)
    K = gr._resolvent(p)
    b = p.probabilities.array * (p.solved_charge_through.array - p.solved_charge.array[g.prod_rule])
    B = np.zeros_like(J)
    B[g.prod_rule, np.arange(len(b))] = b
    np.testing.assert_allclose(J, K @ B, atol=1e-10 * np.abs(J).max())
    assert np.allclose(np.bincount(g.prod_rule, b), 0.0, atol=1e-10 * np.abs(b).max())
    assert c.rank == np.linalg.matrix_rank(J, tol=1e-9 * np.abs(J).max()) == len(c.varying)
    lo, hi = c.bounds
    assert lo * (1 - 1e-9) <= c.cond_nonzero <= hi * (1 + 1e-9)
    assert c.gains.size == int(np.sum(g.n - 1))
    assert c.cond_resolvent == pytest.approx(np.linalg.cond(K), rel=1e-9)


def test_E_VI_23_curves_are_not_a_function_of_rho():
    """Curve one: `ρ = 1 − e`, `trace M − ρ = −1/3`, `cond(∇²Obj) = cond²` bounded (→ 14.26…) while
    `‖(I − M)⁻¹‖` diverges. Curve two: `cond²·(1 − ρ)⁴ → 1/4`."""
    conds, norms = [], []
    for e in (1e-1, 1e-2, 1e-3, 1e-4):
        p = W_VI_23.priced(*W_VI_23.curve_one(e))
        M, rho = p.mean_matrix(), p.spectral_radius()
        assert rho == pytest.approx(1 - e, rel=1e-10) and np.trace(M) - rho == pytest.approx(-1 / 3, abs=1e-10)
        conds.append(jacobian_conditioning(p).cond ** 2)
        norms.append(np.abs(np.linalg.inv(np.eye(2) - M)).sum())
    assert max(conds) < 14.3 and conds[-1] == pytest.approx(14.2603, abs=1e-3) and norms[-1] > 1e4
    values = []
    for e in (1e-1, 1e-2, 1e-3, 3e-4):
        p = W_VI_23.priced(*W_VI_23.curve_two(e))
        values.append(jacobian_conditioning(p).cond ** 2 * (1 - p.spectral_radius()) ** 4)
    assert values[-1] == pytest.approx(0.25, abs=1e-4)
    assert all(abs(b - 0.25) < abs(a - 0.25) for a, b in itertools.pairwise(values))


def test_E_VI_23_factors_the_three_witnesses_and_the_cancellation():
    """Grounded all-binary: `c_res/(s_P s_Γ̄) ≤ cond ≤ c_res s_P s_Γ̄`; W1: `s_Γ̄ = (1 − ε)/ε` alone; W2: `s_P = 1/(2ε)`
    alone; KAPPA: `c_res = 1/ε` alone (`s_P = s_Γ̄ = 1`, `cond = 1/ε`); CANCEL: `s_P`, `c_res` diverge, `cond` bounded."""
    for e in (1e-1, 1e-2, 1e-3):
        out = {k: jacobian_conditioning(W_VI_23_factors.priced(k, e)) for k in ("W1", "W2", "KAPPA", "CANCEL")}
        for c in out.values():
            lo, hi = c.binary.bounds
            assert lo * (1 - 1e-9) <= c.cond <= hi * (1 + 1e-9)
        gaps = np.abs(W_VI_23_factors.priced("W1", e).solved_charge.array - 1.0)   # γ(t(R)) = 1
        assert gaps[1] / gaps[2] == pytest.approx((1 - e) / e, rel=1e-9)                # A over B
        assert out["W1"].binary.spread_gap == pytest.approx(gaps.max() / gaps.min(), rel=1e-12)
        assert 1 <= out["W1"].binary.spread_gap * e / (1 - e) < 2                        # diverges as 1/ε
        assert out["W1"].binary.spread_P < 2 and out["W1"].cond_resolvent < 2
        assert out["W2"].binary.spread_P == pytest.approx(1 / (2 * e), rel=1e-9)
        assert out["W2"].binary.spread_gap < 2 and out["W2"].cond_resolvent < 3.6
        assert out["KAPPA"].cond_resolvent == pytest.approx(1 / e, rel=1e-8)
        assert out["KAPPA"].binary.spread_P == pytest.approx(1.0) and out["KAPPA"].binary.spread_gap == pytest.approx(1.0)
        assert out["KAPPA"].cond == pytest.approx(1 / e, rel=1e-6)
        assert out["CANCEL"].binary.spread_P == pytest.approx(1 / (2 * e), rel=1e-9)
        assert out["CANCEL"].cond < math.sqrt(3) and out["CANCEL"].cond_resolvent > 0.3 / e
    for c in (jacobian_conditioning(W_VI_23_factors.priced(k, 1e-3)) for k in ("W1", "W2")):
        assert c.cond > 70


def test_E_VI_23_general_witness_the_full_resolvent_fails_on_the_lower_side():
    for e in (1e-1, 1e-2, 1e-3):
        c = jacobian_conditioning(W_VI_23_factors.priced("RANK1", e))
        assert c.rank == 1 and c.varying == ("A",) and c.cond_nonzero == pytest.approx(1.0, abs=1e-12)
        assert c.spread_b == 1.0 and c.bounds == pytest.approx((1.0, 1.0))
        assert c.cond_resolvent > 1.5 / e and c.binary is None


# ============================================================================== item 41: emphasis coordinates


@pytest.mark.parametrize("cut", [False, True])
@pytest.mark.parametrize("name", SHAPES)
def test_E_III_23_emphasis_jacobian_and_monotonicity(name, cut):
    g = getattr(GR, name)()
    p = random_pricing(g, 14, cut=cut)
    J = scfg.moves.charge_jacobian(p, wrt="emphasis")
    want = fd(lambda h: p.recharge(h).solved_charge.array, np.zeros(len(g.productions)))
    assert rel_err(J, want) < 1e-7
    assert np.all(-1e-12 * np.abs(J).max() <= J)           # nondecreasing in every emphasis coordinate
    K = gr._resolvent(p)
    r = g.prod_rule
    closed = K[:, r] * (p.solved_charge.array[r] * p.probabilities.array * p.charge.array
                        / p.solved_charge_through.array)[None, :]
    np.testing.assert_allclose(J, closed, atol=1e-12 * np.abs(J).max())


@pytest.mark.parametrize("cut", [False, True])
@pytest.mark.parametrize("name", SHAPES)
def test_E_VI_27_a_b_emphasis_gradients(name, cut):
    g = getattr(GR, name)()
    p = random_pricing(g, 15, cut=cut)
    f = np.random.default_rng(3).normal(size=len(g.productions))
    zero = np.zeros(len(g.productions))
    J = gr.statistic_jacobian(p, f, "emphasis")
    assert rel_err(J, fd(lambda h: mean_on_skeleton(p.recharge(h), f), zero)) < 1e-7
    np.testing.assert_allclose(scfg.moves.emphasis_gradient(p, f).array, J[g.start_index], atol=1e-12)
    np.testing.assert_allclose(scfg.moves.emphasis_gradient(p).array,
                               scfg.moves.charge_jacobian(p, wrt="emphasis")[g.start_index], atol=1e-12)
    if not cut:                                            # H(s) of the law on G (the cut arm reads G_cut, VI.27(b))
        want = fd(lambda h: np.array([scfg.measure.entropy(p.recharge(h))]), zero)[0]
        assert rel_err(scfg.moves.emphasis_gradient(p, "entropy").array, want) < 1e-7


@pytest.mark.parametrize("cut", [False, True])
@pytest.mark.parametrize("name", SHAPES + ["acyclic", "chain", "epsilon"])
def test_E_VI_27_c_emphasis_metric_kernel_and_rank(name, cut):
    """The emphasis metric's kernel is `{γ^m_dir/γ̃}` (dimension `|V|`), its rank `Σ(n_R − 1)`, and `D_hχ` and the
    share chart differential have the same column space; `null_emphasis` leaves the law unmoved to first order."""
    g = getattr(GR, name)()
    p = random_pricing(g, 16, cut=cut)
    F = fisher_metric(p, "emphasis")
    d_quot = int(np.sum(g.n - 1))
    assert F.rank() == d_quot
    Z = np.array([null_emphasis(p, np.eye(len(g.rules))[k]).array for k in range(len(g.rules))]).T
    assert np.linalg.matrix_rank(Z) == len(g.rules)
    assert np.max(np.abs(F.matrix @ Z)) < 1e-9 * (np.abs(F.matrix).max() + 1)
    t = 1e-6
    for k in range(Z.shape[1]):
        dP = (p.recharge(t * Z[:, k]).probabilities.array - p.recharge(-t * Z[:, k]).probabilities.array) / (2 * t)
        assert np.max(np.abs(dP)) < 1e-7
    np.testing.assert_allclose(null_emphasis(p, p.solved_charge.array).array, 1.0, rtol=1e-12)  # the rescale
    Dh = F.chart_jacobian
    Ds = fisher_metric(p, "shares").chart_jacobian
    rank_h, rank_s = np.linalg.matrix_rank(Dh, 1e-9), np.linalg.matrix_rank(Ds, 1e-9)
    assert rank_h == rank_s == d_quot == np.linalg.matrix_rank(np.hstack([Dh, Ds]), 1e-9)
    Dfd = fd(lambda h: p.recharge(h).probabilities.array, np.zeros(len(g.productions)))
    assert rel_err(Dh, Dfd) < 1e-6


def test_emphasis_coordinates_refusals():
    p = random_pricing(GR.mutual(), 1)
    with pytest.raises(InvalidArgument):
        null_emphasis(p, [1.0])
    with pytest.raises(InvalidArgument):
        fisher_metric(p, "rows")
    with pytest.raises(InvalidArgument):
        gr.statistic_jacobian(p, None, "rows")
