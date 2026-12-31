"""SOLVE: the fixed point, bottom-up = global, Newton = plain iteration, warm starts, certificates."""

import numpy as np
import pytest

from grammars import BATTERY, branching, chain, expression
from scfg import ComponentCharge, Grammar, GrammarError, InvalidArgument, Ref, SolveFailed, solve


def random_shares(g, rng):
    m = rng.uniform(0.2, 1.0, len(g.productions))
    totals = np.bincount(g.prod_rule, m)
    return m * g.n[g.prod_rule] / totals[g.prod_rule]


def random_charge(g, rng):
    return rng.uniform(0.3, 4.0, len(g.productions))


@pytest.mark.parametrize("make", BATTERY)
def test_fixed_point_at_random_charge_and_shares(make):
    rng = np.random.default_rng(0)
    g = make()
    gamma, m = random_charge(g, rng), random_shares(g, rng)
    result = solve.solve(g, gamma, m)
    system = solve.global_system(g, gamma, m)
    assert np.allclose(solve.operator(system, result.solved_charge), result.solved_charge, rtol=1e-12)
    assert result.residual < 1e-12
    assert np.all(result.solved_charge >= gamma.min())  # the floor γ_min ≤ Γ̄ (I.10(b))


@pytest.mark.parametrize("make", BATTERY)
def test_bottom_up_equals_global(make):
    rng = np.random.default_rng(1)
    g = make()
    gamma, m = random_charge(g, rng), random_shares(g, rng)
    assert np.allclose(solve.solve(g, gamma, m).solved_charge, solve.solve_global_oracle(g, gamma, m), rtol=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_newton_and_plain_iteration_agree(make):
    g = make()
    gamma, m = 1 + g.cost, np.ones(len(g.productions))
    system = solve.global_system(g, gamma, m)
    plain, _ = solve.fair_iteration(system, np.zeros(len(g.rules)), eps=1e-13 * gamma.min())
    assert np.allclose(plain, solve.solve(g, gamma, m).solved_charge, rtol=1e-9)


def test_stopping_tolerance_must_be_below_least_charge():
    g = branching()
    system = solve.global_system(g, np.array([2.0, 0.5]), np.ones(2))
    with pytest.raises(ValueError):
        solve.fair_iteration(system, np.zeros(1), eps=0.5)


@pytest.mark.parametrize("make", BATTERY)
def test_warm_starts_converge_to_the_same_point(make):
    g = make()
    gamma, m = 1 + g.cost, np.ones(len(g.productions))
    gbar = solve.solve(g, gamma, m).solved_charge
    for start in (gbar * 3, gbar * 0.3, gbar, np.full(len(gbar), 1e6), np.zeros(len(gbar))):
        assert np.allclose(solve.solve(g, gamma, m, warm_start=start).solved_charge, gbar, rtol=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_rescaling_the_charge_rescales_expected_charge(make):
    g = make()
    gamma, m = 1 + g.cost, np.ones(len(g.productions))
    gbar = solve.solve(g, gamma, m).solved_charge
    for lam in (1e-3, 7.0, 1e5):
        assert np.allclose(solve.solve(g, lam * gamma, m).solved_charge, lam * gbar, rtol=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_certificates(make):
    g = make()
    gamma, m = 1 + g.cost, np.ones(len(g.productions))
    gbar = solve.solve(g, gamma, m).solved_charge
    system = solve.global_system(g, gamma, m)
    B = solve.structural_bound(g, gamma, m)
    assert np.all(gbar <= B * (1 + 1e-12)) and solve.is_supersolution(system, B)
    assert solve.is_supersolution(system, 2 * gbar) and not solve.is_supersolution(system, 0.5 * gbar)


@pytest.mark.parametrize("left", [1.9, 1.999, 1.99999])
def test_close_to_the_face(left):
    """S → S S | a as the shares approach the face (2, 0): Γ̄(S) grows without bound and is still solved."""
    g = branching()
    result = solve.solve(g, np.ones(2), np.array([left, 2 - left]))
    assert result.residual < 1e-12 and result.solved_charge[0] > 1 / (2 - left)


def test_long_chain_of_components():
    text = "\n".join(f'R{i} -> "a" R{i} | R{i} R{i} | R{i + 1}' for i in range(60)) + '\nR60 -> "z"'
    g = Grammar.from_text(text)
    result = solve.solve(g, np.ones(len(g.productions)), np.ones(len(g.productions)))
    assert result.residual < 1e-12


class BelowMean(ComponentCharge):
    """Test-only component charge: 1 + the mean solved charge of the rules a production references
    below its component (1 when it references none)."""

    def of_component(self, grammar, component, below):
        rows = np.flatnonzero(np.isin(grammar.prod_rule, component))
        out = []
        for p in rows:
            refs = [s for s in np.flatnonzero(grammar.C[p]) if s not in component]
            out.append(1.0 + (np.mean(below.solved_charge[refs]) if refs else 0.0))
        return np.array(out)


@pytest.mark.parametrize("make", [chain, expression])
def test_component_charge_hook_equals_the_solve_at_its_frozen_charge(make):
    """I.26(b): the assembled result is one solve of the cut skeleton at the assembled charge."""
    g = make()
    m = np.ones(len(g.productions))
    assembled = solve.solve(g, BelowMean(), m)
    assert np.all(np.isfinite(assembled.charge)) and np.all(assembled.charge > 0)
    assert np.allclose(solve.solve(g, assembled.charge, m, cut=True).solved_charge, assembled.solved_charge, rtol=1e-12)
    assert np.allclose(solve.solve_global_oracle(g, assembled.charge, m, cut=True), assembled.solved_charge, rtol=1e-10)


class Broken(ComponentCharge):
    def of_component(self, grammar, component, below):
        return -np.ones(int(np.isin(grammar.prod_rule, component).sum()))


def test_component_charge_is_checked_positive():
    with pytest.raises(GrammarError):
        solve.solve(chain(), Broken(), np.ones(len(chain().productions)))


# -- inputs that are easy to get wrong -----------------------------------------------------------


def random_cyclic_grammar(rng):
    """t3: one to four rules, each with an exit, random multi-references and a cycle through all."""
    k = rng.integers(1, 5)
    names = [f"R{i}" for i in range(k)]
    rules = {}
    for i, name in enumerate(names):
        alts = [["t"]]
        for _ in range(rng.integers(1, 4)):
            alts.append([Ref(names[rng.integers(k)]) for _ in range(rng.integers(1, 4))])
        alts.append([Ref(names[(i + 1) % k])])
        rules[name] = alts
    return Grammar(rules)


def test_wide_charges_and_small_shares_are_solved_to_the_tolerance():
    """Charges over 1e±8 and shares down to 1e-6: no coordinate is held back. Every Γ̄ is verified and equals the global solve."""
    rng = np.random.default_rng(1)
    for trial in range(400):
        g = random_cyclic_grammar(rng)
        gamma = 10.0 ** rng.uniform(-8, 8, len(g.productions))
        m = 10.0 ** rng.uniform(-6, 0, len(g.productions))
        m *= g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
        result = solve.solve(g, gamma, m)
        assert result.residual <= 1e-10, trial
        assert np.allclose(solve.solve_global_oracle(g, gamma, m), result.solved_charge, rtol=1e-8), trial


def test_unscaled_newton_coordinate_is_not_frozen():
    """A coordinate eight orders below the others is solved, not clamped."""
    g = Grammar.from_text('S -> A B\nA -> A A | "a"\nB -> "b" B | A')
    gamma = 10.0 ** np.random.default_rng(0).uniform(-8, 8, len(g.productions))
    m = np.ones(len(g.productions))
    gbar_global = solve.solve_global_oracle(g, gamma, m)
    gbar = solve.solve(g, gamma, m).solved_charge
    assert np.allclose(gbar_global, gbar, rtol=1e-12)
    assert solve.residual(solve.global_system(g, gamma, m), gbar_global) < 1e-14


def test_an_unsettled_newton_iteration_raises():
    """max_newton exhausted is SolveFailed, never a silent return."""
    system = solve.global_system(branching(), np.ones(2), np.ones(2))
    with pytest.raises(SolveFailed):
        solve.newton_descent(system, np.array([1e12]), max_newton=2)


def test_an_unverified_expected_charge_is_never_returned(monkeypatch):
    """A Γ̄ whose residual exceeds the tolerance raises SolveFailed."""
    monkeypatch.setattr(solve, "newton_descent", lambda sys, x, rtol, max_newton: (x * 1.5, 1))
    with pytest.raises(SolveFailed):
        solve.solve(branching(), np.ones(2), np.ones(2))


@pytest.mark.parametrize("eps", [1e-6, 1e-9, 1e-12])
def test_near_face_linear_rule_starts_from_the_structural_bound(eps):
    """B → b B | c at shares (2 − ε, ε): Newton from B, no epochs."""
    g = Grammar.from_text('B -> "b" B | "c"')
    result = solve.solve(g, np.ones(2), np.array([2 - eps, eps]))
    assert result.epochs == 0 and result.newton_steps <= 60
    assert result.solved_charge[0] == pytest.approx(np.sqrt(2 / eps), rel=1e-3)


@pytest.mark.parametrize("eps,exit_charge", [(1e-2, 1e8), (1e-3, 1e8), (0.5, 1e12), (1e-4, 1e10)])
def test_expensive_exit_near_the_face(eps, exit_charge):
    """From the structural start Newton's method needs no epochs (a climb from below takes hundreds of thousands)."""
    g = Grammar.from_text('B -> "b" B | A\nA -> "a"')
    p = g.price(charge=np.array([1.0, 1.0, exit_charge]), shares={"B": [2 - eps, eps]})
    assert p.solution.epochs == 0 and p.solution.newton_steps <= 80
    assert p.solution.residual <= 1e-14


def test_branching_faces_are_solved():
    """S → A B with A, B at the face."""
    g = Grammar.from_text('S -> A B\nA -> A A | "a"\nB -> "b" B | A')
    m = np.array([1.0, 2 - 1e-12, 1e-12, 2 - 1e-12, 1e-12])
    result = solve.solve(g, 1 + g.cost, m)
    assert result.residual <= 1e-14 and result.epochs == 0
    # Γ̄(B) to 60 digits by bisection; at this face Γ̄ is conditioned like 1e12, so only the leading
    # digits are determined by the floats (both solves have residual ~1e-16)
    assert result.solved_charge[2] == pytest.approx(2000059267642.319, rel=1e-3)
    assert np.allclose(solve.solve_global_oracle(g, 1 + g.cost, m), result.solved_charge, rtol=1e-3)


def test_climb_finds_a_start_when_the_bound_overflows(monkeypatch):
    """Without a finite structural bound the start comes from fair iteration (I.10(c))."""
    monkeypatch.setattr(solve, "system_bound", lambda sys: None)
    for make in BATTERY:
        g = make()
        gamma, m = 1 + g.cost, np.ones(len(g.productions))
        gbar = solve.solve(g, gamma, m).solved_charge
        assert solve.residual(solve.global_system(g, gamma, m), gbar) <= 1e-10


@pytest.mark.parametrize("scale", [1e-200, 1e200])
def test_rescale_at_extreme_scales(scale):
    """No overflow in the tangent; the output is unchanged and Γ̄ scales."""
    g = Grammar.from_text('S -> S S | "a" | "b" S')
    m = np.array([1.5, 1.0, 0.5])
    p = g.price(shares=m)
    q = g.price(charge=np.full(3, scale), shares=m)
    assert np.allclose(q.probabilities.array, p.probabilities.array, rtol=0, atol=1e-15)
    assert q.solved_charge["S"] / scale == pytest.approx(p.solved_charge["S"], rel=1e-14)


def test_upper_bound_factor_is_honest():
    """A state above Γ̄ certifies factor one; Γ̄ itself certifies a factor just above one."""
    g = branching()
    system = solve.global_system(g, np.ones(2), np.ones(2))
    gbar = solve.solve(g, np.ones(2), np.ones(2)).solved_charge
    assert solve.upper_bound_factor(system, 2 * gbar) == 1.0
    assert 1.0 <= solve.upper_bound_factor(system, gbar) < 1 + 1e-12
    assert solve.upper_bound_factor(system, 0.5 * gbar) > 1.5  # a subsolution: Γ̄ is not below it


def test_stopping_rule_halts_on_a_productive_skeleton():
    """The I.D7 stopping rule at γ_min/2 halts from zero (I.10(d))."""
    system = solve.global_system(chain(), np.ones(len(chain().productions)), np.ones(len(chain().productions)))
    assert solve.stopping_rule(system, 0.5) is not None
    assert solve.stopping_rule(system, 0.5, max_epochs=1) is None


def test_epochs_are_the_unit():
    """III.D7: "An *epoch* is an interval of times in which every rule is updated at least once"; a synchronous pass
    is one. `SolveResult.epochs`, `Certificate.stopping_epochs` and `max_epochs` name it."""
    g = branching()
    p = g.price()
    cert = p.certificate(max_epochs=1000)
    assert cert.stopping_epochs is not None
    system = solve.global_system(g, p.charge.array, p.shares.array)
    assert solve.stopping_rule(system, 0.5, max_epochs=1000) == solve.fair_iteration(
        system, np.zeros(system.size), 0.5, max_epochs=1000)[1]
    assert p.solution.epochs >= 0


def _my_phi(g, gamma, m, x):
    """Φ(x)(R) = n_R / Σ_p m_p / (γ(p) + Σ_S c_p(S) x(S)), written here from I.D7."""
    through = gamma + np.asarray(g.C, dtype=float) @ x
    return g.n / np.bincount(g.prod_rule, m / through, minlength=len(g.n))


@pytest.mark.parametrize("make", BATTERY)
def test_share_step_tangent_margin_predictor_and_explicit_radius(make):
    """III.19(e), III.19(e)′: "θ := min_R k(R)/Γ̄(R) ∈ (0, 1] ... k = Γ̄ − JΓ̄ = Φ^lin_Γ̄(0) the tangent constant ... θ ≥ υ_min";
    "the first-order predictor x_pred := Γ̄ + dΓ̄ (III.20 along dm = m′ − m, one linear solve with I − J)"; and
    "Whenever 64 (1 + a) r² ≤ a θ², i.e. r ≤ (θ/8)·√(a/(1 + a)), the inflated predictor (1 + a)·x_pred passes the
    supersolution test Φ_{γ,m′}(x) ≤ x at (γ, m′) (m′ need not be normalised)". My θ from a finite-difference Jacobian of
    my own Φ; my predictor from a central difference of the library's re-solves in m; the check by my own Φ."""
    rng = np.random.default_rng(19)
    g = make()
    gamma, m = random_charge(g, rng), random_shares(g, rng)
    x = solve.solve(g, gamma, m).solved_charge
    h = 1e-6
    J = np.column_stack([(_my_phi(g, gamma, m, x + h * x[j] * e) - _my_phi(g, gamma, m, x - h * x[j] * e))
                         / (2 * h * x[j]) for j, e in enumerate(np.eye(len(x)))])
    theta = float(np.min((x - J @ x) / x))
    upsilon_min = float(np.min(_my_phi(g, gamma, m, np.zeros(len(x))) / x))
    direction = rng.uniform(-1.0, 1.0, len(m))
    for a in (0.01, 1.0):
        r = theta / 8 * np.sqrt(a / (1 + a))
        m_new = m * (1 + r * direction)  # not normalised: |m′_p − m_p| ≤ r m_p
        step = solve.share_step(g, gamma, m, x, m_new)
        assert step.tangent_margin == pytest.approx(theta, rel=1e-6, abs=1e-9)
        assert upsilon_min - 1e-9 <= step.tangent_margin <= 1.0
        assert step.radius(a) == pytest.approx(r, rel=1e-6) and step.within(a * 1.0001)
        y = (1 + a) * step.predictor
        assert np.all(_my_phi(g, gamma, m_new, y) <= y)
        assert step.start(a) is not None
    # first order: the predictor's error against the re-solve is second order in the step
    errors = []
    for t in (1e-2, 1e-3):
        m_new = m * (1 + t * direction)
        exact = solve.solve(g, gamma, m_new).solved_charge
        lo, hi = solve.solve(g, gamma, m * (1 - 1e-5 * direction)).solved_charge, \
            solve.solve(g, gamma, m * (1 + 1e-5 * direction)).solved_charge
        mine = x + t * (hi - lo) / 2e-5
        pred = solve.share_step(g, gamma, m, x, m_new).predictor
        assert np.allclose(pred, mine, rtol=10 * t * t + 1e-6)
        errors.append(np.max(np.abs(pred - exact) / exact))
    assert errors[1] <= errors[0] / 30 + 1e-12


def test_share_step_refuses_what_it_cannot_read():
    g = branching()
    x = g.price().solved_charge.array
    one = np.ones(len(g.productions))
    with pytest.raises(InvalidArgument):
        solve.share_step(g, one, one, x, np.zeros(len(one)))
    with pytest.raises(InvalidArgument):
        solve.share_step(g, one, one, x, one).radius(0.0)


@pytest.mark.parametrize("make", BATTERY)
def test_a_charge_supplied_with_error_moves_the_fixed_point_and_rows_by_the_band(make):
    """III.18(d) at one layer (a cut solve: no component reads another's charge): "Let the layer's charge be supplied
    as γ̂ with (1−ε)γ ≤ γ̂ ≤ (1+ε)γ ... Then the layer's fixed point at γ̂ lies in [(1−ε)Γ̄, (1+ε)Γ̄] ...; its rows lie
    within the factor (1+ε)/(1−ε) of the exact rows" — the claim the Diversity certificate's `charge_error` and
    `row_error_factor` rest on."""
    rng = np.random.default_rng(31)
    g = make()
    gamma, m = random_charge(g, rng), random_shares(g, rng)
    exact = g.price(charge=gamma, shares=m)
    for eps in (1e-6, 1e-2, 0.3):
        noisy = gamma * (1 + eps * rng.uniform(-1, 1, len(gamma)))
        for cut in (False, True):
            a = solve.solve(g, gamma, m, cut=cut).solved_charge
            b = solve.solve(g, noisy, m, cut=cut).solved_charge
            assert np.all(b >= (1 - eps) * a * (1 - 1e-12)) and np.all(b <= (1 + eps) * a * (1 + 1e-12))
        P, Q = exact.probabilities.array, g.price(charge=noisy, shares=m).probabilities.array
        factor = (1 + eps) / (1 - eps) * (1 + 1e-12)
        assert np.all(P * factor >= Q) and np.all(P / factor <= Q)
