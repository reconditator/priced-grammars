"""G10 - the solver's rates and certificates.

Guarantee G10 (quoted):

    "Fair iteration converges at the global linear rate `1 − υ_min` (III.D8; warm starts included); Newton and policy
    iteration from any supersolution converge to `Γ̄` with their rate and one-bit-per-iteration bounds; … the
    supersolution certificate bounds `Γ̄`; no certificate of bounded depth can certify the one-bit bound on every
    admissible grammar; the stopping rule with tolerance in `(0, γ_min)` is sound; a Newton step from any trial
    state with `ρ(D_x) < 1` gives a supersolution."

(Chapter 5: III.2, III.3, III.5-III.12, III.14; the stopping rule is I.10(d); the operator and its tangent are I.D7.)

Everything is checked against MY OWN operator written from the formulas (the charged operator
`Phi(x)(R) = n_R / sum_p m_p / γ_x(p)`, `γ_x(p) = gamma_p + sum_S c_p(S) x(S)`; the tangent map
`D_x(R,S) = (Phi(x)(R)^2 / n_R) sum_p m_p c_p(S) / γ_x(p)^2`, `Φ^lin_x(0)` the same with `gamma_p`; the Newton-policy step
`x⁺ = (I - D_x)^{-1} Φ^lin_x(0)`; my own fixed-point solve), on the battery at random charges and shares, and on the hand-built
witnesses W-III.3, W-III.8 and W-III.11 (dense `System`s of `scfg.solve`). The iterations and steps that the bounds are
read on are the package's (`scfg.solve.operator`, `tangent`, `newton_step`); the fixed point they are read against, and
the test of a supersolution, are my own. The library is read, besides, through
`PricedGrammar.certificate()`, `scfg.solve.solve`, `newton_step`, `newton_descent`, `certified_start`, `stopping_rule`,
`fair_iteration`, `upper_bound_factor`, `structural_bound` (documented by `help(scfg.solve)`).

Here the certificate frame (III.D10: the profile Psi_2, the depth-K test and its slack) and depth_max (I.D1) are
written in my own oracle from the Lean definitions; III.14(b)'s witness (depth two defeated on a two-rule grammar) and
III.10(d)'s step count from the library's structural bound are tested on it. III.14(a) (`PricedGrammars.Book.ChapterIII.exists_charged_bounded_depth_defeated`, the family
defeating every depth K) is checked member by member in `test_g10_bounded_depth.py`, against the library's own frame
`certificate.depth_test`.
"""

import itertools
import math

import numpy as np
import oracle as O
import pytest

import scfg
import scfg.solve as S
from scfg.certificate import depth_test
from scfg.certify import certify_radius
from scfg.linear import resolvent_solve

slow = pytest.mark.slow
RTOL = 1e-9


# ------------------------------------------------------------------------------------------------ my oracle
def dense(C):
    return np.asarray(C.toarray() if hasattr(C, "toarray") else C, dtype=float)


class Sys:
    """gamma, m over productions; C[p, R] reference counts; n per rule; rule[p] the rule of production p."""

    def __init__(self, gamma, C, m, n, rule):
        self.gamma, self.C, self.m = np.asarray(gamma, float), dense(C), np.asarray(m, float)
        self.n, self.rule = np.asarray(n, float), np.asarray(rule)
        nR, nP = len(self.n), len(self.gamma)
        self.Ind = np.zeros((nR, nP))
        self.Ind[self.rule, np.arange(nP)] = 1.0

    def lib(self):
        return S.System(self.gamma, self.C, self.m, self.n, self.rule)

    def scaled(self, lam):
        return Sys(lam * self.gamma, self.C, self.m, self.n, self.rule)


def from_grammar(g, gamma, m):
    return Sys(gamma, g.C, m, g.n, g.prod_rule)


def through(s, x):
    return s.gamma + s.C @ x


def phi_mine(s, x):
    return s.n / (s.Ind @ (s.m / through(s, x)))


def tangent_mine(s, x):
    ph, gamma_x = phi_mine(s, x), through(s, x)
    f = ph ** 2 / s.n
    D = f[:, None] * (s.Ind @ ((s.m / gamma_x ** 2)[:, None] * s.C))
    k = f * (s.Ind @ (s.m * s.gamma / gamma_x ** 2))
    return D, k


def rho(A):
    return float(np.max(np.abs(np.linalg.eigvals(A)))) if A.size else 0.0


def newton_mine(s, x):
    """x⁺ = (I - D_x)^{-1} Φ^lin_x(0), or None where rho(D_x) >= 1."""
    D, k = tangent_mine(s, x)
    if rho(D) >= 1.0:
        return None
    return np.linalg.solve(np.eye(len(x)) - D, k)


# the package's operator, tangent map and Newton-policy step: the iterations below run on these, and are held against the
# bounds at MY fixed point, with a supersolution told by MY operator
def phi(s, x):
    return S.operator(s.lib(), x)


def tangent(s, x):
    D, k = S.tangent(s.lib(), x)
    return dense(D), k


def newton(s, x):
    return S.newton_step(s.lib(), x)


def is_super(s, x, tol=1e-12):
    return bool(np.all(phi_mine(s, x) <= x * (1 + tol)))


def fixed_point(s):
    """Picard epochs from 0 until concavity certifies kappa*y is a supersolution (kappa = max Phi(0)/(Phi(0) - (Phi(y)-y))
    over the rules), then Newton-policy steps."""
    nR = len(s.n)
    x = np.zeros(nR)
    ph0 = phi_mine(s, x)
    for _ in range(20000):
        y = phi_mine(s, x)
        gap = phi_mine(s, y) - y
        den = ph0 - gap
        if np.all(den > 0.5 * ph0):
            kappa = max(1.0, float(np.max(ph0 / den))) * (1 + 1e-12)
            x = kappa * y
            break
        x = y
    for _ in range(4000):
        z = newton_mine(s, x)
        if z is None:
            break
        done = np.max(np.abs(z - x) / z) < 1e-15
        x = z
        if done:
            break
    assert np.max(np.abs(phi_mine(s, x) - x) / x) < 1e-12
    return x


def rel(a, b):
    return float(np.max(np.abs(a - b) / np.maximum(np.abs(b), 1e-300)))


def instance(g, seed):
    rng = np.random.default_rng(seed)
    gamma, m = O.random_charge(g, rng, 0.2, 5.0), O.random_shares(g, rng, 1.0)
    s = from_grammar(g, gamma, m)
    return s, fixed_point(s), rng


def delta_of(s, gbar):
    return float(s.gamma.min() / gbar.max())


def tol_for(gbar):
    return 1e-9 * gbar


def a_supersolution(s, gbar, rng):
    """A random supersolution that is not a multiple of Γ̄: kappa Γ̄ (a supersolution by concavity) followed by random
    single-rule updates x_R <- Phi(x)_R, each of which preserves Phi(x) <= x (monotonicity)."""
    x = float(rng.choice([1.01, 2.0, 10.0, 1e3])) * gbar
    for _ in range(int(rng.integers(0, 6 * len(gbar) + 1))):
        r = int(rng.integers(0, len(gbar)))
        x[r] = phi_mine(s, x)[r]
    assert is_super(s, x, 1e-13)
    return x


def mu_of(x, gbar):
    return float(np.max(np.abs(x - gbar) / gbar))


def G_of(s, x, gbar):
    ph, gamma_x, gamma_gbar = phi_mine(s, x), through(s, x), through(s, gbar)
    t = s.Ind @ (s.m * gamma_gbar * (((s.Ind.T @ ph) / gamma_x) - ((s.Ind.T @ gbar) / gamma_gbar)) ** 2)
    return t / s.n


def steps_bound(mu0, eps):
    if mu0 <= 0:
        return 0
    v = math.log(math.log1p(1 / eps) / math.log1p(1 / mu0)) / math.log(2)
    return max(0, math.ceil(v))


# ------------------------------------------------------------------------------------ III.2, III.3: the rate
def test_rate_constants_and_jacobian_spectral_bounds(grammar):
    """III.6(a): delta = γ_min / Γ̄_max in (0, 1]; III.2: rho(J) <= 1 - γ_min / Γ̄_max; III.3: J[R,S](γ_min + Γ̄(S)) <= Γ̄(R) M[R,S]
    and rho(J) <= Γ̄_max/(γ_min + Γ̄_max) rho(M)."""
    s, gbar, _ = instance(grammar, 3)
    c = s.gamma.min()
    d = delta_of(s, gbar)
    assert 0 < d <= 1
    J, k = tangent(s, gbar)
    assert np.max(np.abs(gbar - (k + J @ gbar)) / gbar) < 1e-10            # Γ̄ = k + J Γ̄
    assert rho(J) <= 1 - d + 1e-12
    P = s.m * gbar[s.rule] / (s.n[s.rule] * through(s, gbar))
    M = (s.Ind * P[None, :]) @ s.C
    lhs = J * (c + gbar)[None, :]
    assert np.all(lhs <= (gbar[:, None] * M) * (1 + 1e-9) + 1e-14)
    assert rho(J) <= gbar.max() / (c + gbar.max()) * rho(M) * (1 + 1e-9) + 1e-14


@pytest.mark.parametrize("k", [3, 15, 99, 9999])
def test_witness_iii3_the_constant_is_sharp(k):
    """W-III.3: k self-references + a terminal production, unit charge, equal shares: Γ̄ = sqrt(k+1), rho(M) = (Γ̄-1)/Γ̄,
    rho(J) = (Γ̄-1)/(Γ̄+1): both inequalities of III.3 are equalities."""
    C = np.zeros((k + 1, 1))
    C[:k, 0] = 1
    s = Sys(np.ones(k + 1), C, np.ones(k + 1), [k + 1], np.zeros(k + 1, int))
    gbar = fixed_point(s)
    assert gbar[0] == pytest.approx(math.sqrt(k + 1), rel=1e-9)
    J, _ = tangent(s, gbar)
    P = s.m * gbar[0] / (s.n[0] * through(s, gbar))
    Mrho = float(P @ C[:, 0])
    assert Mrho == pytest.approx((gbar[0] - 1) / gbar[0], rel=1e-10)
    assert rho(J) == pytest.approx((gbar[0] - 1) / (gbar[0] + 1), rel=1e-10)
    assert rho(J) == pytest.approx(gbar[0] / (1 + gbar[0]) * Mrho, rel=1e-10)


# ---------------------------------------------------------------------------------- III.6: fair iteration
def envelope_check(x, gbar, j, delta, a, lower_free):
    up = (1 - delta) ** j * (a - 1) * gbar
    lo = -(1 - delta) ** j * gbar
    assert np.all(x - gbar <= up + tol_for(gbar)), (j, x - gbar, up)
    assert np.all(x - gbar >= lo - tol_for(gbar)), (j, x - gbar, lo)


@pytest.mark.parametrize("a", [1.0, 2.5])
def test_synchronous_iteration_two_sided_envelopes(grammar, a):
    """III.6(b): Γ̄ - Phi^[j](0) <= (1-delta)^j Γ̄ (and >= 0), Phi^[j](a Γ̄) - Γ̄ <= (1-delta)^j (a-1) Γ̄ (and >= 0)."""
    s, gbar, _ = instance(grammar, 5)
    d = delta_of(s, gbar)
    lo, hi = np.zeros(len(gbar)), a * gbar
    for j in range(1, 41):
        lo, hi = phi(s, lo), phi(s, hi)
        assert np.all(gbar - lo <= (1 - d) ** j * gbar + tol_for(gbar))
        assert np.all(lo <= gbar + tol_for(gbar))
        assert np.all(hi - gbar <= (1 - d) ** j * (a - 1) * gbar + tol_for(gbar))
        assert np.all(hi >= gbar - tol_for(gbar))


def epoch_block(s, x, rng, style):
    """One fair epoch: every rule updated at least once; styles: synchronous, Gauss-Seidel, random order with
    extra repeats."""
    x = x.copy()
    nR = len(x)
    if style == "sync":
        return phi(s, x)
    order = list(rng.permutation(nR))
    if style == "random":
        order += list(rng.integers(0, nR, rng.integers(0, 2 * nR + 1)))
        order = list(rng.permutation(order))
        missing = [r for r in range(nR) if r not in order]
        order += missing
    for r in order:
        x[r] = phi(s, x)[r]
    return x


@pytest.mark.parametrize("style", ["sync", "gauss-seidel", "random"])
@pytest.mark.parametrize("a", [1.0, 3.0])
def test_fair_schedules_and_warm_starts_obey_the_envelopes(grammar, style, a):
    """III.6(c),(d): for every fair schedule of epochs and every trial state x_0 <= a Γ̄ (random, zeros allowed)
    -(1-delta)^j Γ̄ <= x_j - Γ̄ <= (1-delta)^j (a-1) Γ̄."""
    s, gbar, rng = instance(grammar, 6)
    d = delta_of(s, gbar)
    for trial in range(3):
        x = gbar * a * rng.uniform(0, 1, len(gbar)) * rng.integers(0, 2, len(gbar)) if trial == 0 else gbar * a * rng.uniform(0, 1, len(gbar))
        if trial == 2:
            x = np.zeros(len(gbar))
        for j in range(1, 31):
            x = epoch_block(s, x, rng, style)
            envelope_check(x, gbar, j, d, a, False)


def test_warm_start_from_below_never_exceeds_expected_charge_and_rises(grammar):
    """III.6 / I.11: iterates from a subsolution stay below Γ̄ (monotone, concavity)."""
    s, gbar, _ = instance(grammar, 7)
    x = np.zeros(len(gbar))
    prev = x
    for _ in range(30):
        x = phi(s, x)
        assert np.all(x >= prev - 1e-15 * gbar) and np.all(x <= gbar * (1 + 1e-12))
        prev = x


# ------------------------------------------------------------------------------------- III.5: rescale
def test_newton_rescale_step_for_step(grammar):
    """III.5: D^{lam gamma}_{lam x} = D^gamma_x, k scales by lam, N^{lam gamma}(lam x) = lam N^gamma(x), also along the
    iteration."""
    s, gbar, rng = instance(grammar, 8)
    x = a_supersolution(s, gbar, rng)
    lam = 7.3
    sl = s.scaled(lam)
    D1, k1 = tangent(s, x)
    D2, k2 = tangent(sl, lam * x)
    assert np.allclose(D1, D2, rtol=1e-10, atol=1e-13)
    assert np.allclose(lam * k1, k2, rtol=1e-10)
    for _ in range(5):
        a, b = newton(s, x), newton(sl, lam * x)
        assert rel(lam * a, b) < 1e-10
        x = a


# ----------------------------------------------------------------------------- the tangent map is the derivative
def test_tangent_is_the_derivative_and_the_two_newtons_coincide(grammar):
    """I.D7/III.9(e): D_x = DPhi(x) (central differences), and x - (I - DPhi)^{-1}(x - Phi(x)) = (I-D_x)^{-1} Φ^lin_x(0)."""
    s, gbar, rng = instance(grammar, 9)
    for x in (gbar, gbar * np.exp(0.3 * rng.normal(size=len(gbar)))):
        D, k = tangent(s, x)
        J = np.zeros_like(D)
        for r in range(len(x)):
            h = 1e-6 * x[r]
            e = np.zeros(len(x))
            e[r] = h
            J[:, r] = (phi(s, x + e) - phi(s, x - e)) / (2 * h)
        assert np.allclose(J, D, rtol=1e-5, atol=1e-8)
        assert np.allclose(D @ x, phi(s, x) - k, rtol=1e-9, atol=1e-12 * x.max())   # D_x x = Phi(x) - Φ^lin_x(0)
        if rho(D) < 1:
            a = x - np.linalg.solve(np.eye(len(x)) - D, x - phi(s, x))
            assert rel(a, newton(s, x)) < 1e-8


# ----------------------------------------------------------------- III.9, III.10: Newton-policy from a supersolution
def supersolutions(s, gbar, rng, count=4):
    out = [2.0 * gbar, 1.0 * gbar * (1 + 1e-3)]
    for _ in range(count):
        out.append(a_supersolution(s, gbar, rng))
    out.append(1e3 * gbar)
    return out


def test_newton_from_a_supersolution_is_defined_monotone_and_exact(grammar):
    """III.9(a)-(d): rho(D_x) <= 1 - γ_min/max x; Γ̄ <= x⁺ <= Phi(x) <= x, x⁺ a supersolution; the iteration decreases
    monotonically to Γ̄; x⁺ - Γ̄ = (I - D_x)^{-1} src_x."""
    s, gbar, rng = instance(grammar, 10)
    c = s.gamma.min()
    for x0 in supersolutions(s, gbar, rng):
        x = x0
        for _ in range(12):
            D, k = tangent(s, x)
            assert rho(D) <= 1 - c / x.max() + 1e-12
            Nx = newton(s, x)
            tol = 1e-9 * x
            assert np.all(Nx >= gbar - tol_for(gbar)) and np.all(Nx <= phi(s, x) + tol) and np.all(phi(s, x) <= x * (1 + 1e-12))
            assert is_super(s, Nx, 1e-9)
            exact = np.linalg.solve(np.eye(len(x)) - D, G_of(s, x, gbar))
            assert np.allclose(Nx - gbar, exact, rtol=1e-6, atol=1e-9 * gbar.max()), (Nx - gbar, exact)
            x = Nx
        assert rel(x, gbar) < 1e-8


def test_one_bit_per_iteration_bounds(grammar):
    """III.10(a)-(c): x⁺ - Γ̄ <= Env_mu(eta_R) Γ̄; ||x⁺ - Γ̄||_{Γ̄} <= mu^2/(2mu+1) <= min(mu/2, mu^2), the first link
    strictly below mu/2 for mu > 0; mu_j <= [(1+1/mu_0)^{2^j} - 1]^{-1}; mu_j <= eps from j >= steps(mu_0, eps)."""
    s, gbar, rng = instance(grammar, 11)
    for x0 in supersolutions(s, gbar, rng):
        x = x0
        mu0 = mu_of(x0, gbar)
        mus = [mu0]
        for j in range(10):
            mu = mu_of(x, gbar)
            eta = (x - gbar) / gbar
            Nx = newton(s, x)
            env = eta * (2 * mu - eta) / (2 * mu + 1)
            assert np.all(Nx - gbar <= env * gbar + tol_for(gbar) + 1e-12 * x.max()), (Nx - gbar, env * gbar)
            mu_next = mu_of(Nx, gbar)
            assert mu_next <= mu ** 2 / (2 * mu + 1) + 1e-9
            assert mu ** 2 / (2 * mu + 1) <= min(mu / 2, mu ** 2) * (1 + 1e-12)
            if mu > 1e-6:
                assert mu_next < mu / 2
            mus.append(mu_next)
            x = Nx
        for j, mu in enumerate(mus):
            e = 2 ** j * math.log1p(1 / mu0) if mu0 > 0 else math.inf
            if e < 25:
                assert mu <= 1 / math.expm1(e) + 1e-9
        for eps in (1e-1, 1e-3, 1e-6):
            j = steps_bound(mu0, eps)
            if j < len(mus):
                assert mus[j] <= eps + 1e-9, (mu0, eps, j, mus)
            if eps <= 0.5 and mu0 > 0:
                assert j <= max(0, math.log2(max(mu0, 1))) + math.log2(math.log(1 / eps)) + 3 + 1e-9


def test_one_bit_rate_of_a_near_fixed_point_start(grammar):
    """III.10(b) at a small mu: the first link is below mu/2, quadratic convergence afterwards."""
    s, gbar, _ = instance(grammar, 12)
    x = gbar * (1 + 1e-2)
    mus = [mu_of(x, gbar)]
    for _ in range(3):
        x = newton(s, x)
        mus.append(mu_of(x, gbar))
    for a, b in itertools.pairwise(mus):
        assert b <= a * a / (2 * a + 1) + 1e-12


def test_library_newton_step_equals_mine_and_abstains_where_rho_ge_1(grammar):
    s, gbar, rng = instance(grammar, 13)
    lsys = S.global_system(grammar, s.gamma, s.m)
    for x in [2 * gbar, gbar * np.exp(0.3 * rng.normal(size=len(gbar)))] + supersolutions(s, gbar, rng, 2):
        mine = newton_mine(s, x)
        lib = S.newton_step(lsys, x)
        if mine is None:
            assert lib is None
            continue
        assert lib is not None and rel(lib, mine) < 1e-8


@pytest.mark.parametrize("x, step", [(1e-3, None), (0.1, None), (0.5, 28.0), (1.0, 4.0)])
def test_the_newton_step_of_the_binary_rule_exists_only_below_radius_one(x, step):
    """`S → S S | a` at shares `(3/2, 1/2)`, unit charges, `Γ̄ = 4`: with `y = 1 + 2x`, `Φ = 2/(3/(2y) + 1/2)` and
    `D = (3/2) Φ²/y²`; `D ≥ 1` at the two smaller `x`, and below one the step is `(Φ − D x)/(1 − D)`."""
    s = from_grammar(scfg.Grammar.from_text('S -> S S | "a"'), np.ones(2), np.array([1.5, 0.5]))
    lib = S.newton_step(s.lib(), np.array([x]))
    y = 1 + 2 * x
    value = 2 / (1.5 / y + 0.5)
    D = 1.5 * value**2 / y**2
    if step is None:
        assert D >= 1 and lib is None and newton_mine(s, np.array([x])) is None
    else:
        assert D < 1 and lib[0] == pytest.approx(step, rel=1e-13) == (value - D * x) / (1 - D)


def test_library_stack_reaches_expected_charge_in_the_step_count(grammar):
    """The library's certified start is a supersolution; Newton-policy descent from it reaches Γ̄ in at most
    steps(mu_0, eps) + 3 steps (III.10(c)); `solve` agrees with my fixed point and its residual is at most 1e-10."""
    s, gbar, _ = instance(grammar, 14)
    lsys = S.global_system(grammar, s.gamma, s.m)
    x0, _ = S.certified_start(lsys)
    assert is_super(s, np.asarray(x0), 1e-9)
    mu0 = mu_of(np.asarray(x0), gbar)
    x, nsteps = S.newton_descent(lsys, np.asarray(x0))
    assert rel(x, gbar) < 1e-9
    assert nsteps <= steps_bound(mu0, 1e-12) + 3, (nsteps, mu0)
    res = S.solve(grammar, s.gamma, s.m)
    assert rel(res.solved_charge, gbar) < 1e-9
    assert res.residual <= 1e-10


@pytest.mark.parametrize("a", [1.001, 5.0, 1e4])
def test_library_warm_started_solve_is_at_expected_charge_and_cheap_near_it(grammar, a):
    """Warm starts: from a supersolution a Γ̄ the library solve reaches Γ̄; its Newton steps stay within III.10(c)'s
    count (+3) for mu_0 = a - 1 PER CYCLIC COMPONENT: the library solves component by component and
    `SolveResult.newton_steps` is summed over the components (its start on each is a supersolution with error at most
    a - 1), so the bound is (number of cyclic components) x (steps(a - 1, 1e-12) + 3)."""
    s, gbar, _ = instance(grammar, 15)
    res = S.solve(grammar, s.gamma, s.m, warm_start=a * gbar)
    assert rel(res.solved_charge, gbar) < 1e-9
    k = sum(1 for _, kind in O.components(grammar) if kind != "acyclic")
    assert res.newton_steps <= k * (steps_bound(a - 1, 1e-12) + 3), (res.newton_steps, k, a)


def test_structural_bound_is_a_supersolution_and_bounds_mu0(grammar):
    """I.D9/III.10(d): B is a supersolution, Γ̄ <= B, and mu_0 = ||B - Γ̄||_{Γ̄} <= max B / γ_min (where B is finite)."""
    s, gbar, _ = instance(grammar, 16)
    B = np.asarray(S.structural_bound(grammar, s.gamma, s.m))
    if not np.all(np.isfinite(B)):
        pytest.skip("B overflows on this shape")
    assert np.all(gbar <= B * (1 + 1e-9))
    assert is_super(s, B, 1e-9)
    assert mu_of(B, gbar) <= B.max() / s.gamma.min() * (1 + 1e-12)
    assert s.gamma.min() / B.max() <= s.gamma.min() / gbar.max() * (1 + 1e-12)


# ---------------------------------------------------------------------------------- III.9(f): trial states
def test_newton_step_from_any_trial_state_with_rho_below_1_is_a_supersolution(grammar):
    """III.9(f): for a trial state x with rho(D_x) < 1: x⁺ is a supersolution, x⁺ - Γ̄ = (I-D_x)^{-1} src_x >= 0, and the
    iteration continues monotonically to Γ̄."""
    s, gbar, rng = instance(grammar, 17)
    tested = 0
    for t in range(30):
        x = gbar * np.exp((0.3 if t % 2 else 1.5) * rng.normal(size=len(gbar))) if t % 3 else gbar * rng.uniform(0.01, 3, len(gbar))
        D, k = tangent(s, x)
        if rho(D) >= 1:
            assert newton(s, x) is None
            continue
        tested += 1
        Nx = newton(s, x)
        assert is_super(s, Nx, 1e-9)
        assert np.all(Nx >= gbar - tol_for(gbar))
        exact = np.linalg.solve(np.eye(len(x)) - D, G_of(s, x, gbar))
        assert np.allclose(Nx - gbar, exact, rtol=1e-6, atol=1e-9 * gbar.max())
        y = Nx
        for _ in range(8):
            z = newton(s, y)
            assert np.all(z <= y * (1 + 1e-9))
            y = z
    assert tested >= 1


def test_witness_iii8_the_hypothesis_rho_below_1_is_necessary():
    """W-III.8: R -> <R><R><R> | terminal, unit charge, equal shares: rho(D_0) = 3/2 and the matrix-inverse step from 0 is
    not a supersolution (and not even positive); the library abstains."""
    C = np.array([[3.0], [0.0]])
    s = Sys([1, 1], C, [1, 1], [2], [0, 0])
    D, k = tangent(s, np.zeros(1))
    assert rho(D) == pytest.approx(1.5, rel=1e-12)
    z = np.linalg.solve(np.eye(1) - D, k)
    assert z[0] < 0 or not is_super(s, np.abs(z), 0.0) or not is_super(s, z, 0.0)
    assert not (z[0] > 0 and is_super(s, z, 0.0))
    assert newton(s, np.zeros(1)) is None
    assert S.newton_step(s.lib(), np.zeros(1)) is None


# --------------------------------------------------------------------------------------- III.11: sharpness
@pytest.mark.parametrize("mu,eps", [(1.0, 0.2), (0.5, 0.2), (3.0, 0.3)])
def test_witness_iii11_the_one_bit_constant_is_sharp(mu, eps):
    """W-III.11 (tower hub, unit charge, equal shares): hub with k+2 productions each referencing the hub once and one
    production with k^2+3k+1 references to a leaf of solved charge 1; x = (1+mu) Γ̄ raised at the hub only;
    k = ceil(9 (mu+2)^2 / eps): ||x⁺ - Γ̄||_{Γ̄} >= (mu/(2mu+1) - eps) mu, and the upper bound of III.10(b) holds."""
    k = math.ceil(9 * (mu + 2) ** 2 / eps)
    nP = (k + 3) + 1
    C = np.zeros((nP, 2))            # rules: 0 hub, 1 leaf
    C[: k + 2, 0] = 1
    C[k + 2, 1] = k * k + 3 * k + 1
    rule = np.array([0] * (k + 3) + [1])
    s = Sys(np.ones(nP), C, np.ones(nP), [k + 3, 1], rule)
    gbar = fixed_point(s)
    assert gbar[1] == pytest.approx(1.0, rel=1e-12)
    x = gbar.copy()
    x[0] *= 1 + mu
    assert is_super(s, x, 0.0)
    assert mu_of(x, gbar) == pytest.approx(mu, rel=1e-12)
    mu1 = mu_of(newton(s, x), gbar)
    assert mu1 >= (mu / (2 * mu + 1) - eps) * mu, (mu1, mu / (2 * mu + 1) * mu)
    assert mu1 <= mu ** 2 / (2 * mu + 1) + 1e-12


# ------------------------------------------------------------------ III.12: inexact inner solves
def test_inexact_inner_solve_error_is_the_neumann_solve_of_the_defect(grammar):
    """III.12: x+_v = Φ^lin_x(0) + D_x x+_v + v gives x+_v - x⁺ = (I - D_x)^{-1} v exactly, and for v >= 0 it is a
    supersolution."""
    s, gbar, rng = instance(grammar, 18)
    x = a_supersolution(s, gbar, rng)
    D, k = tangent(s, x)
    I = np.eye(len(x))
    Nx = np.linalg.solve(I - D, k)
    for sign in (+1, -1):
        v = sign * 1e-3 * gbar * rng.uniform(0, 1, len(gbar))
        xp = np.linalg.solve(I - D, k + v)
        assert np.allclose(xp - Nx, np.linalg.solve(I - D, v), rtol=1e-8, atol=1e-12 * gbar.max())
        if sign > 0:
            assert is_super(s, xp, 1e-9)


# ----------------------------------------------------------- III.7: the supersolution certificate bounds Γ̄
def test_residual_certificates_bound_the_error(grammar):
    """III.7(i): x - Γ̄ <= (I-J)^{-1} e_x for every trial state; (ii) for a supersolution xi(R) <= (Γ̄(R)/γ_min) max e_x and
    ||xi||_{Γ̄} <= (Γ̄_max/γ_min) ||e||_{Γ̄}."""
    s, gbar, rng = instance(grammar, 19)
    c = s.gamma.min()
    J, _ = tangent(s, gbar)
    inv = np.linalg.inv(np.eye(len(gbar)) - J)
    trials = [gbar * np.exp(rng.normal(size=len(gbar))) for _ in range(5)] + [np.zeros(len(gbar)) + 1e-9]
    for x in trials:
        e = x - phi(s, x)
        assert np.all(x - gbar <= inv @ e + 1e-9 * (gbar + np.abs(x))), (x - gbar, inv @ e)
    for x in supersolutions(s, gbar, rng):
        e = x - phi(s, x)
        xi = x - gbar
        assert np.all(xi <= gbar / c * e.max() * (1 + 1e-9) + 1e-12 * x.max())
        assert np.max(xi / gbar) <= gbar.max() / c * np.max(e / gbar) * (1 + 1e-9) + 1e-12


def test_from_below_bracket_when_rho_of_D_y_below_1(grammar):
    """III.7(iii) (III.8): a subsolution y = Phi^[j](0) with rho(D_y) < 1: y <= Γ̄ <= N(y), N(y) a supersolution, and
    Γ̄ - y <= (I-D_y)^{-1}(Phi(y) - y)."""
    s, gbar, _ = instance(grammar, 20)
    y = np.zeros(len(gbar))
    for j in range(1, 9):
        y = phi(s, y)
        D, _ = tangent(s, y)
        if rho(D) >= 1:
            continue
        Ny = newton(s, y)
        assert np.all(y <= gbar * (1 + 1e-12)) and np.all(gbar <= Ny * (1 + 1e-9))
        assert is_super(s, Ny, 1e-9)
        bound = np.linalg.solve(np.eye(len(gbar)) - D, phi(s, y) - y)
        assert np.all(gbar - y <= bound + 1e-9 * gbar)


def test_propose_and_check_and_the_library_upper_bound_factor(grammar):
    """III.7(iv): a proposal passing Phi(x) <= x is a certified upper bound; the library's `upper_bound_factor` kappa
    gives Γ̄ <= kappa y for every proposal (here y = Γ̄(1 - small), exceeding Γ̄ only slightly)."""
    s, gbar, rng = instance(grammar, 21)
    lsys = S.global_system(grammar, s.gamma, s.m)
    for x in supersolutions(s, gbar, rng, 2):
        # `Phi(x) = x` holds at some rules here, and which side a sum falls on there is the processor's rounding
        assert S.is_supersolution(lsys, x, slack=1e-13) and is_super(s, x, 1e-13)
        assert np.all(gbar <= x * (1 + 1e-12))
    for f in (0.99, 0.9999, 1.0, 1.0001):
        y = gbar * f
        kappa = S.upper_bound_factor(lsys, y)
        assert kappa >= 1.0
        assert np.all(gbar <= kappa * y * (1 + 1e-9)), (f, kappa)
    assert not S.is_supersolution(lsys, 0.99 * gbar, slack=0.0) and not is_super(s, 0.99 * gbar, 0.0)


def test_linear_certificate():
    """III.7(v): (I-M')^{-1} d' = x - (I-M')^{-1}(x - d' - M' x) for every x; a nonnegative M' with d' >= c' 1, c' > 0, and
    some x >= 0 with d' + M'x <= x has rho(M') < 1."""
    rng = np.random.default_rng(23)
    for _ in range(20):
        n = int(rng.integers(1, 7))
        M = rng.uniform(0, 1, (n, n)) * (rng.uniform(size=(n, n)) < 0.6)
        M = M / max(rho(M), 1e-9) * rng.uniform(0.2, 0.95)
        d = rng.uniform(0.1, 2, n)
        x = rng.uniform(0, 5, n)
        I = np.eye(n)
        lhs = np.linalg.solve(I - M, d)
        assert np.allclose(lhs, x - np.linalg.solve(I - M, x - d - M @ x), rtol=1e-8, atol=1e-10)
        assert np.allclose(resolvent_solve(M, d), lhs, rtol=1e-9)      # the package's solve of the same system
        # an M' with a supersolution
        M2 = rng.uniform(0, 1, (n, n)) * (rng.uniform(size=(n, n)) < 0.7)
        x = rng.uniform(1, 5, n)
        d2 = rng.uniform(0.1, 0.5, n)
        need = M2 @ x
        scale = np.where(need > 0, np.minimum(1.0, (x - d2) / np.maximum(need, 1e-300)), 1.0)
        M2 = M2 * scale[:, None]
        assert np.all(d2 + M2 @ x <= x * (1 + 1e-12))
        assert rho(M2) < 1 and certify_radius(M2).finite               # and the package certifies it


def test_bracket_gives_subcriticality_certificate(grammar):
    """III.7(vi): y <= Γ̄ <= x gives m_p y(R)/(n_R γ_x(p)) <= P(p|R) <= m_p x(R)/(n_R γ_y(p)); the matrix Mbar of the right
    side dominates M so rho(M) <= rho(Mbar); and any z > 0 with Mbar z <= theta z certifies rho(M) <= theta."""
    s, gbar, rng = instance(grammar, 22)
    y = phi(s, phi(s, np.zeros(len(gbar))))
    x = 2.0 * gbar
    assert np.all(y <= gbar * (1 + 1e-12)) and np.all(gbar <= x * (1 + 1e-12))
    P = s.m * gbar[s.rule] / (s.n[s.rule] * through(s, gbar))
    lo = s.m * y[s.rule] / (s.n[s.rule] * through(s, x))
    hi = s.m * x[s.rule] / (s.n[s.rule] * through(s, y))
    assert np.all(lo <= P * (1 + 1e-12)) and np.all(hi * (1 + 1e-12) >= P)
    checked = grammar.price(charge=s.gamma, shares=s.m).certificate()    # the package's rows, from its own closer bracket
    assert np.all(lo <= checked.output_lo.array * (1 + 1e-12)) and np.all(checked.output_hi.array <= hi * (1 + 1e-12))
    M = (s.Ind * P[None, :]) @ s.C
    Mbar = (s.Ind * hi[None, :]) @ s.C
    assert np.all(Mbar * (1 + 1e-12) + 1e-15 >= M)
    assert rho(M) <= rho(Mbar) + 1e-12
    theta = float(np.max(Mbar @ np.ones(len(gbar))))
    assert rho(M) <= theta + 1e-12


# ------------------------------------------------------------------ the library's certificate object
def test_priced_certificate_bounds_expected_charge_and_matches_my_numbers(grammar):
    """`PricedGrammar.certificate()` against my fixed point: rho(M), the I.13(c) bound, the residual, the
    supersolution flag with `upper_bound_factor` (the true Γ̄ <= factor * the reported Γ̄), the stopping rule at γ_min/2."""
    g = grammar
    rng = np.random.default_rng(24)
    gamma, m = O.random_charge(g, rng, 0.2, 5.0), O.random_shares(g, rng, 1.0)
    s = from_grammar(g, gamma, m)
    gbar = fixed_point(s)
    p = g.price(charge=gamma, shares=m)
    cert = p.certificate()
    Wlib = p.solved_charge.array
    P = m * gbar[s.rule] / (s.n[s.rule] * through(s, gbar))
    M = (s.Ind * P[None, :]) @ s.C
    d = s.Ind @ (P * gamma)
    assert cert.spectral_radius == pytest.approx(rho(M), rel=1e-7, abs=1e-12)
    assert cert.subcriticality_bound == pytest.approx(1 - float((d / gbar).min()), rel=1e-8, abs=1e-12)
    assert cert.spectral_radius <= cert.subcriticality_bound + 1e-12 < 1
    assert cert.residual <= 1e-10
    assert cert.least_charge == pytest.approx(gamma.min(), rel=1e-14)
    assert cert.upper_bound_factor >= 1.0
    assert np.all(gbar <= cert.upper_bound_factor * Wlib * (1 + 1e-9))
    assert cert.supersolution == bool(np.all(phi(s, Wlib) <= Wlib * (1 + 1e-12)))
    assert cert.stopping_tolerance == pytest.approx(gamma.min() / 2, rel=1e-14)
    assert cert.stopping_epochs is not None and cert.stopping_epochs >= 1


# ------------------------------------------------------------------------ the stopping rule, I.10(d)
def my_stopping_rule(s, eps, cap=100000):
    x = np.zeros(len(s.n))
    for j in range(1, cap + 1):
        y = phi(s, x)
        if np.max(np.abs(y - x)) <= eps:
            return j
        x = y
    return None


@pytest.mark.parametrize("frac", [0.01, 0.5, 0.99])
def test_stopping_rule_halts_on_productive_grammars_for_tolerance_below_c(grammar, frac):
    """I.10(d): from 0 at tolerance eps in (0, γ_min) the rule halts on every productive skeleton; the library's epoch count
    is the first epoch with no coordinate moving by more than eps (mine)."""
    s, gbar, _ = instance(grammar, 25)
    eps = frac * s.gamma.min()
    mine = my_stopping_rule(s, eps)
    assert mine is not None
    lib = S.stopping_rule(S.global_system(grammar, s.gamma, s.m), eps)
    assert lib == mine


def test_stopping_rule_halts_and_is_run_by_fair_iteration(grammar):
    s, gbar, _ = instance(grammar, 26)
    eps = 0.4 * s.gamma.min()
    lsys = S.global_system(grammar, s.gamma, s.m)
    x, epochs = S.fair_iteration(lsys, np.zeros(len(gbar)), eps)
    assert epochs == my_stopping_rule(s, eps)
    assert np.all(x <= gbar * (1 + 1e-12))                 # from below


UNPRODUCTIVE_SYSTEMS = {
    "self loop": (np.array([[1.0]]), [0.5], [1.0], [1.0], [0]),
    "two cycle": (np.array([[0.0, 1.0], [1.0, 0.0]]), [0.7, 1.3], [1.0, 1.0], [1.0, 1.0], [0, 1]),
    "dead rule under a productive one": (np.array([[1.0, 0.0], [0.0, 0.0], [0.0, 1.0]]), [1.0, 1.0, 1.0], [1.0] * 3,
                                         [2.0, 1.0], [0, 0, 1]),
}


@pytest.mark.parametrize("name", list(UNPRODUCTIVE_SYSTEMS))
@pytest.mark.parametrize("frac", [0.01, 0.5, 0.99])
def test_stopping_rule_never_falsely_stops_on_unproductive_systems(name, frac):
    """I.10(d): halting certifies productivity, so on a non-productive hand-built system (no finite fixed point) the rule
    does not halt at any eps in (0, γ_min)."""
    C, gamma, m, n, rule = UNPRODUCTIVE_SYSTEMS[name]
    s = Sys(gamma, C, m, n, rule)
    eps = frac * min(gamma)
    assert my_stopping_rule(s, eps, cap=3000) is None
    assert S.stopping_rule(s.lib(), eps, max_epochs=3000) is None


def test_stopping_tolerance_must_stay_below_c_witness():
    """The bound `eps < γ_min` is the point of the clause: R -> <R> with charge γ_min moves by exactly γ_min per epoch, so at eps = γ_min
    the rule would stop falsely (my rule does); the library refuses a tolerance outside (0, γ_min)."""
    s = Sys([0.5], np.array([[1.0]]), [1.0], [1.0], [0])
    assert my_stopping_rule(s, 0.5, cap=3000) == 1
    for eps in (0.5, 0.7, 0.0, -0.1):
        with pytest.raises(scfg.InvalidArgument):
            S.stopping_rule(s.lib(), eps, max_epochs=3000)


# ------------------------------------------------------------------- III.14: no certificate of bounded depth
def _cert_profile(s, gbar, x):
    """Psi_2(R) = max(xi(R) - mu Γ̄(R)/2, xi(R) - (J xi)(R), 0), xi = x - Γ̄, mu = ||x - Γ̄||_Γ̄, J the tangent map at Γ̄
    (`chargedCertProfile`, III.D10)."""
    xi = x - gbar
    mu = mu_of(x, gbar)
    J, _ = tangent(s, gbar)
    return np.maximum(np.maximum(xi - mu * gbar / 2, xi - J @ xi), 0.0)


def _depth_slack(s, gbar, x, K):
    """The slack of the depth-K test at every rule: (sum_{k<K} D_x^k e_x + D_x^K Psi_2) - Psi_2, e_x = x - Phi(x)
    (`chargedDepthSlack`); the rule holds at R exactly when the slack is >= 0."""
    D, _ = tangent(s, x)
    e = x - phi(s, x)
    psi = _cert_profile(s, gbar, x)
    trunc = sum(np.linalg.matrix_power(D, k) @ e for k in range(K))
    return trunc + np.linalg.matrix_power(D, K) @ psi - psi


def test_witness_iii14b_depth_two_is_defeated():
    """III.14(b) (`PricedGrammars.Book.ChapterIII.exists_charged_depth_two_defeated`, witness W-III.14(b), my own construction from the Lean witness `ClusterWitness`): X with
    twenty <X>, ten <Y> and one exit, Y with a hundred <Y> and one exit, recursive charge 1, exit charges set so that
    Γ̄ = 10^6 at both rules, equal shares; the supersolution x = (3, 2) 10^6 has ||x - Γ̄||_Γ̄ = 2, and at X both the
    depth-one and the depth-two rules fail (negative slack). III.14(a) (PricedGrammars.Book.ChapterIII.exists_charged_bounded_depth_defeated: every depth K defeated, a family) is checked in
    `test_g10_bounded_depth.py`."""
    V0 = 1e6
    inv_x, inv_y = 31 / V0 - 30 / (V0 + 1), 101 / V0 - 100 / (V0 + 1)
    gamma = np.array([1.0] * 30 + [1 / inv_x] + [1.0] * 100 + [1 / inv_y])
    C = np.zeros((132, 2))
    C[:20, 0], C[20:30, 1], C[31:131, 1] = 1, 1, 1
    rule = np.array([0] * 31 + [1] * 101)
    s = Sys(gamma, C, np.ones(132), [31, 101], rule)
    gbar = np.array([V0, V0])
    assert rel(phi(s, gbar), gbar) < 1e-12                       # Γ̄ = 10^6 is the fixed point
    assert rel(fixed_point(s), gbar) < 1e-9                      # and my solver finds it
    x = np.array([3 * V0, 2 * V0])
    assert is_super(s, x, 0.0)                                   # Phi(x) <= x
    assert mu_of(x, gbar) == pytest.approx(2.0, abs=1e-12)
    for K in (1, 2):
        slack = _depth_slack(s, gbar, x, K)
        assert slack[0] < -1e-3 * V0, (K, slack)                 # the depth-K test fails at X
        assert S.is_supersolution(s.lib(), x) and not depth_test(s.lib(), x, gbar, K).holds[0]  # and so says the package's
    assert np.all(_cert_profile(s, gbar, x) >= 0)


# ------------------------------------------------------------- III.10(d): polynomial count from the structural start
def _depth_max(g):
    """depth_max of I.D1: the productivity stage of each rule (stage 1: a production referencing nothing; stage k: a
    production all of whose references are at stages < k), maximised over the rules (my own layering)."""
    nR = len(g.n)
    depth = np.zeros(nR, dtype=int)
    stage = 0
    while np.any(depth == 0):
        stage += 1
        done = depth > 0
        new = np.zeros(nR, dtype=bool)
        for p in range(len(g.prod_rule)):
            refs = np.flatnonzero(g.C[p] > 0)
            if depth[g.prod_rule[p]] == 0 and np.all(done[refs]):
                new[g.prod_rule[p]] = True
        assert new.any(), "not productive"
        depth[new] = stage
    return int(depth.max())


def test_polynomial_step_count_from_the_structural_start(grammar):
    """III.10(d) (`PricedGrammars.Book.ChapterIII.newtonIter_structuralBound_errorNorm_le`): from x_0 = B (the library's `structural_bound`), mu_0 <= max B / γ_min <=
    (γ_max/γ_min) (n_max (1 + |c|_max) / m_min)^depth_max, and after N = depth_max log2(n_max (1 + |c|_max)/m_min)
    + log2(γ_max/γ_min) + log2 ln(1/eps) + 3 Newton steps (my own) the error is at most eps (eps = 1e-6 and 1/2);
    n_max the largest production count, |c|_max the largest total reference count of a production, m_min the least
    share, depth_max of I.D1 by my own layering."""
    g = grammar
    s, gbar, _ = instance(g, 16)
    B = np.asarray(S.structural_bound(g, s.gamma, s.m))
    if not np.all(np.isfinite(B)):
        pytest.skip("B overflows on this shape")
    dmax = _depth_max(g)
    nmax, cmax, mmin = float(g.n.max()), float(g.C.sum(axis=1).max()), float(s.m.min())
    ratio = float(s.gamma.max() / s.gamma.min())
    base = nmax * (1 + cmax) / mmin
    assert mu_of(B, gbar) <= B.max() / s.gamma.min() * (1 + 1e-12)
    assert B.max() / s.gamma.min() <= ratio * base ** dmax * (1 + 1e-12)
    for eps in (0.5, 1e-6):
        N = math.ceil(dmax * math.log2(base) + math.log2(ratio) + math.log2(math.log(1 / eps)) + 3)
        x = B.copy()
        for _ in range(N):
            x = newton(s, x)
        assert mu_of(x, gbar) <= eps, (eps, N, mu_of(x, gbar))
