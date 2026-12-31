"""G13 -- derivation entropy in pricing form, diversity, the powered system, the Renyi entropies, the pressure of the counting sequence.

Guarantee G13 (quoted):

    "Derivation entropy is the visit-weighted sum of row entropies, with the row entropy in the pricing form of
    II.D6; diversity is its exponential; the powered system is finite at every order `≥ 1`; the Rényi entropies of a row are
    power means of the solved charges through its productions, so the comparisons between the orders are the power-mean
    inequalities; the pressure of the counting sequence (the number of derivations of each size) is the derivation law's
    thermodynamic formalism — the sequence's growth rate at order zero,
    minus its slope at order one, where it has one, the surprisal per node of a large derivation (at a corner the
    surprisal per node lies between minus the two one-sided slopes), the collision probability at order two, the
    discovery exponent its root where the counting sequence
    grows, its tangent intercept minus the Legendre transform at the
    conjugate slope — and, where a cyclic component is reachable and the pressure is differentiable at order one,
    equipartition of the surprisal per node along the sizes of an occupied residue class."

Chapter 4: II.9 (entropy ledger), II.10 (W-II.10: why the Shannon order), II.11 (powered system), II.12 (ladder),
II.15 (pressure), II.29 (power means, pressure named, equipartition; (d) "the probability that s_P(τ)/n lies in
[−𝒫′_+(1) − ε, −𝒫′_−(1) + ε] tends to 1 along those sizes", the interval form at a corner, read by
`measure.equipartition_interval` as a certified outer interval from the pressure's chords; W-II.29 its witness, the
slopes −1.20397…, −1.14734…; II.29's illustrations are "numerical, not claimed" and are not tested).

Oracles (independent of the library): `moracle.depth_moments` of the statistic -ln P(p|R) (the entropy as an
expectation by brute force over derivations), `moracle.all_derivations` (explicit list of every derivation up to a
size cap) on the small grammars, `moracle.powered_sums_iter` (the least solution of II.11(a) by iteration from
zero), `moracle.size_strata` (the size-graded counting sequence as power series, with its beta-derivative), and the closed form
`moracle.kary_pressure` for the single-rule tree grammars (branching, ternary, wide, epsilon).

Checked on every battery shape at THIN-TAILED instances only (NARROWER than the Lean): random positive charges (ratio
<= 25) and share vectors (seeded) whose pricing has spectral radius <= 0.5-0.9 (`moracle.make`; a shape with no such
instance is skipped), while the Lean statements hold at every priced law. Universal clauses ("finite at
every order >= 1", "the ladder is nonincreasing") are checked at many orders and instances. The clauses that are
limits (the growth law of the counting sequence, equipartition "in probability") are checked at a finite size (n ~ 240) with the
tolerance the O(1/n) correction needs; the docstring of each such test says so. NOT tested: the compounding of the
ladder at orders other than one (II.10(a): the program claims it fails -- the witness W-II.10 is tested, the
failure is a statement about one grammar); II.10(b) Faddeev's characterisation (a statement about functionals, not
about the library).
"""

import itertools
import math

import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import measure

SEEDS = range(3)


def shannon_rows(g, P):
    return -np.bincount(g.prod_rule, P * np.log(P), minlength=len(g.n))


# ------------------------------------------------------------------------------------------------ entropy
@pytest.mark.parametrize("seed", SEEDS)
def test_row_entropy_pricing_form_is_the_shannon_entropy_of_the_row(grammar, seed):
    """II.D6, II.9(a): H_R = ln(n_R/Γ̄) + <ln Γ̄(·)> - <ln m> = Shannon entropy of P(.|R); 0 <= H_R <= ln n_R."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    H = measure.row_entropy(p).array
    pricing_form = (np.log(g.n / I.solved_charge)
                    + np.bincount(g.prod_rule, I.P * np.log(I.prod_solved_charge), minlength=len(g.n))
                    - np.bincount(g.prod_rule, I.P * np.log(I.m), minlength=len(g.n)))
    assert np.max(np.abs(H - pricing_form)) < 1e-9
    assert np.max(np.abs(H - shannon_rows(g, I.P))) < 1e-9
    assert np.all(H >= -1e-12) and np.all(np.log(g.n) + 1e-12 >= H)
    # the KL form: H_R = ln n_R - <ln m> - KL(P || m/n) with KL = ln Γ̄ - <ln Γ̄(·)>
    KL = np.log(I.solved_charge) - np.bincount(g.prod_rule, I.P * np.log(I.prod_solved_charge), minlength=len(g.n))
    assert np.all(KL >= -1e-12)
    assert np.max(np.abs(H - (np.log(g.n) - np.bincount(g.prod_rule, I.P * np.log(I.m), minlength=len(g.n)) - KL))) < 1e-9


def test_row_entropy_attains_ln_n_exactly_when_prod_expected_charge_is_proportional_to_the_shares():
    g = scfg.Grammar.from_text('S -> "a" | "b" | "c"')
    p = g.price(charge=[2.0, 2.0, 2.0])
    assert measure.row_entropy(p)["S"] == pytest.approx(math.log(3), abs=1e-14)
    # unequal charges: Γ̄(·) is not proportional to m = 1, so strictly below ln n (equality iff Γ̄(·) ∝ m)
    q = g.price(charge=[1.0, 2.0, 5.0])
    assert measure.row_entropy(q)["S"] < math.log(3) - 1e-3


@pytest.mark.parametrize("seed", SEEDS)
def test_entropy_is_the_visit_weighted_sum_and_matches_brute_force(grammar, seed):
    """II.9(b), (c): H(s) = sum_R v_s(R) H_R = 𝔼[-ln P(tau)] (brute force over derivations), ledger l = H + M l,
    l(s) = H(s) from every start, diversity = exp H, and eff(R) = e^{H_R} prod_S eff(S)^{M(R,S)}."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    Hrow = shannon_rows(g, I.P)
    mom = X.depth_moments(g, I.P, -np.log(I.P), K=1)
    led = measure.entropy_ledger(p).array
    assert np.max(np.abs(led - mom[1])) < 1e-8 * max(1.0, mom[1].max())
    assert np.max(np.abs(led - np.linalg.solve(np.eye(len(g.n)) - I.M, Hrow))) < 1e-8 * max(1.0, led.max())
    assert np.max(np.abs(led - (Hrow + I.M @ led))) < 1e-8 * max(1.0, led.max())
    for s, name in enumerate(g.rules):
        v = X.visits_oracle(g, I.M, s)
        H = measure.entropy(p, start=name)
        assert abs(H - v @ Hrow) < 1e-8 * max(1.0, H)
        assert abs(H - mom[1][s]) < 1e-8 * max(1.0, H)
        assert abs(p.entropy(name) - H) < 1e-12 * max(1.0, H)
        assert abs(measure.diversity(p, start=name) - math.exp(H)) < 1e-9 * math.exp(H)
        assert abs(p.diversity(name) - math.exp(H)) < 1e-9 * math.exp(H)
    # II.9(d): eff(R) = e^{H_R} prod_S eff(S)^{M(R,S)}
    eff = np.exp(led)
    assert np.max(np.abs(np.log(eff) - (Hrow + I.M @ np.log(eff)))) < 1e-8 * max(1.0, led.max())


SMALL = ["acyclic", "right_linear", "left_linear", "middle_linear", "branching", "ternary", "mutual_linear",
         "epsilon", "unit_chain"]


@pytest.mark.parametrize("name", SMALL)
def test_entropy_collision_and_max_probability_against_explicit_enumeration(name):
    """Brute force over the explicit list of derivations up to a size cap: H = -sum P ln P, Y_k = sum P^k (k = 1, 2, 3),
    eff_inf = 1/max P (the tail mass beyond the cap is bounded and reported)."""
    import grammars as G
    g = getattr(G, name)()
    for seed in range(10):
        I = X.make(g, seed, rho_max=0.5)
        counts, sizes = X.all_derivations(g, g.start_index, 14 if len(g.n) == 1 else 12)
        lp = counts @ np.log(I.P)
        prob = np.exp(lp)
        tail = 1 - prob.sum()
        if tail < 1e-6:
            break
    else:
        pytest.skip("no instance with a small enough tail")
    p = I.priced()
    H_enum = -float(prob @ lp)
    assert abs(H_enum - measure.entropy(p)) <= 1e-3 + 1e-5
    for k in (2, 3):
        Yk = float(np.sum(prob**k))
        assert abs(Yk - measure.powered_sums(p, k)[g.rules[g.start_index]]) <= 1e-5
    assert abs(1 / prob.max() - measure.renyi_diversity(p, math.inf)) <= 1e-9 * (1 / prob.max())


# ------------------------------------------------------------------------------------- the powered system
KS = [1.0, 1.5, 2.0, 3.0, 5.0, 12.0]


@pytest.mark.parametrize("seed", SEEDS)
def test_powered_system_exists_at_every_order_at_least_one_and_matches_the_iteration(grammar, seed):
    """II.11(a), (b): Y_k is the least solution of the powered system (my iteration from zero), Y_1 = 1,
    Y_k in (0, 1] for k >= 1, finite at every order (at every k tried)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    prev = None
    for k in KS:
        Y = measure.powered_sums(p, k).array
        Yo, status = X.powered_sums_iter(g, I.P, k)
        assert status == "finite"
        assert X.nrel(Y, Yo) < 1e-9
        assert np.all(Y > 0) and np.all(Y <= 1 + 1e-12)
        if k == 1.0:
            assert np.max(np.abs(Y - 1)) < 1e-9
        if prev is not None:
            assert np.all(prev * (1 + 1e-12) >= Y)       # II.11(c): k -> Y_k nonincreasing
        prev = Y


def test_powered_sums_at_order_zero_count_the_derivations_on_acyclic_reach():
    import grammars as G
    g = G.acyclic()
    Y0 = measure.powered_sums(g.price(), 0)
    assert Y0["S"] == pytest.approx(7.0, abs=1e-9)
    assert measure.renyi_diversity(g.price(), 0) == pytest.approx(7.0, abs=1e-9)    # eff_0 = number of derivations


# ---------------------------------------------------------------------------------------- Renyi ladder
@pytest.mark.parametrize("seed", SEEDS)
def test_diversity_ladder_is_nonincreasing_and_eff_inf_is_one_over_the_most_probable_derivation(grammar, seed):
    """II.12(a): eff_inf <= eff_2 <= eff_1 = exp H (and eff_k nonincreasing on [1, inf]); eff_inf = 1/max_tau P(tau)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    s = g.start_index
    effs = [measure.renyi_diversity(p, k) for k in (1.0, 1.25, 2.0, 3.0, 8.0, math.inf)]
    assert effs[0] == pytest.approx(math.exp(measure.entropy(p)), rel=1e-9)
    assert all(a >= b * (1 - 1e-9) for a, b in itertools.pairwise(effs))
    Y2 = X.powered_sums_iter(g, I.P, 2.0)[0][s]
    assert measure.renyi_diversity(p, 2.0) == pytest.approx(1 / Y2, rel=1e-9)
    assert measure.renyi_diversity(p, 3.0) == pytest.approx(X.powered_sums_iter(g, I.P, 3.0)[0][s] ** (-1 / 2), rel=1e-9)
    assert measure.renyi_diversity(p, math.inf) == pytest.approx(1 / X.max_prob(g, I.P)[s], rel=1e-9)


def test_ladder_equalities_iff_uniform_and_W_II10_strictness():
    """II.12(a): equality iff the law is uniform (forcing Der finite); strict on W-II.10 (2 < 8/3 < 2^{3/2}), where
    the compounded value is 2^{3/2} at every order and Y_k - 2^{3(1-k)/2} = 2^{-k}(2^{(1-k)/2} - 1)^2."""
    g = scfg.Grammar.from_text('S -> "a" | "b"')
    p = g.price()
    for k in (1.0, 2.0, math.inf):
        assert measure.renyi_diversity(p, k) == pytest.approx(2.0, rel=1e-12)
    g2 = scfg.Grammar.from_text('S -> A | ε\nA -> "a" | "b"')
    q = g2.price(charge={("S", 0): 1.0, ("S", 1): 2.0, ("A", 0): 1.0, ("A", 1): 1.0})
    assert q.solved_charge["A"] == pytest.approx(1.0)
    assert q.solved_charge_through.row("S") == pytest.approx([2.0, 2.0])
    assert measure.renyi_diversity(q, math.inf) == pytest.approx(2.0, rel=1e-12)
    assert measure.renyi_diversity(q, 2.0) == pytest.approx(8 / 3, rel=1e-12)
    assert measure.renyi_diversity(q, 1.0) == pytest.approx(2 ** 1.5, rel=1e-12)
    for k in (1.5, 2.0, 3.0, 7.0):
        Yk = measure.powered_sums(q, k)["S"]
        assert Yk - 2 ** (3 * (1 - k) / 2) == pytest.approx(2.0 ** (-k) * (2 ** ((1 - k) / 2) - 1) ** 2, abs=1e-13)
        # the compounded value  prod_R eff_k(row)^{v}  is 2^{3/2}: rows are uniform on 2 (S) and visit-weighted 1/2 A's
        assert Yk != pytest.approx(2 ** (3 * (1 - k) / 2), abs=1e-6)


@pytest.mark.parametrize("seed", SEEDS)
def test_varentropy_and_the_slope_of_the_ladder_at_the_Shannon_rung(grammar, seed):
    """II.12(b): the code length -ln P(tau) has variance varent (my brute-force variance of the statistic -ln P(p|R));
    d/dk ln eff_k |_{k=1} = -varent(s)/2 (central finite difference of the library's own eff_k at 1 +- h)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    mom = X.depth_moments(g, I.P, -np.log(I.P), K=2)
    var = mom[2] - mom[1] ** 2
    ve = measure.varentropy(p).array
    assert np.max(np.abs(ve - var)) < 1e-7 * max(1.0, var.max())
    s = g.start_index
    h = 1e-4
    slope = (math.log(measure.renyi_diversity(p, 1 + h)) - math.log(measure.renyi_diversity(p, 1 - h))) / (2 * h)
    assert slope == pytest.approx(-var[s] / 2, abs=2e-5 * max(1.0, var[s]) + 1e-6)


# --------------------------------------------------------------------------------- the ladder as power means
ALPHAS = [0.25, 0.5, 2.0, 3.0, 7.0]


@pytest.mark.parametrize("seed", SEEDS)
def test_row_renyi_entropies_are_power_means_and_the_ladder_is_the_power_mean_inequalities(grammar, seed):
    """II.29(a), II.D16: H_alpha(R) = ln n + alpha/(1-alpha) ln(pm_{-1}/pm_{-alpha}) = ln(sum P^alpha)/(1-alpha),
    pm_{-1} = Γ̄, nonincreasing in alpha, <= ln n with equality iff Γ̄(·)/m is constant, min-entropy rung."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    n = g.n.astype(float)

    def pm(alpha):
        s = np.bincount(g.prod_rule, (I.m / I.prod_solved_charge) ** alpha, minlength=len(g.n)) / n
        return s ** (-1 / alpha)

    assert O.rel(measure.power_mean(p, 1.0).array, I.solved_charge) < 1e-9          # pm_{-1} = Γ̄: the fixed-point equation
    prev = np.log(n)
    for a in [0.25, 0.5, 0.9, 1.1, 2.0, 3.0, 7.0]:
        Ha = measure.renyi_row_entropy(p, a).array
        direct = np.log(np.bincount(g.prod_rule, I.P**a, minlength=len(g.n))) / (1 - a)
        via_pm = np.log(n) + a / (1 - a) * np.log(pm(1.0) / pm(a))
        assert np.max(np.abs(Ha - direct)) < 1e-9
        assert np.max(np.abs(Ha - via_pm)) < 1e-9
        assert O.rel(measure.power_mean(p, a).array, pm(a)) < 1e-9
        assert np.all(Ha <= np.log(n) + 1e-12) and np.all(Ha <= prev + 1e-12)
        prev = Ha
    # Shannon rung and min-entropy rung
    assert np.max(np.abs(measure.row_entropy(p).array - shannon_rows(g, I.P))) < 1e-9
    # min-entropy rung: H_inf = -ln max_p P(p|R) = ln n_R - ln(Γ̄ / min_p (Γ̄(·)/m)); H_alpha -> H_inf as alpha -> inf
    pmax = np.array([I.P[g.prod_rule == R].max() for R in range(len(g.n))])
    least = np.array([np.min((I.prod_solved_charge / I.m)[g.prod_rule == R]) for R in range(len(g.n))])
    minrung = np.log(n) - np.log(I.solved_charge / least)
    assert np.max(np.abs(-np.log(pmax) - minrung)) < 1e-9
    assert np.all(measure.renyi_row_entropy(p, 5000.0).array >= -np.log(pmax) - 1e-9)
    assert np.max(np.abs(measure.renyi_row_entropy(p, 5000.0).array + np.log(pmax))) < 5e-3 + np.log(n).max() / 4000


def test_row_renyi_equality_iff_prod_expected_charge_over_share_constant():
    g = scfg.Grammar.from_text('S -> "a" | "b" | "c"')
    p = g.price(charge=[3.0, 3.0, 3.0])
    for a in (0.5, 2.0, 9.0):
        assert measure.renyi_row_entropy(p, a)["S"] == pytest.approx(math.log(3), abs=1e-12)
    q = g.price(charge=[1.0, 3.0, 3.0])
    for a in (0.5, 2.0, 9.0):
        assert measure.renyi_row_entropy(q, a)["S"] < math.log(3) - 1e-4


# ------------------------------------------------------------------------------------------- the pressure
KARY_NAMES = ["branching", "ternary", "wide", "epsilon"]


@pytest.mark.parametrize("name", KARY_NAMES)
@pytest.mark.parametrize("seed", range(4))
def test_pressure_node_graded_closed_form_on_tree_grammars(name, seed):
    """II.15, II.29(b): on S -> S^a | leaves the pressure is the root of G(z) = 1 (closed form via Catalan growth
    a^a/(a-1)^(a-1)): checked at orders 0, 1/2, 1, 2 against the library's pressure (node grading)."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    ones = np.ones(len(g.productions))
    for beta in (0.0, 0.5, 1.0, 2.0):
        want = X.kary_pressure_of(name, I.P, ones, beta)
        assert measure.pressure(p, beta) == pytest.approx(want, abs=1e-8)
    # growth of the counting sequence b = P(0); decay rate r = -P(1) > 0
    assert measure.pressure(p, 1.0) < 0
    assert -measure.pressure(p, 1.0) > 0


def _window_rate(F, N):
    """Estimate of lim ln S_n / n from the start coefficients F[0..N]: a difference quotient along an
    occupied residue class (removes the polynomial prefactor to O(1/n))."""
    idx = [n for n in range(N // 2, N + 1) if F[n] > 0 and np.isfinite(F[n])]
    if len(idx) < 2:
        return None
    n1 = idx[-1]
    for n0 in reversed(idx[:-1]):
        if n1 - n0 >= 50:
            return (math.log(F[n1]) - math.log(F[n0])) / (n1 - n0)
    return None


@pytest.mark.parametrize("beta", [0.5, 1.0])
def test_pressure_against_the_size_graded_counting_sequence(grammar, beta):
    """II.15, II.22 (growth law of the counting sequence) at finite size: P(beta) is the growth rate of S_n(beta); my power-series
    counting sequence (exact up to size N = 240) gives the difference quotient (ln S_n1 - ln S_n0)/(n1 - n0) along a residue
    class, which carries an O(1/n) prefactor error: tolerance 0.02. Acyclic reach: the counting sequence is finite, P = -inf."""
    g = grammar
    I = X.make(g, 0)
    p = I.priced()
    P_lib = measure.pressure(p, beta)
    if not X.cyclic_components(g):
        assert P_lib == -math.inf
        return
    N = 240
    F = X.size_strata(g, I.P, beta, N)[g.start_index]
    est = _window_rate(F, N)
    assert est is not None
    assert P_lib == pytest.approx(est, abs=0.02)


@pytest.mark.parametrize("name", ["right_linear", "left_linear", "middle_linear", "mutual_linear", "unit_chain"])
@pytest.mark.parametrize("beta", [0.0, 0.3, 1.0, 2.0])
def test_pressure_on_the_linear_grammar_is_a_spectral_radius(name, beta):
    """II.15(e): on the linear grammars P(beta) = ln of the largest rho(M_beta|C) over the cyclic components."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 1, rho_max=0.9)
    comps = X.cyclic_components(g)
    Mb = X.powered_matrix(g, I.P, beta)
    want = max(math.log(X.component_rho(Mb, c)) for c, _ in comps)
    assert measure.pressure(I.priced(), beta) == pytest.approx(want, abs=1e-8)


@pytest.mark.parametrize("seed", [0, 1])
def test_pressure_is_convex_nonincreasing_and_signs_the_powered_sum(grammar, seed):
    """II.15(a), (b), (d): P convex and nonincreasing; Y_beta finite where P(beta) < 0 and infinite where P(beta) > 0
    (decided by my iteration from zero); the discovery exponent is the unique root of P in (0,1) when P(0) > 0."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    betas = np.linspace(0.0, 2.5, 11)
    vals = np.array([measure.pressure(p, b) for b in betas])
    if not X.cyclic_components(g):
        assert np.all(np.isneginf(vals))
        return
    assert np.all(np.diff(vals) <= 1e-9)
    assert np.all(np.diff(vals, 2) >= -1e-8)
    b0 = vals[0]
    gstar = measure.discovery_exponent(p)
    if b0 > 1e-9:
        assert 0 < gstar < 1
        assert measure.pressure(p, gstar) == pytest.approx(0.0, abs=1e-7)
    else:
        assert gstar == 0.0
    for b, v in zip(betas, vals):
        if abs(v) < 0.05 or b == 0:
            continue
        _, status = X.powered_sums_iter(g, I.P, b, maxit=20000, cap=1e9)
        assert status == ("finite" if v < 0 else "diverges"), (b, v, status)


def test_pressure_at_order_two_is_the_collision_probability():
    """II.29(b): Y_2(s) = sum_n S_n(2) (my power series), at every battery shape with a short tail."""
    for gf in BATTERY:
        g = gf()
        I = X.make(g, 2, rho_max=0.6)
        N = 80
        F = X.size_strata(g, I.P, 2.0, N)[g.start_index]
        assert F.sum() == pytest.approx(measure.collision_probability(I.priced()), rel=1e-7), gf.__name__


def _legendre_check(p, beta0, on_grid):
    h = 1e-4
    a = (measure.pressure(p, beta0 + h) - measure.pressure(p, beta0 - h)) / (2 * h)    # P'(beta0)
    tangent = a * beta0 - measure.pressure(p, beta0)
    return a, max(tangent, *(a * b - value for b, value in on_grid)), tangent


@pytest.mark.parametrize("name", ["right_linear", "branching", "ternary", "mutual", "chain", "expression", "wide"])
def test_legendre_transform_of_the_pressure(name):
    """II.29(b): h(beta) = P(beta) - beta P'(beta) = -P*(P'(beta)) with P*(a) = sup_b (a b - P(b)), where P is
    differentiable: the tangent intercept is minus the Legendre transform at the conjugate slope (a convexity statement
    on the library's own pressure, sup over a grid of 33 orders in [-2, 6] that includes beta itself: the tangent
    line never exceeds the pressure anywhere and touches it at beta)."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 3, rho_max=0.9)
    p = I.priced()
    on_grid = [(b, measure.pressure(p, b)) for b in np.linspace(-2.0, 6.0, 33)]
    for beta0 in (0.5, 1.5):
        a, sup, tangent = _legendre_check(p, beta0, on_grid)
        assert sup == pytest.approx(tangent, abs=1e-6)


@pytest.mark.parametrize("name", ["right_linear", "left_linear", "middle_linear", "branching", "ternary", "mutual",
                                  "mutual_linear", "chain", "costs", "expression", "wide", "epsilon", "parallel",
                                  "tangled", "unit_chain"])
def test_equipartition_of_the_surprisal_per_node(name):
    """II.29(c): under the law conditioned on |tau| = n, s_P(tau)/n -> lambda_1 = -P'(1) along the sizes of an occupied
    residue class. Checked at finite n = 240 on the conditional MEAN, 𝔼[s_P | |tau| = n]/n = -(sum_{|tau|=n} P ln P)/
    (n sum_{|tau|=n} P) from my power series with its beta-derivative, against the library's slope -P'(1): tolerance
    0.04 (the finite-size correction is O(1/n)). (Convergence in probability is not itself testable.)"""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 0)
    p = I.priced()
    N = 240
    F, Gd = X.size_strata(g, I.P, 1.0, N, deriv=True)
    F, Gd = F[g.start_index], Gd[g.start_index]
    idx = [n for n in range(N - 40, N + 1) if F[n] > 1e-300]
    assert idx, "no occupied size near N"
    n = idx[-1]
    cond = -Gd[n] / F[n] / n
    h = 1e-4
    slope = -(measure.pressure(p, 1 + h) - measure.pressure(p, 1 - h)) / (2 * h)
    assert cond == pytest.approx(slope, abs=0.04), (n, cond, slope)


W_II29 = 'S -> A | B\nA -> "a1" A | "a2" A | "e"\nB -> "b1" B | "b2" B | "f"'


def test_equipartition_interval_at_the_corner_of_W_II29():
    """II.29(d), W-II.29: the rows of A and B at (0.4, 0.2, 0.4) and (0.3, 0.3, 0.4); P_A(β) = ln(0.4^β + 0.2^β) and
    P_B(β) = ln(2·0.3^β) tie at β = 1, so P = max(P_A, P_B) has the left slope ln 0.3 = −1.20397… and the right slope
    (0.4 ln 0.4 + 0.2 ln 0.2)/0.6 = −1.14734… (my closed forms). The returned interval CONTAINS [−P′_+(1), −P′_−(1)]
    and is within 1e-4 of it; the size-conditioned mean surprisal per node at n ≈ 240 (my power series) lies in it up
    to the O(1/n) tolerance of II.29(c)'s test."""
    g = scfg.Grammar.from_text(W_II29)
    Q = np.array([0.5, 0.5, 0.4, 0.2, 0.4, 0.3, 0.3, 0.4])
    p = g.import_probabilities(Q)
    left = math.log(0.3)
    right = (0.4 * math.log(0.4) + 0.2 * math.log(0.2)) / 0.6
    e = measure.equipartition_interval(p)
    assert e.lower <= -right and -left <= e.upper
    assert e.lower == pytest.approx(-right, abs=1e-4) and e.upper == pytest.approx(-left, abs=1e-4)
    assert e.left_slope_lower == -e.upper and e.right_slope_upper == -e.lower
    assert e.pressure_at_one[0] <= math.log(0.6) <= e.pressure_at_one[1]       # P(1) = ln 0.6 on both sides
    N = 240
    F, Gd = X.size_strata(g, Q, 1.0, N, deriv=True)
    F, Gd = F[g.start_index], Gd[g.start_index]
    n = [k for k in range(N - 40, N + 1) if F[k] > 1e-300][-1]
    cond = -Gd[n] / F[n] / n
    assert e.lower - 0.04 <= cond <= e.upper + 0.04


def _w_ii29_branch_law(rows, n, branch):
    """My exact size-n law of s_P(τ)/n on one branch of W-II.29, CONDITIONED on the branch: a size-n derivation is
    S, then k = n − 2 stays, then the exit; on A the number j of a1-stays is Binomial(k, 0.4/0.6) given the size, on B
    every stay has the same probability. Returns (values, conditional probabilities)."""
    from scipy.stats import binom

    k = n - 2
    pS, a1, a2, e, b, f = rows
    if branch == "A":
        j = np.arange(k + 1)
        s = -(math.log(pS[0]) + j * math.log(a1) + (k - j) * math.log(a2) + math.log(e))
        return s / n, binom.pmf(j, k, a1 / (a1 + a2))
    return np.array([-(math.log(pS[1]) + k * math.log(b) + math.log(f)) / n]), np.array([1.0])


def test_equipartition_fails_at_the_corner_of_W_II29_two_point_limit_law():
    """II.29(c)'s witness W-II.29 (`PricedGrammars.Book.ChapterII.witness_equipartitionCornerGrammar_not_tendsto_codeLength`): with the rows of A and B at
    (0.4, 0.2, 0.4) and (0.3, 0.3, 0.4), "s_P(τ)/n converges in distribution to a two-point law — at λ_A = −(⅔ ln 0.4 +
    ⅓ ln 0.2) with the mass of S → ⟨A⟩ and at λ_B = −ln 0.3 with the mass of S → ⟨B⟩ — hence in probability to
    nothing": for every 0 < ε < |λ_A − λ_B| the size-conditioned mass within ε of λ_A tends to P(S → ⟨A⟩) and within ε
    of λ_B to P(S → ⟨B⟩). Exact, from the per-branch size strata: both stays of A and of B sum to 0.6, so A's and B's
    strata agree at every size (my power series) and the size-n conditioned mass of the A branch is exactly
    P(S → ⟨A⟩); within a branch my binomial law. The S row is the library's (an unequal one, so the two masses are
    told apart); checked at n = 60 … 6000, the masses within ε = 0.02 converging to (P(S→A), P(S→B)), and no constant
    c holding all but a vanishing mass within ε."""
    g = scfg.Grammar.from_text(W_II29)
    Q = np.array([0.7, 0.3, 0.4, 0.2, 0.4, 0.3, 0.3, 0.4])
    p = g.import_probabilities(Q)
    P = np.asarray(p.probabilities.array, dtype=float)
    assert pytest.approx(Q, rel=1e-12) == P
    iA, iB = g.rules.index("A"), g.rules.index("B")
    F = X.size_strata(g, P, 1.0, 80)
    assert np.allclose(F[iA], F[iB], rtol=1e-12, atol=0.0)              # the two branches' strata agree size by size
    for n in range(3, 81):
        assert P[0] * F[iA][n - 1] / F[g.start_index][n] == pytest.approx(P[0], rel=1e-12)
    rows = (P[:2], P[2], P[3], P[4], P[5], P[7])
    lam_A = -(2 / 3 * math.log(0.4) + 1 / 3 * math.log(0.2))
    lam_B = -math.log(0.3)
    assert lam_A == pytest.approx(1.14734, abs=1e-5) and lam_B == pytest.approx(1.20397, abs=1e-5)
    eps = 0.02
    assert eps < abs(lam_A - lam_B) / 2

    def masses(n, c):
        vA, wA = _w_ii29_branch_law(rows, n, "A")
        vB, wB = _w_ii29_branch_law(rows, n, "B")
        return P[0] * wA[np.abs(vA - c) < eps].sum() + P[1] * wB[np.abs(vB - c) < eps].sum()

    errs = []
    for n in (60, 240, 1000, 6000):
        mA, mB = masses(n, lam_A), masses(n, lam_B)
        errs.append(abs(mA - P[0]) + abs(mB - P[1]))
        if n >= 1000:                                                    # the two atoms are told apart by then
            for c in np.linspace(lam_A - 0.1, lam_B + 0.1, 41):          # no constant holds all the mass
                assert 1.0 - masses(n, c) >= min(P[0], P[1]) - 1e-2, (n, c)
    assert errs[-1] < errs[-2] < errs[0] and errs[-1] < 1e-3, errs


@pytest.mark.parametrize("q", [0.3, 0.55])
def test_equipartition_interval_is_lambda_one_where_the_pressure_is_differentiable(q):
    """II.29(d) at a differentiable P is (c): on A -> a1 A | a2 A | e at rows (q/2, q/2, 1 − q) the pressure is
    ln(2 (q/2)^β) (my closed form), λ(1) = −ln(q/2); the interval contains it and is narrower than 1e-6 (the chords of
    a linear function are exact). On an acyclic reach the operation is refused."""
    g = scfg.Grammar.from_text('A -> "a1" A | "a2" A | "e"')
    p = g.import_probabilities(np.array([q / 2, q / 2, 1 - q]))
    e = measure.equipartition_interval(p)
    lam = -math.log(q / 2)
    assert e.lower <= lam <= e.upper and e.upper - e.lower < 1e-6
    with pytest.raises(scfg.Refused, match="no cyclic component"):
        measure.equipartition_interval(scfg.Grammar.from_text('S -> "a" | "b" T\nT -> "c"').price())


def test_entropy_rate_per_node_is_the_pressure_slope_on_a_rigid_cycle():
    """II.29(b)/(c) in closed form: S -> a S | b with stay probability q has one derivation per size, so the
    surprisal per node is -ln q exactly in the limit, and -P'(1) = -ln q."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    p = g.price(charge=[1.0, 3.0])
    q = p.probability("S", 0)
    h = 1e-5
    slope = -(measure.pressure(p, 1 + h) - measure.pressure(p, 1 - h)) / (2 * h)
    assert slope == pytest.approx(-math.log(q), abs=1e-7)
    assert measure.pressure(p, 0.0) == pytest.approx(0.0, abs=1e-9)          # growth of the counting sequence b = 0


# ------------------------------------------------------------------------------------------ the real grammars
def test_real_grammars_entropy_ledger_diversity_and_row_entropy(real_grammar):
    """G13 on c / java / python / plsql: row entropy = Shannon entropy of the row; the ledger (I - M) l = H_row;
    entropy(start) = l(start); diversity = exp(entropy); 0 <= H_R <= ln n_R. All from my own M and linear solve."""
    g = real_grammar
    rng = np.random.default_rng(13)
    gamma, m = O.random_charge(g, rng, 1e-1, 1e1), O.random_shares(g, rng, 0.7)
    p = g.price(charge=gamma, shares=m)
    P = p.probabilities.array
    Hrow = shannon_rows(g, P)
    H = measure.row_entropy(p).array
    assert np.max(np.abs(H - Hrow)) < 1e-9
    assert np.all(H >= -1e-12) and np.all(np.log(g.n) + 1e-12 >= H)
    M = O.mean_matrix(g, P)
    led = np.linalg.solve(np.eye(len(g.n)) - M, Hrow)
    got = measure.entropy_ledger(p).array
    assert np.max(np.abs(got - led)) < 1e-8 * max(1.0, led.max())
    s = g.start_index
    assert measure.entropy(p) == pytest.approx(led[s], rel=1e-9)
    assert measure.diversity(p) == pytest.approx(math.exp(led[s]), rel=1e-9)
