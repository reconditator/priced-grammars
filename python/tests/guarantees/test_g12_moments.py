"""G12 -- moments and cumulants of the accumulated charge in pricing form.

Guarantee G12 (quoted):

    "Every moment of accumulated charge is finite; mean, variance and covariance solve one linear system in
    visitation; the variance is a visit-weighted sum of row variances, each the solved charge times its gap to the
    share-weighted arithmetic mean of the solved charges through the productions, zero only when the solved charges
    through the rule's productions are equal."

Chapter 4: II.5 (moment semantics, any signed statistic), II.6 (pricing-form sources: d_V(R) = Γ̄(R)(mom^m(R) - Γ̄(R)),
Bhatia-Davis ceiling), II.7 (cumulants: (I - M) cum_k = b_k at every order k >= 2, the source b_k the sum over
the set partitions of {1..k} into at least two blocks), II.8 (witnesses with exact values).

Oracles: `moracle.depth_moments` (raw moments 0..4 of any additive statistic by brute force over derivations grouped
by depth, tail mass < 1e-12; cumulants from raw moments) and, for the second moments, seeded Monte Carlo (5 standard
errors). The row identities use my own pricing output (`oracle.py`). Statistics are random signed vectors (seeded).
Past order four the sources are checked against an independent set-partition sum of row joint cumulants (each joint
cumulant from row moments by the moment-cumulant formula), and on II.8(c)'s rule against exact rational arithmetic.

Checked on every battery shape at random positive charges and share vectors. "Every moment is finite" is checked on
many instances up to order 4 (a finite check of a universal clause). The cut-pricing (re-chart) forms of
II.7's accumulated-charge share gaps are checked at the cut law of a cut pricing. The share gaps stop at order
three: on II.8(c)'s rule every share gap vanishes while b_4 .. b_12 are nonzero (II.8(e): b_5 = 27/25; W-II.7:
b_6 = 27/50, b_7 = -86373/6250, b_8 = -7347753/125000), so no source past order three is gap-shaped.
"""

import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import measure

SEEDS = range(3)


@pytest.mark.parametrize("seed", SEEDS)
def test_charge_mean_variance_against_brute_force(grammar, seed):
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    mom = X.depth_moments(g, I.P, I.gamma, K=2)
    var = mom[2] - mom[1] ** 2
    assert O.rel(measure.charge_mean(p).array, mom[1]) < 1e-9
    assert X.nrel(measure.charge_variance(p).array, var, atol=1e-10) < 1e-6
    assert O.rel(p.charge_variance().array, measure.charge_variance(p).array) < 1e-12


@pytest.mark.parametrize("seed", SEEDS)
def test_cumulants_up_to_four_of_charge_and_of_signed_statistics(grammar, seed):
    """II.7: cum_k for k = 1..4, the accumulated charge and a random signed statistic."""
    g = grammar
    I = X.make(g, seed, rho_max=0.7)
    p = I.priced()
    rng = np.random.default_rng(seed + 99)
    for f in (None, X.random_statistic(g, rng)):
        stat = I.gamma if f is None else f
        kap = X.cumulants_from_moments(X.depth_moments(g, I.P, stat, K=4))
        for k in range(1, 5):
            got = measure.cumulant(p, k, f).array if f is not None else measure.cumulant(p, k).array
            scale = max(1.0, np.max(np.abs(kap[k])))
            assert np.max(np.abs(got - kap[k])) <= 1e-7 * scale, (k, got, kap[k])


@pytest.mark.parametrize("seed", SEEDS)
def test_statistic_mean_variance_covariance_signed(grammar, seed):
    """II.5: phi, Var, Cov of arbitrary signed statistics (Cov by polarisation of the brute-force variance)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    rng = np.random.default_rng(seed + 7)
    f, h = X.random_statistic(g, rng), X.random_statistic(g, rng)

    def var(stat):
        m = X.depth_moments(g, I.P, stat, K=2)
        return m[1], m[2] - m[1] ** 2

    mf, vf = var(f)
    mh, vh = var(h)
    _, vs = var(f + h)
    assert np.max(np.abs(measure.statistic_mean(p, f).array - mf)) <= 1e-9 * max(1, np.abs(mf).max())
    assert np.max(np.abs(measure.statistic_variance(p, f).array - vf)) <= 1e-8 * max(1, vf.max())
    assert np.max(np.abs(measure.statistic_variance(p, h).array - vh)) <= 1e-8 * max(1, vh.max())
    cov = (vs - vf - vh) / 2
    got = measure.statistic_covariance(p, f, h).array
    assert np.max(np.abs(got - cov)) <= 1e-8 * max(1, np.abs(cov).max())
    # Cov(X, X) = Var(X); Cov symmetric; the default statistic is the charge
    assert np.max(np.abs(measure.statistic_covariance(p, f, f).array - vf)) <= 1e-8 * max(1, vf.max())
    assert np.max(np.abs(measure.statistic_covariance(p, h, f).array - got)) <= 1e-10 * max(1, np.abs(got).max())
    assert O.rel(measure.statistic_variance(p).array, measure.charge_variance(p).array) < 1e-12
    assert O.rel(measure.statistic_mean(p).array, p.solved_charge.array) < 1e-9


@pytest.mark.parametrize("seed", SEEDS)
def test_variance_is_a_visit_weighted_sum_of_row_variances(grammar, seed):
    """G12 / II.5, II.6(c): sigma^2(s) = sum_R v_s(R) d_V(R), d_V(R) = Var_R(Γ̄(·)) = Γ̄(mom^m - Γ̄) >= 0, from every start;
    and sigma^2 = (I - M)^{-1} d_V (one linear system)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    # Var_R(y^gamma) with y = Γ̄(·) (II.6(c)), under my own row law
    Eww = np.bincount(g.prod_rule, I.P * I.prod_solved_charge**2, minlength=len(g.n))
    dV = Eww - I.solved_charge**2
    dV_formula = I.solved_charge * (np.bincount(g.prod_rule, I.m * I.prod_solved_charge, minlength=len(g.n)) / g.n
                                      - I.solved_charge)
    assert X.nrel(dV_formula, dV, atol=1e-10) < 1e-6
    rv = measure.row_variance(p).array
    assert X.nrel(rv, dV, atol=1e-10) < 1e-6
    assert np.all(rv >= -1e-12 * np.maximum(1, I.solved_charge**2))
    sigma2 = np.linalg.solve(np.eye(len(g.n)) - I.M, dV_formula)
    cv = measure.charge_variance(p)
    assert X.nrel(cv.array, sigma2, atol=1e-10) < 1e-6
    for s, name in enumerate(g.rules):
        v = X.visits_oracle(g, I.M, s)
        assert abs(cv[name] - v @ dV_formula) <= 1e-8 * max(1.0, abs(sigma2[s]))


@pytest.mark.parametrize("seed", SEEDS)
def test_row_variance_is_harmonic_mean_times_gap_at_equal_shares(grammar, seed):
    """II.6(c) at m = 1: d_V(R) = HM * (AM - HM) of the solved charges through the productions; HM = Γ̄(R)."""
    g = grammar
    I = X.make(g, seed, equal_shares=True)
    p = I.priced()
    rv = measure.row_variance(p).array
    for R in range(len(g.n)):
        gbar_prod = I.prod_solved_charge[g.prod_rule == R]
        hm = len(gbar_prod) / np.sum(1 / gbar_prod)
        am = gbar_prod.mean()
        assert abs(hm - I.solved_charge[R]) <= 1e-9 * hm
        assert abs(rv[R] - hm * (am - hm)) <= 1e-8 * max(1.0, hm * am)
        # Bhatia-Davis ceiling (II.6(f)) for the row law: Var <= (max - mean)(mean - min)
        if len(gbar_prod) > 1:
            assert rv[R] <= (gbar_prod.max() - I.solved_charge[R]) * (I.solved_charge[R] - gbar_prod.min()) * (1 + 1e-9) + 1e-12


def test_row_variance_is_zero_exactly_when_the_expected_charges_through_the_row_are_equal():
    """G12's 'zero only when ...': equal Γ̄(·) gives zero, unequal Γ̄(·) gives a strictly positive row variance."""
    g = scfg.Grammar.from_text('S -> "a" | "b" | "c"')
    p = g.price(charge=[2.0, 2.0, 2.0])
    assert measure.row_variance(p)["S"] == pytest.approx(0.0, abs=1e-14)
    assert measure.charge_variance(p)["S"] == pytest.approx(0.0, abs=1e-14)
    q = g.price(charge=[1.0, 2.0, 2.0])
    assert measure.row_variance(q)["S"] > 1e-3
    # a row with one production is a point mass
    g1 = scfg.Grammar.from_text('S -> A A\nA -> "x"')
    assert measure.row_variance(g1.price())["S"] == pytest.approx(0.0, abs=1e-14)
    # equal solved charges through two different-looking productions (the second stays equal after re-solving)
    g2 = scfg.Grammar.from_text('S -> A | "e"\nA -> "x"')
    p2 = g2.price(charge=[1.0, 2.0, 1.0])       # w(S->A) = 1 + 1 = 2 = w(S->e)
    assert p2.solved_charge_through[("S", 0)] == pytest.approx(p2.solved_charge_through[("S", 1)])
    assert measure.row_variance(p2)["S"] == pytest.approx(0.0, abs=1e-14)
    # ... but the variance of the whole accumulated charge from S is still zero here: every derivation costs 2
    assert measure.charge_variance(p2)["S"] == pytest.approx(0.0, abs=1e-12)


def test_row_variance_positive_for_every_row_with_unequal_expected_charges(grammar):
    g = grammar
    I = X.make(g, 4)
    rv = measure.row_variance(I.priced()).array
    for R in range(len(g.n)):
        gbar_prod = I.prod_solved_charge[g.prod_rule == R]
        if np.ptp(gbar_prod) > 1e-6 * gbar_prod.max():
            assert rv[R] > 0
        if len(gbar_prod) == 1:
            assert abs(rv[R]) <= 1e-9 * I.solved_charge[R] ** 2


@pytest.mark.parametrize("cap", [2, 4])
def test_every_moment_is_finite(grammar, cap):
    """II.3 / G12: all moments of the accumulated charge to order 4 are finite and the cumulants real, at
    extreme charge ratios and share spreads (checked on many instances; the universal clause cannot be proved here)."""
    g = grammar
    rng = np.random.default_rng(cap)
    for _ in range(6):
        gamma = O.random_charge(g, rng, 1e-3, 1e3)
        m = O.random_shares(g, rng, 2.0)
        p = g.price(charge=gamma, shares=m)
        for k in range(1, 5):
            c = measure.cumulant(p, k)
            assert np.all(np.isfinite(c.array))
        var = measure.charge_variance(p).array
        assert np.all(np.isfinite(var)) and np.all(var >= -1e-9 * p.solved_charge.array**2)


MC = ["acyclic", "right_linear", "branching", "mutual", "costs"]


@pytest.mark.parametrize("name", MC)
def test_monte_Carlo_variance_of_the_accumulated_charge(name):
    """II.5 by simulation: the sample variance of Gamma(tau) matches charge_variance[start] (relative error of a
    sample variance is about sqrt((kurtosis - 1)/n); we allow 6 times a bootstrap-free estimate from the sample's
    own fourth moment)."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 2, rho_max=0.6)
    p = I.priced()
    n = 6000
    batch = p.sample(n, seed=np.random.default_rng(31))
    acc = np.array([d.accumulated_charge(p.charge) for d in batch])
    var_hat = acc.var(ddof=1)
    c4 = np.mean((acc - acc.mean()) ** 4)
    se = np.sqrt(max(c4 - var_hat**2, 0.0) / n)
    assert abs(var_hat - measure.charge_variance(p)[g.rules[g.start_index]]) <= 6 * se + 1e-12


# ---------------------------------------------------------------------------------------- II.8 witnesses
def _one_rule(charges, m=None):
    g = scfg.Grammar.from_text("R -> " + " | ".join(f'"t{i}"' for i in range(len(charges))))
    return g.price(charge=list(map(float, charges)), shares=m)


def _b(p, k):
    """The cumulant source b_k = (I - M) cum_k, read off the library's cumulants with my mean matrix."""
    g = p.grammar
    M = O.mean_matrix(g, p.probabilities.array)
    return (np.eye(len(g.n)) - M) @ measure.cumulant(p, k).array


@pytest.mark.parametrize("charges,b3", [((1, 2, 2, 2), -6 / 125), ((2, 1, 1, 1), 30 / 343), ((1, 2, 2), 0.0)])
def test_II8a_third_source_is_sign_indefinite(charges, b3):
    p = _one_rule(charges)
    assert _b(p, 3)[0] == pytest.approx(b3, abs=1e-12)
    if charges == (1, 2, 2):
        assert measure.row_variance(p)["R"] == pytest.approx(1 / 4, abs=1e-12)   # d_V = 1/4 while b_3 = 0


def _g_n_grammar(top_first):
    """II.8(b): G terminal at charges (3,1), N terminal at (2,6/5), R -> G | N (or N | G) at charges (1,2)."""
    first, second = ("G", "N") if top_first else ("N", "G")
    g = scfg.Grammar.from_text(f'''
        R -> {first} | {second}
        G -> "g1" | "g2"
        N -> "n1" | "n2"
    ''')
    charge = {("R", 0): 1.0, ("R", 1): 2.0, ("G", 0): 3.0, ("G", 1): 1.0, ("N", 0): 2.0, ("N", 1): 6 / 5}
    return g.price(charge=charge)


def test_II8b_not_a_function_of_the_expected_charge_marginal():
    p, q = _g_n_grammar(True), _g_n_grammar(False)
    # the same pricing row and the same d_V
    assert measure.row_variance(p)["R"] == pytest.approx(35 / 144, abs=1e-12)
    assert measure.row_variance(q)["R"] == pytest.approx(35 / 144, abs=1e-12)
    assert sorted(p.solved_charge_through.row("R")) == pytest.approx([5 / 2, 7 / 2])
    assert _b(p, 3)[p.grammar.rule_index("R")] == pytest.approx(-343 / 864, abs=1e-12)
    assert _b(q, 3)[q.grammar.rule_index("R")] == pytest.approx(413 / 864, abs=1e-12)


def test_II8c_fourth_source_survives_equal_expected_charges():
    g = scfg.Grammar.from_text('''
        R -> G | N
        G -> "g1" | "g2"
        N -> "n1" | "n2"
    ''')
    p = g.price(charge={("R", 0): 1.0, ("R", 1): 1.0, ("G", 0): 3.0, ("G", 1): 1.0, ("N", 0): 2.0, ("N", 1): 6 / 5})
    assert p.solved_charge_through.row("R") == pytest.approx([5 / 2, 5 / 2])
    assert _b(p, 2)[0] == pytest.approx(0.0, abs=1e-12)
    assert _b(p, 3)[0] == pytest.approx(0.0, abs=1e-12)
    assert _b(p, 4)[0] == pytest.approx(27 / 100, abs=1e-12)


def test_II8d_visit_tensor_separation_at_k4():
    """b_4 differs by 27/80 between two rules with equal mean rows (II.8(d))."""
    ch = {("G", 0): 3.0, ("G", 1): 1.0, ("N", 0): 2.0, ("N", 1): 6 / 5}
    g1 = scfg.Grammar.from_text('R -> G | N\nG -> "g1" | "g2"\nN -> "n1" | "n2"')
    p1 = g1.price(charge={("R", 0): 1.0, ("R", 1): 1.0, **ch})
    g2 = scfg.Grammar.from_text('R -> G N | ε\nG -> "g1" | "g2"\nN -> "n1" | "n2"')
    p2 = g2.price(charge={("R", 0): 1.0, ("R", 1): 4.0, **ch})
    # equal mean rows: both rules draw (1/2, 1/2) and carry equal solved charges (R: 5/2 each, R'': 4 each)
    assert p1.probabilities.row("R") == pytest.approx([0.5, 0.5])
    assert p2.probabilities.row("R") == pytest.approx([0.5, 0.5])
    d = _b(p2, 4)[0] - _b(p1, 4)[0]
    assert abs(d) == pytest.approx(27 / 80, abs=1e-9)


# ------------------------------------------------------------------------------ at a cut pricing (II.D13, II.27)
import l4families as F  # noqa: E402


@pytest.mark.parametrize("seed", range(2))
@pytest.mark.parametrize("fam", ["below", "diversity"])
def test_cut_pricing_forms(grammar, seed, fam):
    """Standing clause II.D13: at the cut law P of a cut pricing, (i) the cumulants (k <= 4) of any signed statistic
    are the universal forms on the full-grammar mean matrix (brute force over derivations of the cut law); (ii) the
    accumulated-charge forms (variance as the visit-weighted share gaps, cumulants of X^{gamma'}) hold at the re-chart
    triple (gamma', m', Γ̄', Γ̄'(·)) for every positive charge gamma' on G -- the priced law at (gamma', m') is the cut law."""
    g = grammar
    rng = np.random.default_rng(seed + 7)
    p = g.price(charge=F.BelowCharge() if fam == "below" else scfg.DiversityCharge(), shares=O.random_shares(g, rng, 0.5))
    assert p.cut
    P = p.probabilities.array
    M = O.mean_matrix(g, P)
    assert O.rho(M) < 0.98
    # (i) a signed statistic
    f = X.random_statistic(g, rng)
    kap = X.cumulants_from_moments(X.depth_moments(g, P, f, K=4))
    for k in range(1, 5):
        got = measure.cumulant(p, k, f).array
        scale = max(1.0, np.max(np.abs(kap[k])))
        assert np.max(np.abs(got - kap[k])) <= 1e-7 * scale, (k, got, kap[k])
    # (ii) the re-chart reading at gamma'
    gp = O.random_charge(g, rng, 0.2, 5)
    d = np.bincount(g.prod_rule, P * gp, minlength=len(g.n))
    gbar_prime = np.linalg.solve(np.eye(len(g.n)) - M, d)
    mp = O.read_off(g, gp, P)
    q = g.price(charge=gp, shares=mp)                                  # the re-charted pricing: the same law
    assert O.rel(q.probabilities.array, P) < 1e-8
    assert O.rel(q.solved_charge.array, gbar_prime) < 1e-8
    kap = X.cumulants_from_moments(X.depth_moments(g, P, gp, K=4))
    assert O.rel(measure.charge_mean(q).array, kap[1]) < 1e-8
    for k in range(1, 5):
        got = measure.cumulant(p, k, gp).array
        scale = max(1.0, np.max(np.abs(kap[k])))
        assert np.max(np.abs(got - kap[k])) <= 1e-7 * scale, (k, got, kap[k])
        assert np.max(np.abs(measure.cumulant(q, k).array - kap[k])) <= 1e-7 * scale
    # the variance is the visit-weighted sum of share gaps d_V(R) = Γ̄'(R)(mom^{m'}(R) - Γ̄'(R)) at the re-chart triple
    gbar_prod_prime = O.through_of(g, gp, gbar_prime)
    A = np.bincount(g.prod_rule, mp * gbar_prod_prime, minlength=len(g.n)) / g.n
    dV = gbar_prime * (A - gbar_prime)
    got_var = np.linalg.solve(np.eye(len(g.n)) - M, dV)
    assert np.max(np.abs(got_var - kap[2])) < 1e-7 * max(1.0, np.max(np.abs(kap[2])))


def test_cut_triple_is_not_the_accumulated_charge_witness():
    """W-II.27: at the cut triple the charge mean is Γ̄^cut(A) = 1.2808 only for the piece; the accumulated gamma_cut
    charge of the cut law on G has mean 1.8423 and the third/fourth cumulants are the ones of THAT law."""
    class Fixed(scfg.ComponentCharge):
        def of_component(self, grammar, component, below):
            return np.array([0.5 if (pr.rule, pr.index) == ("A", 0) else 1.0 for pr in grammar.productions
                             if grammar.rule_index(pr.rule) in set(component)])
    g = scfg.Grammar.from_text('A -> A T | "a"\nT -> "t1" | "t2"')
    p = g.price(charge=Fixed())
    P = p.probabilities.array
    gc = p.charge.array
    kap = X.cumulants_from_moments(X.depth_moments(g, P, gc, K=4))
    assert kap[1][g.rule_index("A")] == pytest.approx(1.8423, abs=1e-4)
    assert measure.cumulant(p, 3, gc).array == pytest.approx(kap[3], rel=1e-7, abs=1e-9)


# ------------------------------------------------------------------------------------------ the real grammars
def test_real_grammars_mean_and_variance_of_the_accumulated_charge(real_grammar):
    """G12 on c / java / python / plsql: mean = Γ̄ = (I - M)^{-1} d, variance = (I - M)^{-1} d_V with the pricing-form
    row variance d_V = Γ̄ (mom^m - Γ̄) >= 0, all from my own M and linear solves."""
    g = real_grammar
    rng = np.random.default_rng(12)
    gamma, m = O.random_charge(g, rng, 1e-1, 1e1), O.random_shares(g, rng, 0.7)
    p = g.price(charge=gamma, shares=m)
    P, gbar = p.probabilities.array, p.solved_charge.array
    A = np.eye(len(g.n)) - O.mean_matrix(g, P)
    d = np.bincount(g.prod_rule, P * gamma)
    assert O.rel(measure.charge_mean(p).array, np.linalg.solve(A, d)) < 1e-8
    gbar_prod = O.through_of(g, gamma, gbar)
    Am = np.bincount(g.prod_rule, m * gbar_prod) / g.n
    dV = gbar * (Am - gbar)
    assert np.all(dV >= -1e-9 * gbar ** 2)
    var = np.linalg.solve(A, dV)
    got = measure.charge_variance(p).array
    # Γ̄ (mom^m - Γ̄) is rounded at about 1e-16 Γ̄², also at a rule of one production, whose variance is zero
    assert np.max(np.abs(got - var) / np.maximum(var, 1e-9 * gbar ** 2)) < 1e-6


# ---------------------------------------------------------------------- every order (II.7, II.7-W, II.8(e))
from fractions import Fraction  # noqa: E402
from math import factorial  # noqa: E402

from witnesses import W_II_8_c  # noqa: E402


def _set_partitions(items):
    """Every set partition of the list `items`, as lists of blocks."""
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in _set_partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def _joint_cumulant(weights, columns):
    """The joint cumulant of the variables `columns` (each a list over outcomes) under `weights`, by the
    moment-cumulant formula over the set partitions of the variables (exact when the inputs are fractions)."""
    n = len(columns)
    total = 0
    for part in _set_partitions(list(range(n))):
        b = len(part)
        term = (-1) ** (b - 1) * factorial(b - 1)
        for block in part:
            moment = 0
            for w, outcome in zip(weights, range(len(weights))):
                prod = w
                for i in block:
                    prod = prod * columns[i][outcome]
                moment = moment + prod
            term = term * moment
        total = total + term
    return total


def _partition_source(weights, y, aggregates, k):
    """b_k = Σ over the set partitions of {1..k} into at least two blocks of the row joint cumulant of one block
    quantity per block (y for a singleton, the offspring aggregate br_j for a block of size j)."""
    total = 0
    for part in _set_partitions(list(range(k))):
        if len(part) < 2:
            continue
        total = total + _joint_cumulant(weights, [y if len(b) == 1 else aggregates[len(b)] for b in part])
    return total


@pytest.mark.parametrize("seed", range(2))
def test_sources_at_every_order_are_the_set_partition_sums(grammar, seed):
    """II.7: (I − M) cum_k = b_k with b_k the set-partition sum, k = 2..6, the charge and a signed statistic."""
    g = grammar
    I = X.make(g, seed, rho_max=0.7)
    p = I.priced()
    P = p.probabilities.array
    M = O.mean_matrix(g, P)
    C = g.C_sparse.toarray()
    rng = np.random.default_rng(seed + 5)
    for f in (None, X.random_statistic(g, rng)):
        stat = p.charge.array if f is None else f
        cums = {j: measure.cumulant(p, j, f).array for j in range(1, 7)}
        y = stat + C @ cums[1]
        for k in range(2, 7):
            source = measure.cumulant_source(p, k, f).array
            np.testing.assert_allclose((np.eye(len(g.rules)) - M) @ cums[k], source,
                                       atol=1e-8 * max(1.0, np.abs(source).max()))
            aggregates = {j: C @ cums[j] for j in range(2, k)}
            for R in range(len(g.rules)):
                rows = np.flatnonzero(g.prod_rule == R)
                want = _partition_source(list(P[rows]), list(y[rows]),
                                         {j: list(a[rows]) for j, a in aggregates.items()}, k)
                assert source[R] == pytest.approx(want, rel=1e-7, abs=1e-8 * max(1.0, np.abs(source).max()))


def _witness_exact_sources(k):
    """II.8(c)'s rule in exact rationals: children G (rows (1/4, 3/4) on charges (3, 1)) and N (rows
    (3/8, 5/8) on charges (2, 6/5)), each taken with probability 1/2, y = 5/2 at both."""
    children = [([Fraction(1, 4), Fraction(3, 4)], [Fraction(3), Fraction(1)]),
                ([Fraction(3, 8), Fraction(5, 8)], [Fraction(2), Fraction(6, 5)])]
    cum = [{j: _joint_cumulant(w, [x] * j) for j in range(1, k)} for w, x in children]
    y = [1 + cum[0][1], 1 + cum[1][1]]
    assert y[0] == y[1] == Fraction(5, 2)
    return _partition_source([Fraction(1, 2)] * 2, y, {j: [cum[0][j], cum[1][j]] for j in range(2, k)}, k)


def test_E_II_8_e_and_W_II_7_sources_on_the_equal_charge_rule():
    """II.8(e) (b_5 = 27/25) and W-II.7 (b_6, b_7, b_8 exact; nonzero from 4 through 12) while every share gap
    at R vanishes: no source past order three is gap-shaped."""
    p = W_II_8_c.priced()
    R = p.grammar.rule_index("R")
    assert p.solved_charge_through.row("R") == pytest.approx([5 / 2, 5 / 2])
    for k, exact in W_II_8_c.SOURCES.items():
        assert _witness_exact_sources(k) == exact
        assert measure.cumulant_source(p, k).array[R] == pytest.approx(float(exact), rel=1e-10)
    for k in range(4, 13):
        assert abs(measure.cumulant_source(p, k).array[R]) > 1e-3
    # Gap^m_R(g) = Cov_R(Γ̄(·), g)/Γ̄(R) vanishes for every g: Γ̄(·) is constant on R
    rng = np.random.default_rng(0)
    rows = p.probabilities.row("R")
    through = np.array(p.solved_charge_through.row("R"))
    for _ in range(3):
        h = rng.normal(size=2)
        assert abs(np.dot(rows, through * h) - np.dot(rows, through) * np.dot(rows, h)) < 1e-14


def test_E_II_7_five_at_equal_expected_charges_b5_is_ten_cov_br2_br3():
    """II.7-five: at a rule with equal solved charges b_5 = 10 Cov_R(br_2, br_3)."""
    p = W_II_8_c.priced()
    g = p.grammar
    R = g.rule_index("R")
    C = g.C_sparse.toarray()
    br2, br3 = C @ measure.cumulant(p, 2).array, C @ measure.cumulant(p, 3).array
    rows = np.flatnonzero(g.prod_rule == R)
    w = p.probabilities.array[rows]
    cov = np.dot(w, br2[rows] * br3[rows]) - np.dot(w, br2[rows]) * np.dot(w, br3[rows])
    assert measure.cumulant_source(p, 5).array[R] == pytest.approx(10 * cov, rel=1e-12)


def test_E_II_7_reads_the_first_order_with_two_big_blocks_is_four():
    """II.7-reads: for k ≤ 3 every set partition has at most one block of size ≥ 2; {1..4} has one into at
    least two blocks with two such blocks (a count on my own partitions: no code of the package runs)."""
    big = lambda part: sum(len(b) >= 2 for b in part)  # noqa: E731
    for k in range(4):
        assert all(big(part) <= 1 for part in _set_partitions(list(range(k))))
    assert any(len(part) >= 2 and big(part) == 2 for part in _set_partitions(list(range(4))))
