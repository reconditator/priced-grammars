"""G61 -- the divergence between two pricings on one skeleton; the surprisal shift; the two-law powered system.

Guarantee G61 (quoted):

    "The divergence between two pricings on one skeleton is the visit-weighted sum of row divergences, each in
    pricing form, finite, zero exactly when the rows agree on the reachable rules; the surprisal shift is its
    pointwise reading; the two-law powered system exists at every order in `[0, 1]` and gives the Rényi divergences
    below a critical order, which one spectral radius per cyclic component bounds and, on the path class, equals."

Chapters 4 and 9: II.D14, II.28 (a) ledger KL_s(P||Q) = sum_R v^P_s(R) KL_R, KL_R = ln(Γ̄/Γ̄') + <ln m - ln m'> + <ln Γ̄'(·) - ln Γ̄(·)>,
(b) 𝔼_P[s_Q - s_P] = KL and its variance is II.5's linear solve at lr, (c) Z_alpha, D_alpha, the critical order alpha_c;
II.33 (radius bound: rho(M^(alpha)|C) > 1 => Z_alpha = inf; sharp on the linear grammars).

Oracles (independent): row KL from my two pricing outputs (`oracle.py`); the law's expectation of the statistic
lr_p = ln(P_p/Q_p) by brute force over derivations (`moracle.depth_moments`); the explicit derivation list on small
grammars; `moracle.two_law_sums_iter` (least solution of the two-law system by iteration from zero), my own M^(alpha)
and my own bisection for alpha_C; seeded Monte Carlo of the surprisal shift on sampled derivations, using my own product
formula for P(tau) over the nodes.

Checked on every battery shape for 3 seeded pairs of random positive charges and share vectors. "Zero exactly when the
rows agree" is checked on constructed equal-row pairs (a charge rescale, an identical pricing, a re-pricing with the
same law and different charge, rows that differ only below the start) and unequal pairs. The mask case (II.D14) is read
on the full skeleton (P a mask pricing, Q strictly positive: KL and D_0 in `test_mask_case`) and on the restriction
(`test_mask_case_on_the_restriction`); bijection invariance is checked on one relabelling of the productions only.
"""

import itertools
import math

import moracle as X
import numpy as np
import oracle as O
import pytest
from scipy.optimize import brentq

import scfg
from scfg import measure

SEEDS = range(3)


def pair(g, seed, rho_max=0.8):
    return X.make(g, seed, rho_max=rho_max), X.make(g, seed + 1000, rho_max=rho_max)


def row_kl(g, P, Q):
    return np.bincount(g.prod_rule, P * np.log(P / Q), minlength=len(g.n))


@pytest.mark.parametrize("seed", SEEDS)
def test_divergence_is_the_visit_weighted_sum_of_row_divergences(grammar, seed):
    """II.28(a): KL_s = sum_R v^P_s(R) KL_R = 𝔼_P[ln P(tau)/Q(tau)] (brute force), from every start; >= 0; finite."""
    g = grammar
    A, B = pair(g, seed)
    p, q = A.priced(), B.priced()
    klr = row_kl(g, A.P, B.P)
    lr = np.log(A.P / B.P)
    mom = X.depth_moments(g, A.P, lr, K=1)
    for s, name in enumerate(g.rules):
        v = X.visits_oracle(g, A.M, s)
        kl = measure.divergence(p, q, start=name)
        assert math.isfinite(kl) and kl >= -1e-12
        assert kl == pytest.approx(float(v @ klr), rel=1e-9, abs=1e-12)
        assert kl == pytest.approx(mom[1][s], rel=1e-8, abs=1e-10)
        assert p.divergence(q, start=name) == pytest.approx(kl, rel=1e-14, abs=1e-14)
    assert np.max(np.abs(measure.row_divergence(p, q).array - klr)) < 1e-9


@pytest.mark.parametrize("seed", SEEDS)
def test_row_divergence_in_pricing_form(grammar, seed):
    """II.28(a): KL_R = ln(Γ̄/Γ̄') + <ln m - ln m'>_R + <ln Γ̄'(·) - ln Γ̄(·)>_R (averages under P(.|R)); at equal shares
    ln(Γ̄/Γ̄') + <ln(Γ̄'(·)/Γ̄(·))>."""
    g = grammar
    A, B = pair(g, seed)
    p, q = A.priced(), B.priced()
    def avg(x):
        return np.bincount(g.prod_rule, A.P * x, minlength=len(g.n))
    form = (np.log(A.solved_charge / B.solved_charge) + avg(np.log(A.m) - np.log(B.m))
            + avg(np.log(B.prod_solved_charge) - np.log(A.prod_solved_charge)))
    got = measure.row_divergence(p, q).array
    assert np.max(np.abs(got - form)) < 1e-8
    assert np.max(np.abs(got - row_kl(g, A.P, B.P))) < 1e-8
    # equal shares on both sides
    A1, B1 = X.make(g, seed, equal_shares=True), X.make(g, seed + 77, equal_shares=True)
    got1 = measure.row_divergence(A1.priced(), B1.priced()).array
    form1 = np.log(A1.solved_charge / B1.solved_charge) + np.bincount(
        g.prod_rule, A1.P * np.log(B1.prod_solved_charge / A1.prod_solved_charge), minlength=len(g.n))
    assert np.max(np.abs(got1 - form1)) < 1e-8
    assert np.all(got1 >= -1e-12) and np.all(got >= -1e-12)          # row KL is a KL


SMALL = ["acyclic", "right_linear", "left_linear", "middle_linear", "branching", "ternary", "mutual_linear",
         "epsilon", "unit_chain"]


@pytest.mark.parametrize("name", SMALL)
def test_divergence_by_explicit_enumeration(name):
    import grammars as G
    g = getattr(G, name)()
    for seed in range(12):
        A = X.make(g, seed, rho_max=0.5)
        B = X.make(g, seed + 500, rho_max=0.5)
        counts, _ = X.all_derivations(g, g.start_index, 14 if len(g.n) == 1 else 12)
        lp, lq = counts @ np.log(A.P), counts @ np.log(B.P)
        pr = np.exp(lp)
        if 1 - pr.sum() < 1e-6:
            break
    else:
        pytest.skip("no instance with a small enough tail")
    kl = float(pr @ (lp - lq))
    assert measure.divergence(A.priced(), B.priced()) == pytest.approx(kl, abs=2e-5 + 1e-4 * abs(kl))


def test_zero_exactly_when_the_rows_agree_on_the_reachable_rules(grammar):
    g = grammar
    A = X.make(g, 1)
    p = A.priced()
    assert measure.divergence(p, p) == pytest.approx(0.0, abs=1e-12)
    # a charge rescale leaves the pricing output (G5): same rows, divergence 0
    assert measure.divergence(p, g.price(charge=A.gamma * 7.5, shares=A.m)) == pytest.approx(0.0, abs=1e-9)
    # a different pricing: strictly positive unless the rows happen to agree
    B = X.make(g, 2)
    kl = measure.divergence(p, B.priced())
    if np.any(g.n > 1) and np.max(np.abs(A.P - B.P)) > 1e-6:
        assert kl > 1e-9


def test_rows_that_agree_below_the_start_give_zero_from_below_and_positive_from_above():
    """Local zero: the chain grammar S -> s S | T, T -> T T | (T) | D, D -> 0 | 1. Changing only S's shares changes S's
    row (and Γ̄(S)) but not T's or D's (bottom-up solve, G11): KL from T and D is 0, from S it is positive."""
    import grammars as G
    g = G.chain()
    p = g.price()
    q = p.with_shares({"S": [0.4, 1.6]})
    assert measure.divergence(p, q, start="T") == pytest.approx(0.0, abs=1e-12)
    assert measure.divergence(p, q, start="D") == pytest.approx(0.0, abs=1e-12)
    assert measure.divergence(p, q, start="S") > 1e-4
    rd = measure.row_divergence(p, q)
    assert rd["T"] == pytest.approx(0.0, abs=1e-12) and rd["S"] > 1e-4


def test_same_law_at_two_charges_has_zero_divergence():
    """Two charges in the inference cone price the same law at equal shares: P = Q, KL = 0 (G70 / G61)."""
    import grammars as G
    g = G.acyclic()
    A = X.make(g, 0, equal_shares=True)
    p = A.priced()
    found = measure.infer_charge(p)
    assert found.nonempty
    other = g.price(charge=found.charge.array)
    assert O.rel(other.probabilities.array, A.P) < 1e-9
    assert measure.divergence(other, p) == pytest.approx(0.0, abs=1e-9)
    assert measure.divergence(p, other) == pytest.approx(0.0, abs=1e-9)


# ------------------------------------------------------------------------------------ the surprisal shift
def _prod_index(g):
    return {(pr.rule, pr.index): i for i, pr in enumerate(g.productions)}


def _count_vector(g, d, idx):
    c = np.zeros(len(g.productions))
    for node in d.nodes():
        c[idx[(node.production.rule, node.production.index)]] += 1
    return c


@pytest.mark.parametrize("name", ["acyclic", "right_linear", "branching", "mutual", "chain", "costs", "tangled"])
def test_surprisal_probability_and_shift_pointwise(name):
    """II.D14: P(tau) = prod_nodes P(p_u|R_u); s_P = -ln P(tau); s_Q - s_P = ln(P(tau)/Q(tau)) = sum_nodes lr_p."""
    import grammars as G
    g = getattr(G, name)()
    A, B = pair(g, 1)
    p, q = A.priced(), B.priced()
    idx = _prod_index(g)
    for d in p.sample(120, seed=5):
        c = _count_vector(g, d, idx)
        lnP, lnQ = float(c @ np.log(A.P)), float(c @ np.log(B.P))
        assert measure.derivation_probability(p, d) == pytest.approx(math.exp(lnP), rel=1e-9)
        assert measure.surprisal(p, d) == pytest.approx(-lnP, rel=1e-9, abs=1e-12)
        assert measure.surprisal_shift(p, q, d) == pytest.approx(lnP - lnQ, rel=1e-9, abs=1e-10)
        assert measure.surprisal(q, d) - measure.surprisal(p, d) == pytest.approx(lnP - lnQ, rel=1e-9, abs=1e-10)


@pytest.mark.parametrize("name", ["right_linear", "branching", "mutual", "chain", "costs", "tangled"])
def test_surprisal_shift_mean_is_KL_and_variance_is_the_linear_solve(name):
    """II.28(b): 𝔼_P[s_Q - s_P] = KL_s(P||Q) (Monte Carlo, 5 SE) and Var = II.5 at lr (brute-force cumulant; and
    Monte Carlo)."""
    import grammars as G
    g = getattr(G, name)()
    A, B = pair(g, 2, rho_max=0.7)
    p, q = A.priced(), B.priced()
    lr = np.log(A.P / B.P)
    mom = X.depth_moments(g, A.P, lr, K=2)
    s = g.start_index
    var = mom[2][s] - mom[1][s] ** 2
    assert measure.surprisal_shift_variance(p, q) == pytest.approx(var, rel=1e-7, abs=1e-10)
    n = 5000
    batch = p.sample(n, seed=np.random.default_rng(9))
    shifts = np.array([measure.surprisal_shift(p, q, d) for d in batch])
    se = shifts.std(ddof=1) / math.sqrt(n)
    assert abs(shifts.mean() - measure.divergence(p, q)) <= 5 * se + 1e-12
    c4 = np.mean((shifts - shifts.mean()) ** 4)
    se_v = math.sqrt(max(c4 - shifts.var(ddof=1) ** 2, 0.0) / n)
    assert abs(shifts.var(ddof=1) - var) <= 5 * se_v + 1e-12


# ------------------------------------------------------------------------- the two-law powered system
ALPHAS_IN = [0.0, 0.25, 0.5, 0.9, 1.0]


@pytest.mark.parametrize("seed", SEEDS)
def test_two_law_powered_system_on_the_unit_interval(grammar, seed):
    """II.28(c): Z_alpha is the least solution of the two-law system (my iteration from zero); Z_1 = 1; Z_alpha in
    (0, 1] on [0,1]; ln Z_alpha(s) convex; D_alpha nondecreasing; D_alpha -> KL as alpha -> 1; the left derivative of
    ln Z at 1 is KL."""
    g = grammar
    A, B = pair(g, seed)
    p, q = A.priced(), B.priced()
    s = g.start_index
    name = g.rules[s]
    lnZ = {}
    for a in [0.0, 0.1, 0.25, 0.4, 0.5, 0.6, 0.75, 0.9, 1.0]:
        Z = measure.two_law_powered_sums(p, q, a).array
        Zo, status = X.two_law_sums_iter(g, A.P, B.P, a)
        assert status == "finite"
        assert X.nrel(Z, Zo) < 1e-9
        assert np.all(Z > 0) and np.all(Z <= 1 + 1e-12)
        lnZ[a] = math.log(Z[s])
    assert all(abs(v) < 1e-9 for v in measure.two_law_powered_sums(p, q, 1.0).array - 1.0)
    keys = sorted(lnZ)
    assert all(lnZ[a] <= 1e-12 for a in keys)
    for i in range(1, len(keys) - 1):                               # convexity on the grid (nonuniform spacing)
        a0, a1, a2 = keys[i - 1], keys[i], keys[i + 1]
        lin = lnZ[a0] + (lnZ[a2] - lnZ[a0]) * (a1 - a0) / (a2 - a0)
        assert lnZ[a1] <= lin + 1e-9
    D = [measure.renyi_divergence(p, q, a) for a in (0.0, 0.1, 0.25, 0.5, 0.75, 0.9)]
    assert all(x >= -1e-12 for x in D) and all(x <= y + 1e-9 for x, y in itertools.pairwise(D))
    kl = measure.divergence(p, q)
    assert D[-1] <= kl + 1e-9
    assert measure.renyi_divergence(p, q, 1.0) == pytest.approx(kl, rel=1e-12, abs=1e-14)
    assert measure.renyi_divergence(p, q, 0.5) == pytest.approx(math.log(math.exp(lnZ[0.5])) / (0.5 - 1), rel=1e-9)
    h = 1e-4
    near = measure.renyi_divergence(p, q, 1 - h)
    assert near == pytest.approx(kl, abs=max(50 * h * abs(kl), 5e-4))
    d1 = (0.0 - math.log(measure.two_law_powered_sums(p, q, 1 - h)[name])) / h
    d2 = (0.0 - math.log(measure.two_law_powered_sums(p, q, 1 - 2 * h)[name])) / (2 * h)
    assert 2 * d1 - d2 == pytest.approx(kl, rel=1e-3, abs=2e-5)   # Richardson: left derivative at alpha = 1


def _alpha_C(g, P, Q, comp, amax=60.0):
    def f(a):
        return math.log(O.rho(O.mean_matrix(g, P**a * Q ** (1 - a))[np.ix_(comp, comp)]))
    if f(amax) < 0:
        return math.inf
    return brentq(f, 1.0, amax, xtol=1e-13)


@pytest.mark.parametrize("seed", SEEDS)
def test_critical_order_is_bounded_by_one_radius_per_cyclic_component(grammar, seed):
    """II.33(b), (c): alpha_C = sup{alpha >= 1 : rho(M^(alpha)|C) <= 1}; the library's order bound is min_C alpha_C and
    alpha_c <= that bound. alpha_c itself is checked against my iteration (finite below, diverging above, margin
    0.04); sharp on the linear grammars. Acyclic reach: inf."""
    g = grammar
    A, B = pair(g, seed)
    p, q = A.priced(), B.priced()
    comps = X.cyclic_components(g)
    bound = measure.divergence_order_bound(p, q)
    alpha_c = measure.divergence_order(p, q)
    if not comps:
        assert alpha_c == math.inf and bound == math.inf
        return
    want = min(_alpha_C(g, A.P, B.P, c) for c, _ in comps)
    assert bound == pytest.approx(want, rel=1e-8) or (math.isinf(bound) and math.isinf(want))
    assert alpha_c <= bound * (1 + 1e-9)
    assert alpha_c >= 1.0
    if math.isinf(alpha_c) or alpha_c > 40:
        return
    below = alpha_c - 0.04 if alpha_c > 1.05 else None
    if below is not None:
        _, st = X.two_law_sums_iter(g, A.P, B.P, below, maxit=300000, cap=1e9)
        assert st == "finite", (alpha_c, st)
    _, st = X.two_law_sums_iter(g, A.P, B.P, alpha_c + 0.04, maxit=300000, cap=1e9)
    assert st == "diverges", (alpha_c, st)
    if X.is_linear_grammar(g):
        assert alpha_c == pytest.approx(bound, rel=1e-6)


@pytest.mark.parametrize("seed", SEEDS)
def test_renyi_divergence_above_one_is_at_least_one_below_the_critical_order(grammar, seed):
    """II.33(a): for alpha >= 1, Z_alpha(R) >= 1 wherever finite (Jensen); D_alpha >= KL and nondecreasing in alpha."""
    g = grammar
    A, B = pair(g, seed)
    p, q = A.priced(), B.priced()
    ac = measure.divergence_order(p, q)
    if not X.cyclic_components(g):
        ac = 8.0
    kl = measure.divergence(p, q)
    prev = kl
    for frac in (0.02, 0.2, 0.5, 0.9):
        a = 1 + frac * (min(ac, 12.0) - 1) if math.isfinite(min(ac, 12.0)) else 1 + frac
        Z = measure.two_law_powered_sums(p, q, a).array
        assert np.all(Z >= 1 - 1e-9)
        D = measure.renyi_divergence(p, q, a)
        assert prev - 1e-9 <= D and kl - 1e-9 <= D
        prev = D


def test_identical_laws_have_unit_two_law_sums_and_infinite_order():
    import grammars as G
    for gf in (G.branching, G.chain, G.mutual):
        p = gf().price()
        assert measure.divergence_order(p, p) == math.inf
        for a in (0.3, 1.0, 4.0):
            assert np.max(np.abs(measure.two_law_powered_sums(p, p, a).array - 1.0)) < 1e-9
        assert measure.renyi_divergence(p, p, 2.0) == pytest.approx(0.0, abs=1e-9)


def test_divergence_is_invariant_under_a_relabelling_of_the_derivations():
    """II.28(c): KL and every D_alpha are invariant under a bijection of derivations applied to both laws -- here the
    reordering of the productions of S -> S S | a (swap them in the grammar, in the charge and in the shares)."""
    g1 = scfg.Grammar.from_text('S -> S S | "a"')
    g2 = scfg.Grammar.from_text('S -> "a" | S S')
    c, m1, m2 = [0.7, 2.3], [1.4, 0.6], [0.3, 1.7]
    p1, q1 = g1.price(charge=c, shares={"S": m1}), g1.price(charge=[1.1, 0.9], shares={"S": m2})
    p2, q2 = g2.price(charge=c[::-1], shares={"S": m1[::-1]}), g2.price(charge=[0.9, 1.1], shares={"S": m2[::-1]})
    assert measure.divergence(p1, q1) == pytest.approx(measure.divergence(p2, q2), rel=1e-12)
    for a in (0.3, 0.8, 1.2):
        assert measure.renyi_divergence(p1, q1, a) == pytest.approx(measure.renyi_divergence(p2, q2, a), rel=1e-10)


MASK_CASES = [
    ('S -> S S | "a" | "b"', [("S", 2)]),
    ('S -> A B | "c"\nA -> "a1" | "a2" | A "x"\nB -> "b1" | "b2"', [("A", 1), ("S", 1)]),
    ('E -> E "+" T | T\nT -> "(" E ")" | "x" | "y"', [("T", 2)]),
]


def _mask_case_oracle(g, masked_pricing, q, masked):
    """My own mask-case readings on the FULL skeleton: P = the masked law with zeros on the masked productions, Q strictly
    positive; KL_s = sum_R v^P_s(R) sum_{p used} P ln(P/Q) (0 ln 0 = 0), Z_0 = Q-mass of the derivations P reaches."""
    gm = masked_pricing.grammar
    # the masked pricing's own productions are renumbered inside a rule: map by the production's body
    def body(grammar, x):
        return (x.rule, tuple(str(b) for b in x.body))
    byb = {body(gm, x): masked_pricing.probabilities.array[k] for k, x in enumerate(gm.productions)}
    P = np.array([byb.get(body(g, x), 0.0) for x in g.productions])
    Q = q.probabilities.array
    used = P > 0
    M = O.mean_matrix(g, P)
    s = g.start_index
    v = np.linalg.solve((np.eye(len(g.n)) - M).T, np.eye(len(g.n))[s])
    row = np.bincount(g.prod_rule, np.where(used, P * np.log(np.where(used, P, 1.0) / Q), 0.0), minlength=len(g.n))
    return float(v @ row), P


@pytest.mark.parametrize("text,masked", MASK_CASES)
def test_mask_case(text, masked):
    """II.D14 / II.28: P the pricing output of an admissible mask (zeros on the masked productions), Q strictly positive
    on the full skeleton: KL_s(P || Q) = sum_R v^P_s(R) KL_R with 0 ln 0 = 0, finite and >= 0; D_0 = -ln of the Q-mass
    of the derivations P reaches (<= 0 mass loss), equal to 0 exactly when the mask removes no derivation."""
    g = scfg.Grammar.from_text(text)
    p = g.price()
    rng = np.random.default_rng(3)
    q = g.price(charge=O.random_charge(g, rng, 0.5, 4), shares=O.random_shares(g, rng, 0.5))
    m = p.mask(masked).priced
    want, P = _mask_case_oracle(g, m, q, masked)
    assert want >= 0 and np.isfinite(want)
    got = measure.divergence(m, q)
    assert got == pytest.approx(want, rel=1e-9)
    # D_0 = -ln Z_0(s), Z_0 the Q-mass of the derivations P reaches: my least solution by iteration from zero of
    # x_R = sum over the productions P uses of Q_p * prod of x over the children
    Q = q.probabilities.array
    used = P > 0
    kids = [[g.rule_positions[r] for r in x.refs] for x in g.productions]
    x = np.zeros(len(g.n))
    for _ in range(20000):
        new = np.zeros(len(g.n))
        for k in np.flatnonzero(used):
            new[g.prod_rule[k]] += Q[k] * np.prod([x[c] for c in kids[k]])
        if np.max(np.abs(new - x)) < 1e-15:
            break
        x = new
    z0 = x[g.start_index]
    assert 0 < z0 < 1, "the mask removes derivations here, so the Q-mass P reaches is below one"
    d0 = measure.renyi_divergence(m, q, 0.0)
    assert d0 == pytest.approx(-math.log(z0), rel=1e-8, abs=1e-12)
    assert d0 > 0
    # and D_0 = 0 when nothing is masked (P strictly positive on the full skeleton reaches every derivation)
    assert measure.renyi_divergence(p, q, 0.0) == pytest.approx(0.0, abs=1e-10)


@pytest.mark.parametrize("text,masked", MASK_CASES)
def test_mask_case_on_the_restriction(text, masked):
    """What the library CAN read: P and Q both on the mask's restriction (Q = any pricing of it): the library's KL is
    my own visit-weighted sum of row divergences on the restriction."""
    g = scfg.Grammar.from_text(text)
    m = g.price().mask(masked).priced
    gr = m.grammar
    rng = np.random.default_rng(5)
    q = gr.price(charge=O.random_charge(gr, rng, 0.5, 4), shares=O.random_shares(gr, rng, 0.5))
    got = measure.divergence(m, q)
    P, Q = m.probabilities.array, q.probabilities.array
    M = O.mean_matrix(gr, P)
    v = np.linalg.solve((np.eye(len(gr.n)) - M).T, np.eye(len(gr.n))[gr.start_index])
    want = float(v @ np.bincount(gr.prod_rule, P * np.log(P / Q), minlength=len(gr.n)))
    assert got == pytest.approx(want, rel=1e-10, abs=1e-14) and got >= 0
