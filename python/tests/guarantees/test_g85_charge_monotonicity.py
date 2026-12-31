"""G85 — monotonicity in a production's charge.

Guarantee G85 (quoted):

    "Monotonicity in a production's charge: make one production cheaper, every other charge and every share held, and
    re-solve; the production is then drawn strictly more often from its rule and every other production of
    that rule strictly less (a rule with one production draws it always, before and after), at every
    admissible grammar, every positive charge and every share vector, with no side condition on the shape of
    recursion, on how often the production references its own rule, or on the size of the change. Every
    solved charge falls or stays: it falls exactly at the rules from which the production's rule can be
    reached, and falls proportionally most at that rule itself. A re-charge of several productions at once is read
    by self-compensation (I.36): for any two charges, within every rule the probabilities move inversely to the growth
    factors of the solved charges through the productions, the rule's own growth factor is the harmonic mean of its
    productions' weighted by their probabilities under the first charge, a production whose solved charge through it
    grew less than its rule's gains and one that grew more loses, growth is bounded by the charge ratios reached and
    is one where nothing re-charged is reachable — so raising the charge of a lower component lowers the probability
    of the productions upstairs whose solved charge grows most with it, at every rule some production of which leans
    on no production whose charge rose (I.36(f)). …"

(Re-charging: the charge becomes gamma * e^h; every positive charge is gamma e^h for exactly one h.)

Checks, for EVERY production of every battery shape (so every shape of recursion and every self-reference
count), at random charges (0.2..5 for the strict checks, 1e-3..1e3 for the weak form) and random shares (seeded), for cuts h = ln(gamma'/gamma) in
-0.1 .. -8 (a factor of 3000):
  * monotonicity: P'(p|R) > P(p|R) and every rival P'(q|R) < P(q|R); a one-production rule stays at 1;
  * shares and every other charge held; the new charge is gamma e^h;
  * every Γ̄ falls or stays; it falls exactly at the rules from which R can be reached (reachability computed
    by me), stays EQUAL (to 1e-12) elsewhere, and theta(R) = Γ̄'(R)/Γ̄(R) is the smallest ratio of all;
  * the result equals my own re-solve at the new charge, and is safe (rho < 1, proper);
  * reading the other way: P(p|R) is strictly decreasing in gamma(p) along a grid, rivals strictly increasing;
    a dearer charge (h > 0) reverses all the inequalities;
  * witness: on S -> S S | a, cheapening the branching production as far as one likes
    draws it more often but never makes the law supercritical (P(S S) stays below 1/2), unlike the
    probability edit 0.4 -> 0.6.
  * SEVERAL AT ONCE (I.36; Lean PricedGrammars.Book.ChapterI.chart_div_chart–PricedGrammars.Book.ChapterI.chargeGrowth_selfCompensation, PricedGrammars.Book.ChapterI.chargeGrowth_smul; g(T) = Γ̄'(T)/Γ̄(T), g(q) = Γ̄'(q)/Γ̄(q), r(q) = γ'(q)/γ(q), all from my own solves): on every
    battery shape, random re-charges of several productions (random subsets, signs mixed, and all raised): (a) P'(q|R)/
    P(q|R) = g(R)/g(q); (b) 1/g(R) = Σ_q P(q|R)/g(q), min_q g(q) <= g(R) <= max_q g(q); (c) P' > P iff g(q) < g(R) and
    P' < P iff g(q) > g(R) (beyond a floor); (d) the cushion g(q) = (γ(q)/Γ̄(q)) r(q) + Σ_S (c_q(S) Γ̄(S)/Γ̄(q)) g(S);
    (e) min r <= g(T) <= max r over the productions reachable from T, g = 1 (to 1e-12) where none re-charged is
    reachable, and γ <= γ' gives g >= 1; (f) on S -> A S | "x" | "y" S, A -> "a" | "b" A with A's productions
    heated, the productions of S that lean on A have g > 1, "x" (leaning on nothing) gains, and the production of
    largest growth in S loses; the equality case γ' = aγ gives g ≡ a and P' = P.
Strictness is checked with a numerical floor: tiny cuts at low-probability productions can change P by less
than rounding, so cuts below 0.1 are not used for strict checks.
"""

import numpy as np
import oracle as O
import pytest

import scfg

CUTS = (-0.1, -1.0, -8.0)


def all_productions(g):
    return [(pr.rule, pr.index, i) for i, pr in enumerate(g.productions)]


@pytest.mark.parametrize("seed", range(3))
def test_charge_monotonicity_every_production_every_cut(grammar, seed):
    g = grammar
    rng = np.random.default_rng(2000 + seed)
    gamma, m = O.random_charge(g, rng, 0.2, 5.0), O.random_shares(g, rng, 1.0)
    base = g.price(charge=gamma, shares=m)
    P0, gbar0 = base.probabilities.array, base.solved_charge.array
    Rch = O.reach_closure(O.rule_graph(g))
    for rule, idx, i in all_productions(g):
        r = g.prod_rule[i]
        rows = np.flatnonzero(g.prod_rule == r)
        for h in CUTS:
            q = base.recharge({(rule, idx): h})
            P1, gbar1 = q.probabilities.array, q.solved_charge.array
            # held: shares and every other charge; the charge is gamma e^h at p
            assert O.rel(q.shares.array, base.shares.array) < 1e-12
            expect_gamma = gamma.copy()
            expect_gamma[i] *= np.exp(h)
            assert O.rel(q.charge.array, expect_gamma) < 1e-12
            # monotonicity in the production's charge
            if len(rows) == 1:
                assert P0[i] == pytest.approx(1.0) and P1[i] == pytest.approx(1.0)
            else:
                assert P1[i] > P0[i], (rule, idx, h, P0[i], P1[i])
                for j in rows:
                    if j != i:
                        assert P1[j] < P0[j], (rule, idx, j, h)
            # solved charges fall or stay; fall exactly where R is reachable; most at R
            assert np.all(gbar1 <= gbar0 * (1 + 1e-12))
            theta = gbar1 / gbar0
            reach_R = Rch[:, r]                                   # rules from which R can be reached
            assert np.all(theta[reach_R] < 1 - 1e-12), (rule, idx, h, theta[reach_R])
            assert np.all(np.abs(theta[~reach_R] - 1) < 1e-12)
            assert theta[r] <= theta.min() * (1 + 1e-12)
            # the result is my own re-solve, and safe
            assert O.rel(gbar1, O.solve_fixed_point(g, expect_gamma, m)) < 1e-8
            assert np.allclose(np.bincount(g.prod_rule, P1), 1.0, atol=1e-10)
            assert q.spectral_radius() < 1.0


@pytest.mark.parametrize("seed", range(3))
def test_wide_charge_ratios_weak_form(grammar, seed):
    """Charges over 1e-3..1e3: the strict effects can fall below float resolution at remote rules, so only
    the weak form (and the strict monotonicity) is asserted: P'(p) >= P(p), rivals <=, Γ̄ falls or stays, exactly
    equal where R is not reachable, safe."""
    g = grammar
    rng = np.random.default_rng(2050 + seed)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 1.5)
    base = g.price(charge=gamma, shares=m)
    Rch = O.reach_closure(O.rule_graph(g))
    for i, pr in enumerate(g.productions):
        r = g.prod_rule[i]
        rows = np.flatnonzero(g.prod_rule == r)
        q = base.recharge({pr.key: -3.0})
        P0, P1 = base.probabilities.array, q.probabilities.array
        assert P1[i] >= P0[i] * (1 - 1e-12)
        assert np.all(P1[rows[rows != i]] <= P0[rows[rows != i]] * (1 + 1e-12))
        assert np.all(q.solved_charge.array <= base.solved_charge.array * (1 + 1e-12))
        assert np.all(np.abs(q.solved_charge.array / base.solved_charge.array - 1)[~Rch[:, r]] < 1e-12)
        assert q.spectral_radius() < 1.0


@pytest.mark.parametrize("seed", range(3))
def test_pricing_is_monotone_in_the_own_charge(grammar, seed):
    """P(p|R) strictly decreasing in gamma(p), every rival strictly increasing (the other reading)."""
    g = grammar
    rng = np.random.default_rng(2100 + seed)
    gamma, m = O.random_charge(g, rng, 0.2, 5.0), O.random_shares(g, rng, 1.0)
    base = g.price(charge=gamma, shares=m)
    i = int(rng.integers(len(g.productions)))
    r = g.prod_rule[i]
    rows = np.flatnonzero(g.prod_rule == r)
    if len(rows) == 1:
        pytest.skip("one production")
    prev = None
    for h in (-2.0, -1.0, -0.4, 0.0, 0.4, 1.0, 2.0):             # increasing charge at p
        P = base.recharge({g.productions[i].key: h}).probabilities.array
        if prev is not None:
            assert P[i] < prev[i]
            for j in rows:
                if j != i:
                    assert P[j] > prev[j]
        prev = P


def test_a_dearer_charge_reverses_everything(grammar):
    g = grammar
    rng = np.random.default_rng(31)
    gamma, m = O.random_charge(g, rng, 0.2, 5.0), O.random_shares(g, rng, 1.0)
    base = g.price(charge=gamma, shares=m)
    for i, pr in enumerate(g.productions):
        r = g.prod_rule[i]
        q = base.recharge({pr.key: 1.0})
        assert np.all(q.solved_charge.array >= base.solved_charge.array * (1 - 1e-12))
        if g.n[r] > 1:
            assert q.probabilities.array[i] < base.probabilities.array[i]
            for j in np.flatnonzero(g.prod_rule == r):
                if j != i:
                    assert q.probabilities.array[j] > base.probabilities.array[j]


def test_recharge_is_exact_every_positive_charge_is_one_emphasis(grammar):
    """gamma' = gamma e^h with h = ln(gamma'/gamma): the re-charge reaches every positive charge."""
    g = grammar
    rng = np.random.default_rng(32)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 1.0)
    gamma2 = O.random_charge(g, rng)
    base = g.price(charge=gamma, shares=m)
    h = {pr.key: float(np.log(gamma2[i] / gamma[i])) for i, pr in enumerate(g.productions)}
    q = base.recharge(h)
    direct = g.price(charge=gamma2, shares=m)
    assert O.rel(q.solved_charge.array, direct.solved_charge.array) < 1e-9
    assert O.rel(q.probabilities.array, direct.probabilities.array) < 1e-9
    q0 = base.recharge({})                                         # emphasis zero: nothing changes
    assert O.rel(q0.solved_charge.array, base.solved_charge.array) < 1e-12


def test_recharge_with_an_array_emphasis_matches_the_mapping(grammar):
    g = grammar
    base = g.price()
    h = np.zeros(len(g.productions))
    h[-1] = -0.7
    a = base.recharge(h)
    b = base.recharge({g.productions[-1].key: -0.7})
    assert np.allclose(a.probabilities.array, b.probabilities.array, rtol=1e-12)


def test_self_referencing_production_cheapened_arbitrarily_stays_safe_and_below_one_half():
    """Witness for 'no side condition on how often the production references its own rule' and 'on the
    size of the change'. S -> S S | a at equal shares: cheapening SS draws it more often, and P(SS) < 1/2
    always (rho = 2 P(SS) < 1), whereas the probability edit 0.4 -> 0.6 is supercritical."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    base = g.price()
    last = base.probability("S", 0)
    assert last < 0.5
    for h in (-0.1, -0.5, -1.0, -3.0, -8.0, -20.0, -40.0):
        q = base.recharge({("S", 0): h})
        pss = q.probability("S", 0)
        assert last < pss < 0.5
        assert q.spectral_radius() == pytest.approx(2 * pss, abs=1e-10) and q.spectral_radius() < 1.0
        last = pss
    with pytest.raises(scfg.Refused):                              # the probability edit the program refuses
        g.import_probabilities({"S": [0.6, 0.4]})


def test_ternary_self_reference_and_wide_reference(grammar):
    """The shapes whose production references its own rule three or seven times are in the battery
    (ternary, wide): the production-by-production sweep above covers them; here it is made explicit."""
    from grammars import ternary, wide
    for g in (ternary(), wide()):
        base = g.price()
        branch = [pr for pr in g.productions if pr.refs.count(pr.rule) >= 3][0]
        q = base.recharge({branch.key: -5.0})
        assert q.probability(branch.rule, branch.index) > base.probability(branch.rule, branch.index)
        assert q.spectral_radius() < 1.0


def test_one_production_rule_draws_it_always_before_and_after():
    g = scfg.Grammar.from_text('S -> A A | "x"\nA -> "a"')
    base = g.price()
    q = base.recharge({("A", 0): -3.0})
    assert base.probability("A", 0) == 1.0 and q.probability("A", 0) == 1.0
    assert q.solved_charge["A"] == pytest.approx(base.solved_charge["A"] * np.exp(-3.0))
    assert q.solved_charge["S"] < base.solved_charge["S"]


def test_rules_that_cannot_reach_the_production_are_untouched_exactly():
    """Explicit witness of 'falls exactly at the rules from which the production's rule can be reached':
    S -> A B | c, A -> a1 | a2, B -> b1 | b2. Cheapening A -> a1 lowers Γ̄(A) and Γ̄(S), and not Γ̄(B)."""
    g = scfg.Grammar.from_text('S -> A B | "c"\nA -> "a1" | "a2"\nB -> "b1" | "b2"')
    base = g.price()
    q = base.recharge({("A", 0): -1.0})
    assert q.solved_charge["B"] == pytest.approx(base.solved_charge["B"], rel=1e-13)
    assert q.solved_charge["A"] < base.solved_charge["A"]
    assert q.solved_charge["S"] < base.solved_charge["S"]
    theta_A = q.solved_charge["A"] / base.solved_charge["A"]
    theta_S = q.solved_charge["S"] / base.solved_charge["S"]
    assert theta_A < theta_S                                       # proportionally most at the rule itself


def _growth(g, gamma, gamma2, m):
    gbar = O.solve_fixed_point(g, gamma, m)
    P, through = O.output(g, gamma, m, gbar)
    gbar2 = O.solve_fixed_point(g, gamma2, m)
    P2, through2 = O.output(g, gamma2, m, gbar2)
    return P, P2, gbar, through, gbar2 / gbar, through2 / through


@pytest.mark.parametrize("seed", range(4))
@pytest.mark.parametrize("mode", ["mixed", "raised"])
def test_several_productions_at_once_self_compensation(grammar, seed, mode):
    """I.36(a)-(e) on random multi-production re-charges, against my own solves."""
    g = grammar
    rng = np.random.default_rng([seed, 36, mode == "raised"])
    gamma, m = O.random_charge(g, rng, 0.2, 5.0), O.random_shares(g, rng, 1.0)
    base = g.price(charge=gamma, shares=m)
    k = max(1, len(gamma) // 2)
    picked = rng.choice(len(gamma), size=int(rng.integers(1, k + 1)), replace=False)
    h = np.zeros(len(gamma))
    h[picked] = rng.uniform(0.1, 2.0, len(picked)) if mode == "raised" else rng.uniform(-2.0, 2.0, len(picked))
    q = base.recharge(h)
    gamma2 = gamma * np.exp(h)
    assert np.allclose(q.charge.array, gamma2, rtol=1e-14) and np.allclose(q.shares.array, m, rtol=1e-14)
    P, P2, gbar, through, gR, gq = _growth(g, gamma, gamma2, m)
    assert np.allclose(q.probabilities.array, P2, rtol=1e-9)
    r = gamma2 / gamma
    R = g.prod_rule
    # (a) the row identity
    assert np.allclose(q.probabilities.array / base.probabilities.array, gR[R] / gq, rtol=1e-8)
    # (b) the harmonic mean
    assert np.allclose(1 / gR, np.bincount(R, P / gq, minlength=len(g.n)), rtol=1e-10)
    for t in range(len(g.n)):
        ix = np.flatnonzero(t == R)
        assert gq[ix].min() * (1 - 1e-12) <= gR[t] <= gq[ix].max() * (1 + 1e-12)
    # (c) who gains, who loses (beyond a floor of rounding)
    for i in range(len(P)):
        rel = gq[i] / gR[R[i]] - 1
        if rel < -1e-9:
            assert q.probabilities.array[i] > base.probabilities.array[i]
        elif rel > 1e-9:
            assert q.probabilities.array[i] < base.probabilities.array[i]
    # (d) the cushion
    cushion = (gamma / through) * r + (g.C @ (gbar * gR)) / through
    assert np.allclose(gq, cushion, rtol=1e-9)
    # (e) bounded by the charge ratios reached; one where nothing re-charged is reachable
    Rch = O.reach_closure(O.rule_graph(g))
    changed = np.abs(h) > 0
    for t in range(len(g.n)):
        reach_prods = Rch[t][R]
        assert r[reach_prods].min() * (1 - 1e-10) <= gR[t] <= r[reach_prods].max() * (1 + 1e-10)
        if not np.any(changed & reach_prods):
            assert gR[t] == pytest.approx(1.0, abs=1e-12)
            assert q.solved_charge.array[t] == pytest.approx(base.solved_charge.array[t], rel=1e-12)
    if mode == "raised":
        assert np.all(gR >= 1 - 1e-12) and np.all(gq >= 1 - 1e-12)


def test_self_compensation_heating_a_lower_component():
    """I.36(f): heat the lower component {A} (r > 1 on A's productions only); upstairs, S -> A S has g > 1, S -> "x"
    (leaning on nothing heated) gains probability, and the production of S of largest growth loses it. And the equality
    case gamma' = a gamma: g = a everywhere and P' = P (I.18)."""
    g = scfg.Grammar.from_text('S -> A S | "x" | "y" S\nA -> "a" | "b" A')
    rng = np.random.default_rng(5)
    gamma, m = O.random_charge(g, rng, 0.5, 3.0), O.random_shares(g, rng, 0.8)
    base = g.price(charge=gamma, shares=m)
    h = np.array([0.0, 0.0, 0.0, 0.7, 1.3])                    # A's two productions heated
    q = base.recharge(h)
    P, P2, gbar, through, gR, gq = _growth(g, gamma, gamma * np.exp(h), m)
    assert gq[0] > 1 and gq[2] > 1 and gq[1] == pytest.approx(1.0, abs=1e-12)
    assert q.probabilities[("S", 1)] > base.probabilities[("S", 1)]          # leans on nothing heated: gains
    top = int(np.argmax(gq[:3]))
    assert q.probabilities.array[top] < base.probabilities.array[top]         # the largest growth loses
    a = 2.5
    same = base.recharge(np.full(len(gamma), np.log(a)))
    assert np.allclose(same.probabilities.array, base.probabilities.array, rtol=1e-10)
    assert np.allclose(same.solved_charge.array / base.solved_charge.array, a, rtol=1e-10)
