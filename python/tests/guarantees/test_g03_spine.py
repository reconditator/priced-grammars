"""G3 -- charge-pointing is the spine (II.51) and the spinal decomposition (II.52).

Guarantee G3 (quoted):

    "The solved charge `Γ̄` is the expected charge of a derivation under the pricing output, and visitation is the Neumann
    series of its mean matrix; for a cut pricing drawn on the full grammar, `Γ̄` is the expectation over the piece
    inside each component, and the full-grammar expectation is read through the re-chart. Visitation is one object
    at every proper law, read at its true value (infinite included); where a derivation finishes with probability
    one, expected uses are visits times the row and the expectation of every nonnegative additive path statistic is
    visits times the row expectations, and at a subcritical law the same holds for every signed statistic."

Guarantee G3: the solved charge `Γ̄` is the expected charge of a derivation under the pricing output. II.51 reads it
pointed: a derivation with one node `u` marked, of mass `P(τ)γ(p_u)`, has total mass `Γ̄(s)`; normalised, the path to
the mark is the spine, a killed chain read off the pricing (choice `m_p/n_R`, stop `γ(p)/Γ̄(p)`, move `Γ̄(S)/Γ̄(p)` per
reference; on rules `K(R, S) = M(R, S)Γ̄(S)/Γ̄(R)`, killing `d(R)/Γ̄(R)`), with occupation `v_s(R)Γ̄(R)/Γ̄(s)` and stopping law
`t_s(p)γ(p)/Γ̄(s)`, `v_s(R)d(R)/Γ̄(s)`. II.52: the charge-pointed law, its depth `P(depth ≥ k) = Σ_R K^k(s, R)`, mean
`Σ_R v_s(R)Γ̄(R)/Γ̄(s) − 1`, trajectory `K(s, R_1)⋯K(R_{k−1}, R_k) kill(R_k)`, and the many-to-one identity.
Lean: the theorems of II.51(a)–(d) and II.52(a)–(d).

Oracles (independent of the library): `oracle.py`'s fixed point, output and mean matrix (`moracle.make`, thin-tailed
instances, `ρ ≤ 0.8`); my own visitation `(I − Mᵀ)^{-1} 𝟙_s`; my own brute-force listing of every derivation to a size
cap (`spine_oracle`), where each charge-pointed mass is a sub-mass of the total, so `0 ≤ formula − listed ≤ Γ̄(s) −
listed total`; seeded Monte Carlo (5 standard errors). Checked on every battery shape at random positive charges and
share vectors, every start rule. The brute-force and Monte Carlo checks run on the small shapes.
NOT checked: the statements at a closed share vector (a production of share zero is never chosen; the library
pricing takes positive shares here); the cut pricing (refused: the spine is stated at a plain pricing).
"""

import math

import moracle as X
import numpy as np
import oracle as O
import pytest
import spine_oracle as B

import scfg
from scfg import measure

SEEDS = range(2)
SMALL = ["acyclic", "right_linear", "middle_linear", "branching", "mutual_linear", "unit_chain"]


def small_grammars():
    import grammars as G
    return [getattr(G, n) for n in SMALL]


def my_visits(I, s):
    n = len(I.g.rules)
    e = np.zeros(n)
    e[s] = 1.0
    return np.linalg.solve(np.eye(n) - I.M.T, e)


@pytest.mark.parametrize("seed", SEEDS)
def test_spine_kernel_rows_killing_and_tail(grammar, seed):
    """II.51(b), the kernel: choice rows sum to one; stop plus moves sum to one; K = MΓ̄(S)/Γ̄(R) ≥ 0; rows plus
    killing sum to one; killing ≥ γ_min/max Γ̄ > 0; survival over k steps ≤ (1 − floor)^k."""
    g = grammar
    I = X.make(g, seed)
    k = measure.spine_kernel(I.priced())
    choice = I.m / g.n[g.prod_rule]
    assert np.allclose(k.choice.array, choice, rtol=1e-12)
    assert np.allclose(np.bincount(g.prod_rule, k.choice.array), 1.0, atol=1e-12)
    for pos, p in enumerate(g.productions):
        assert k.stop.array[pos] == pytest.approx(I.gamma[pos] / I.prod_solved_charge[pos], rel=1e-9)
        assert k.stop.array[pos] + sum(w for _, w in k.moves[p.key]) == pytest.approx(1.0, abs=1e-10)
    gbar = I.solved_charge
    K_mine = I.M * gbar[None, :] / gbar[:, None]
    assert np.allclose(k.kernel, K_mine, rtol=1e-9, atol=1e-14)
    assert np.all(k.kernel >= 0)
    d = np.bincount(g.prod_rule, I.P * I.gamma, minlength=len(g.rules))
    assert np.allclose(k.killing.array, d / gbar, rtol=1e-9)
    assert np.allclose(k.kernel.sum(axis=1) + k.killing.array, 1.0, atol=1e-10)
    floor = I.gamma.min() / gbar.max()
    assert k.killing_floor == pytest.approx(floor, rel=1e-9) and floor > 0
    assert np.all(k.killing.array >= floor * (1 - 1e-9))
    for R in g.rules:
        for steps in range(1, 8):
            assert k.survival(steps, R) <= (1 - floor) ** steps * (1 + 1e-9)


@pytest.mark.parametrize("seed", SEEDS)
def test_occupation_is_the_green_function_and_the_stopping_law(grammar, seed):
    """II.51(b), occupation and stopping: Σ_k K^k(s, R) = v_s(R)Γ̄(R)/Γ̄(s); Σ_k K^k(s, R)·kill(R) = v_s(R)d(R)/Γ̄(s);
    on productions t_s(p)γ(p)/Γ̄(s) = Σ_k K^k(s, R)(m_p/n_R)(γ(p)/Γ̄(p)); the law on rules sums to one."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    k = measure.spine_kernel(p)
    gbar = I.solved_charge
    d = np.bincount(g.prod_rule, I.P * I.gamma, minlength=len(g.rules))
    green = np.linalg.inv(np.eye(len(g.rules)) - k.kernel)
    for s, name in enumerate(g.rules):
        v = my_visits(I, s)
        occ = measure.occupation(p, name).array
        assert np.allclose(occ, v * gbar / gbar[s], rtol=1e-9, atol=1e-14)
        assert np.allclose(occ, green[s], rtol=1e-9, atol=1e-14)
        law = measure.stopping_law(p, name)
        assert np.allclose(law.rules.array, v * d / gbar[s], rtol=1e-9, atol=1e-14)
        assert np.allclose(law.rules.array, green[s] * k.killing.array, rtol=1e-9, atol=1e-14)
        assert law.rules.array.sum() == pytest.approx(1.0, abs=1e-10)
        t = v[g.prod_rule] * I.P
        assert np.allclose(law.productions.array, t * I.gamma / gbar[s], rtol=1e-9, atol=1e-14)
        assert np.allclose(law.productions.array, green[s][g.prod_rule] * k.choice.array * k.stop.array,
                           rtol=1e-9, atol=1e-14)


@pytest.mark.parametrize("seed", SEEDS)
def test_at_the_unit_charge_the_stopping_law_is_the_pointed_law(grammar, seed):
    """II.51(b): at the unit charge v_s(R)d(R)/Γ̄(s) = v_s(R)/Σ_S v_s(S) (II.41(b))."""
    g = grammar
    rng = np.random.default_rng(seed)
    p = g.price(charge=scfg.UnitCharge(), shares=O.random_shares(g, rng, 0.5))
    v = measure.visits(p).array
    assert np.allclose(measure.stopping_law(p).rules.array, v / v.sum(), rtol=1e-9, atol=1e-14)


@pytest.mark.parametrize("seed", SEEDS)
def test_root_choice_is_the_share_vector(grammar, seed):
    """II.51(a), the root: P(p|s)Γ̄(p) = m_p Γ̄(s)/n_s, so the root of a charge-pointed derivation applies p with
    probability m_p/n_s; II.51(d): at equal shares 1/n_R and Γ̄(R) = n_R / Σ_p Γ̄(p)^{-1}."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    for s, name in enumerate(g.rules):
        rc = measure.root_choice(p, name)
        for pos in np.flatnonzero(g.prod_rule == s):
            key = g.productions[pos].key
            mass = I.P[pos] * I.prod_solved_charge[pos]
            assert mass == pytest.approx(I.m[pos] * I.solved_charge[s] / g.n[s], rel=1e-9)
            assert rc[key] == pytest.approx(mass / I.solved_charge[s], rel=1e-9)
    e = g.price(charge=I.gamma)                     # equal shares
    for s, name in enumerate(g.rules):
        assert all(v == pytest.approx(1 / g.n[s], rel=1e-12) for v in measure.root_choice(e, name).values())
        through = e.solved_charge_through.array[g.prod_rule == s]
        assert e.solved_charge.array[s] == pytest.approx(g.n[s] / np.sum(1 / through), rel=1e-9)


@pytest.mark.parametrize("seed", SEEDS)
def test_depth_law_mean_and_trajectories(grammar, seed):
    """II.52(d): P(depth ≥ k) = Σ_R K^k(s, R); the mean depth Σ_k≥1 P(depth ≥ k) = Σ_R v_s(R)Γ̄(R)/Γ̄(s) − 1; the
    trajectories of each length k sum to Σ_R K^k(s, R)·kill(R)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    k = measure.spine_kernel(p)
    gbar = I.solved_charge
    for s, name in enumerate(g.rules):
        law = measure.depth_law(p, name, 400)
        row = np.zeros(len(g.rules))
        row[s] = 1.0
        for j in range(6):
            assert law[j] == pytest.approx(row.sum(), rel=1e-10, abs=1e-15)
            row = row @ k.kernel
        mean = (my_visits(I, s) * gbar / gbar[s]).sum() - 1
        assert measure.mean_depth(p, name) == pytest.approx(mean, rel=1e-9, abs=1e-12)
        assert law[1:].sum() == pytest.approx(mean, rel=1e-7, abs=1e-10)
    s = g.start_index
    n = len(g.rules)
    paths = [(s,)]
    for length in range(4):
        total = sum(measure.trajectory_probability(p, [g.rules[i] for i in path]) for path in paths)
        row = np.zeros(n)
        row[s] = 1.0
        row = row @ np.linalg.matrix_power(k.kernel, length)
        assert total == pytest.approx(float(row @ k.killing.array), rel=1e-9, abs=1e-14)
        paths = [path + (j,) for path in paths for j in range(n)]


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
@pytest.mark.parametrize("seed", SEEDS)
def test_charge_pointed_masses_by_brute_force_over_derivations(make, seed):
    """II.51(a), (b), II.52(a), (d) against my own listing of every derivation to a size cap: total mass Γ̄(s);
    marked production t_s(p)γ(p); marked rule v_s(R)d(R); root p: m_pΓ̄(s)/n_s; path count of R: v_s(R)Γ̄(R);
    depth ≥ k: Γ̄(s)Σ_R K^k(s, R); trajectory s, R_1, ..., R_k: Γ̄(s)·(the chain's probability). Each listed mass but
    the path count is a sub-mass of the total, so it lies in [formula − missing, formula], missing = Γ̄(s) − listed
    total; the path count (a node counted once per R on its path, at most depth + 1 times) misses at most what the listing
    misses of the depth-weighted mass Γ̄(s)(mean depth + 1)."""
    g = make()
    I = X.make(g, seed)
    p = I.priced()
    s = g.start_index
    gbar = I.solved_charge
    v = my_visits(I, s)
    cap, listed = 8, []
    while True:                                           # widen the cap until the listing misses < 2% of Γ̄(s)
        listed = B.listing(g, I.P, s, cap)
        got = sum(prob * I.gamma[pos] for d, prob, _ in listed for pos, _, _, _ in B.nodes(g, d))
        if gbar[s] - got < 0.02 * gbar[s] or len(listed) > 30000 or cap >= 60:
            break
        cap += 4
    nR = len(g.rules)
    total = 0.0
    marked_prod = np.zeros(len(g.productions))
    path_count = np.zeros(nR)
    root = np.zeros(len(g.productions))
    depth = np.zeros(6)
    traj = {}
    for d, prob, _ in listed:
        root_pos = d[0]
        for pos, dep, rules, _ in B.nodes(g, d):
            w = prob * I.gamma[pos]
            total += w
            marked_prod[pos] += w
            root[root_pos] += w
            for R in rules:
                path_count[R] += w
            for j in range(min(dep, 5) + 1):
                depth[j] += w
            if dep <= 2:
                traj[rules] = traj.get(rules, 0.0) + w
    missing = gbar[s] - total
    assert -1e-12 <= missing < 0.1 * gbar[s], missing

    def within(listed_mass, formula):
        assert formula - missing - 1e-10 <= listed_mass <= formula + 1e-10

    within(total, gbar[s])
    t = v[g.prod_rule] * I.P
    for pos in range(len(g.productions)):
        within(marked_prod[pos], t[pos] * I.gamma[pos])
    for pos in np.flatnonzero(g.prod_rule == s):
        within(root[pos], I.m[pos] * gbar[s] / g.n[s])
    occ = measure.occupation(p).array
    # a path count is not a sub-mass of the total, but #R on the path is at most depth + 1, whose pointed mass is
    # Γ̄(s)·(mean depth + 1) exactly: what the listing misses of it bounds what it misses of every path count
    weighted = sum(prob * I.gamma[pos] * (dep + 1) for d, prob, _ in listed for pos, dep, _, _ in B.nodes(g, d))
    missing_depth = gbar[s] * (measure.mean_depth(p) + 1) - weighted
    assert missing_depth >= -1e-10
    for R in range(nR):
        tol = 1e-9 * gbar[s] * (measure.mean_depth(p) + 1)   # equality case on one rule: #R = depth + 1
        assert occ[R] * gbar[s] - missing_depth - tol <= path_count[R] <= occ[R] * gbar[s] + tol
    law = measure.depth_law(p, kmax=5)
    for j in range(6):
        within(depth[j], gbar[s] * law[j])
    for rules, mass in traj.items():
        within(mass, gbar[s] * measure.trajectory_probability(p, [g.rules[i] for i in rules]))


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
def test_charge_pointed_draws_follow_the_stopping_law_and_the_many_to_one_identity(make):
    """II.52(a)–(c), II.51(c) by seeded Monte Carlo (5 standard errors): the mark's production follows the
    stopping law; the mean depth is the formula; Γ̄(s)𝔼[F] under the pointed draws equals 𝔼[Σ_u γ(p_u)F(τ, u)] under
    plain draws, for F = the size of the subtree at the mark (II.51(c)) and F = 1{depth even}·(size of τ) (II.52(c))."""
    g = make()
    I = X.make(g, 0)
    p = I.priced()
    n = 4000
    draws = measure.draw_charge_pointed(p, n, seed=11)
    stop = measure.stopping_law(p).productions.array
    counts = np.zeros(len(g.productions))
    for x in draws:
        counts[g.production_positions[x.marked.production.key]] += 1
    se = np.sqrt(stop * (1 - stop) / n) + 1e-12
    assert np.all(np.abs(counts / n - stop) <= 5 * se + 1e-3)
    depths = np.array([x.depth for x in draws], dtype=float)
    assert abs(depths.mean() - measure.mean_depth(p)) <= 5 * depths.std() / math.sqrt(n) + 1e-3
    for x in draws[:50]:                                  # the path names the marked node
        assert x.rules[-1] == x.marked.rule and len(x.rules) == x.depth + 1
    charge = dict(zip([q.key for q in g.productions], I.gamma))
    stats = {
        "subtree size": (lambda x: x.marked.size, lambda d, u, dep: u.size),
        "even depth times size": (lambda x: (x.depth % 2 == 0) * x.derivation.size,
                                  lambda d, u, dep: (dep % 2 == 0) * d.size),
    }
    plain = p.sample(n, seed=12)
    for name, (F, F_plain) in stats.items():
        pm = measure.pointed_mean(p, F, n, seed=13)
        values = []
        for d in plain:
            acc, stack = 0.0, [(d, 0)]
            while stack:
                u, dep = stack.pop()
                acc += charge[u.production.key] * F_plain(d, u, dep)
                stack.extend((c, dep + 1) for c in u.children)
            values.append(acc)
        values = np.array(values)
        se = math.hypot(pm.stderr, values.std(ddof=1) / math.sqrt(n))
        assert abs(pm.value - values.mean()) <= 5 * se, (name, pm, values.mean())


def test_the_pointed_draw_is_exact_on_the_witness_grammar():
    """II.52(a) on II.41(c)'s grammar: the three marked derivations have masses P(τ)γ(p_u)/Γ̄(s) = 1/2, 1/4, 1/4."""
    from witnesses import W_II_41_c
    p = W_II_41_c.priced()
    n = 20000
    seen = {}
    for x in measure.draw_charge_pointed(p, n, seed=5):
        key = (x.derivation.text, x.path)
        seen[key] = seen.get(key, 0) + 1
    expect = {("e", ()): 0.5, ("a", ()): 0.25, ("a", (0,)): 0.25}
    assert set(seen) == set(expect)
    for key, q in expect.items():
        assert abs(seen[key] / n - q) <= 5 * math.sqrt(q * (1 - q) / n)


def test_witness_II51_b_occupation_against_stopping():
    """II.51(b), witness: on s → e | ⟨A⟩, A → a at the unit charge and equal shares the spine occupies (s, A) with
    (1, 1/4) and stops with (3/4, 1/4); K(s, A) = 1/4, K² = 0, killing 3/4 at s and 1 at A."""
    from witnesses import W_II_41_c
    p = W_II_41_c.priced()
    k = measure.spine_kernel(p)
    s, A = p.grammar.rule_index("s"), p.grammar.rule_index("A")
    assert k.kernel[s, A] == pytest.approx(0.25, abs=1e-15)
    assert np.allclose(k.kernel @ k.kernel, 0.0)
    assert k.killing["s"] == pytest.approx(0.75, abs=1e-15) and k.killing["A"] == pytest.approx(1.0, abs=1e-15)
    occ = measure.occupation(p, "s")
    assert occ["s"] == pytest.approx(1.0, abs=1e-15) and occ["A"] == pytest.approx(0.25, abs=1e-15)
    law = measure.stopping_law(p, "s").rules
    assert law["s"] == pytest.approx(0.75, abs=1e-15) and law["A"] == pytest.approx(0.25, abs=1e-15)
    assert p.solved_charge["s"] == pytest.approx(4 / 3, abs=1e-15)
