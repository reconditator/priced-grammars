"""G3 -- the solved charge `Γ̄` is the expected charge of a derivation; visitation is the Neumann series of the mean matrix.

Guarantee G3 (quoted):

    "The solved charge `Γ̄` is the expected charge of a derivation under the pricing output, and visitation is the
    Neumann series of its mean matrix; for a cut pricing drawn on the full grammar, `Γ̄` is the expectation over the
    piece inside each component, and the full-grammar expectation is read through the re-chart. Visitation is one
    object at every proper law, read at its true value (infinite included); where a derivation finishes with
    probability one, expected uses are visits times the row and the expectation of every nonnegative additive path
    statistic is visits times the row expectations, and at a subcritical law the same holds for every signed
    statistic."

Chapter 4: II.1 (Γ̄ = 𝔼[X^gamma], Γ̄ = (I-M)^{-1} d = sum_k M^k d, every production carries the share m_p Γ̄/n_R of it,
sum_R v_s(R) d(R) = Γ̄(s)); II.2 (v_s = 𝟙_s + M^T v_s = sum_k (M^T)^k 𝟙_s, converges from every start vector,
t_s(p) = v_s(R) m_p Γ̄(R)/(n_R Γ̄(p))).

Oracles (all independent of the library): `oracle.py`'s own fixed point and pricing output; `moracle.depth_moments`
(the law's moments by brute force over derivations grouped by depth, iterated until the tail mass is below 1e-12);
`moracle.all_derivations` (every derivation up to a size cap with tail mass reported) on the small grammars;
seeded Monte Carlo (5 standard errors) through `PricedGrammar.sample`.

Checked on every shape of the battery at random positive charges (ratio 25) and random share vectors (seeded).
"For every start rule" and "from every initial vector" are universally quantified and checked on many instances.
The cut-pricing clause (II.27): a pricing at a family that reads the solution below (IV.D6) (`scfg.cut`: piece, re-chart), checked on my
own cut skeleton (`l4oracle`), my own full-grammar mean matrix and chart read-off, and the witness W-II.27.
Additive statistics (II.1(e), `PricedGrammars.Book.ChapterII.solvedCharge_eq_statMean_charge`): at a subcritical law, for random SIGNED statistics f over the productions, the
brute-force expectation of the sum of f over the nodes equals visits times the row expectations (the library's
production visits) and the library's `statistic_mean`. NOT tested: visitation at a proper law that is not subcritical
("infinite included": every pricing is subcritical, G2, and the library builds no other law), and the nonnegative arm at
such a law.
"""

import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import measure

SEEDS = range(3)
SMALL = ["acyclic", "right_linear", "left_linear", "middle_linear", "branching", "ternary", "mutual_linear",
         "epsilon", "unit_chain"]


def small_grammars():
    import grammars as G
    return [getattr(G, n) for n in SMALL]


@pytest.mark.parametrize("seed", SEEDS)
def test_expected_charge_is_the_expected_accumulated_charge_by_brute_force_over_derivations(grammar, seed):
    """II.1(b): 𝔼[X^gamma_R] = Γ̄(R), at every rule, against the depth-iterated law (tail < 1e-12)."""
    I = X.make(grammar, seed)
    p = I.priced()
    mom = X.depth_moments(grammar, I.P, I.gamma, K=1)
    assert O.rel(p.solved_charge.array, mom[1]) < 1e-10
    assert O.rel(I.solved_charge, mom[1]) < 1e-10          # (and my own fixed point agrees: the oracle is consistent)


@pytest.mark.parametrize("seed", SEEDS)
def test_expected_charge_solves_x_equals_d_plus_Mx_and_is_the_Neumann_series(grammar, seed):
    """II.1(c): Γ̄ is the unique solution of x = d + Mx, d(R) = <gamma>_R, and Γ̄ = sum_k M^k d."""
    g = grammar
    I = X.make(g, seed)
    gbar = I.priced().solved_charge.array
    d = np.bincount(g.prod_rule, I.P * I.gamma, minlength=len(g.n))   # <gamma>_R = sum_p P(p|R) gamma_p
    assert O.rel(np.linalg.solve(np.eye(len(g.n)) - I.M, d), gbar) < 1e-10
    assert O.rel(d + I.M @ gbar, gbar) < 1e-10
    # Neumann partial sums increase to Γ̄ (every term is nonnegative)
    acc, term = np.zeros(len(g.n)), d.copy()
    for _ in range(100000):
        acc += term
        term = I.M @ term
        if np.max(term) < 1e-17 * np.max(acc):
            break
    assert O.rel(acc, gbar) < 1e-9 and np.all(acc <= gbar * (1 + 1e-12))


@pytest.mark.parametrize("seed", SEEDS)
def test_library_mean_matrix_and_output_are_the_pricing_form(grammar, seed):
    """II.1(d): P(p|R) Γ̄(p) = m_p Γ̄(R)/n_R (each production carries its share of Γ̄), and
    M(R,S) = sum_p P(p|R) c_p(S)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    P, gbar_prod, gbar = p.probabilities.array, p.solved_charge_through.array, p.solved_charge.array
    assert O.rel(P * gbar_prod, I.m * gbar[g.prod_rule] / g.n[g.prod_rule]) < 1e-10
    assert O.rel(p.mean_matrix(), I.M) < 1e-9
    # each production's share of the rule's solved charge sums to Γ̄(R) over the row
    assert O.rel(np.bincount(g.prod_rule, P * gbar_prod, minlength=len(g.n)), gbar) < 1e-10


@pytest.mark.parametrize("seed", SEEDS)
def test_visitation_is_the_neumann_series_for_every_start(grammar, seed):
    """II.2: v_s finite, = 𝟙_s + M^T v_s, = sum_k (M^T)^k 𝟙_s, for every start rule s."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    for s, name in enumerate(g.rules):
        v = measure.visits(p, start=name).array
        e = np.zeros(len(g.n))
        e[s] = 1.0
        assert np.all(np.isfinite(v)) and np.all(v >= -1e-13) and v[s] >= 1.0 - 1e-12  # roundoff may leave -1e-16 at unreachable rules
        assert X.nrel(v, e + I.M.T @ v) < 1e-10
        acc, term = np.zeros(len(g.n)), e.copy()
        for _ in range(100000):
            acc += term
            term = I.M.T @ term
            if np.max(term) < 1e-17 * np.max(acc):
                break
        assert X.nrel(v, acc) < 1e-9
        assert X.nrel(v, X.visits_oracle(g, I.M, s)) < 1e-9


@pytest.mark.parametrize("seed", SEEDS)
def test_visitation_iteration_converges_from_every_initial_vector(grammar, seed):
    """II.2: the iteration v <- 𝟙_s + M^T v converges from every initial vector, to the library's v_s."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    rng = np.random.default_rng(seed + 5)
    v_lib = measure.visits(p).array
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    for scale in (0.0, 1.0, 1e3):
        v = scale * rng.uniform(0, 5, len(g.n))
        for _ in range(200000):
            nv = e + I.M.T @ v
            if np.max(np.abs(nv - v)) < 1e-14 * max(1.0, np.max(nv)):
                v = nv
                break
            v = nv
        assert X.nrel(v, v_lib) < 1e-8


@pytest.mark.parametrize("seed", SEEDS)
def test_production_visits_and_expected_size_and_the_ledger_identity(grammar, seed):
    """II.2: t_s(p) = v_s(R) m_p Γ̄(R)/(n_R Γ̄(p)); 𝔼|tau| = sum_R v_s(R); II.1(f): sum_R v_s(R) d(R) = Γ̄(s)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    d = np.bincount(g.prod_rule, I.P * I.gamma, minlength=len(g.n))
    for s, name in enumerate(g.rules):
        v = X.visits_oracle(g, I.M, s)
        t = measure.production_visits(p, start=name).array
        assert X.nrel(t, v[g.prod_rule] * I.m * I.solved_charge[g.prod_rule] / (g.n[g.prod_rule] * I.prod_solved_charge)) < 1e-9
        assert X.nrel(t, v[g.prod_rule] * I.P) < 1e-9
        assert abs(measure.expected_size(p, start=name) - v.sum()) <= 1e-9 * v.sum()
        assert abs(p.expected_size(name) - v.sum()) <= 1e-9 * v.sum()
        assert abs(float(v @ d) - I.solved_charge[s]) <= 1e-9 * I.solved_charge[s]
        assert abs(measure.charge_mean(p)[name] - I.solved_charge[s]) <= 1e-9 * I.solved_charge[s]


@pytest.mark.parametrize("seed", SEEDS)
def test_signed_additive_statistic_is_visits_times_the_row_expectations(grammar, seed):
    """II.1(e) (`PricedGrammars.Book.ChapterII.solvedCharge_eq_statMean_charge`): at a subcritical law, for a SIGNED statistic f over the productions, 𝔼[sum over the nodes of
    f] = sum_p t_s(p) f(p) (production visits = visits times the row), at every start; brute force by
    `moracle.depth_moments` (the law's first moment by depth, independent of the library)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    rng = np.random.default_rng([seed, 33])
    for _ in range(2):
        f = rng.normal(0.0, 1.0, len(g.productions))
        brute = X.depth_moments(g, I.P, f, K=1)[1]
        lib = measure.statistic_mean(p, f).array
        for s, name in enumerate(g.rules):
            t = measure.production_visits(p, start=name).array
            scale = max(1.0, float(np.abs(f).max() * measure.expected_size(p, start=name)))
            assert abs(float(t @ f) - brute[s]) <= 1e-9 * scale
            assert abs(lib[s] - brute[s]) <= 1e-9 * scale


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
def test_visits_charge_and_size_against_explicit_enumeration(make):
    """II.1/II.2 by brute force: list every derivation up to a size cap (tail mass reported), and read the
    expected charge, production counts and node counts per rule off the list."""
    g = make()
    for seed in range(8):          # find an instance whose tail beyond the cap is small
        I = X.make(g, seed, rho_max=0.55)
        cap = 15 if len(g.n) == 1 else 13
        counts, sizes = X.all_derivations(g, g.start_index, cap)
        prob = np.exp(counts @ np.log(I.P))
        tail = 1.0 - prob.sum()
        if tail < 2e-4:
            break
    else:
        pytest.skip("no instance with a small enough tail under the size cap")
    p = I.priced()
    gbar_enum = float(prob @ (counts @ I.gamma))
    t_enum = (prob[:, None] * counts).sum(axis=0)
    # the neglected derivations have probability `tail` and bounded (by the geometric tail) charge: slack
    # proportional to the tail times the largest charge scale reachable is generous
    slack = 50 * tail * max(1.0, I.solved_charge.max()) + 1e-9
    assert abs(gbar_enum - p.solved_charge[g.rules[g.start_index]]) <= slack
    assert np.max(np.abs(t_enum - measure.production_visits(p).array)) <= 50 * tail * max(1, t_enum.max()) + 1e-9
    assert abs(prob @ sizes - measure.expected_size(p)) <= 50 * tail * max(1.0, measure.expected_size(p)) + 1e-9


MC_GRAMMARS = ["acyclic", "right_linear", "branching", "mutual", "chain", "costs", "unit_chain", "tangled"]


@pytest.mark.parametrize("name", MC_GRAMMARS)
def test_monte_Carlo_mean_charge_and_visits(name):
    """II.1(b) and II.2 by simulation: the mean accumulated charge of drawn derivations is Γ̄(s) and the mean
    node count per rule is v_s(R), within 5 standard errors (seeded draws through `sample`)."""
    import grammars as G
    g = getattr(G, name)()
    I = X.make(g, 1, rho_max=0.7)
    p = I.priced()
    n = 4000
    batch = p.sample(n, seed=np.random.default_rng(123))
    charge = p.charge
    acc = np.array([d.accumulated_charge(charge) for d in batch])
    se = acc.std(ddof=1) / np.sqrt(n)
    assert abs(acc.mean() - I.solved_charge[g.start_index]) <= 5 * se + 1e-12
    names = list(g.rules)
    cnt = np.zeros((n, len(names)))
    for i, d in enumerate(batch):
        for node in d.nodes():
            cnt[i, names.index(node.rule)] += 1
    v = X.visits_oracle(g, I.M, g.start_index)
    for r in range(len(names)):
        se_r = cnt[:, r].std(ddof=1) / np.sqrt(n)
        assert abs(cnt[:, r].mean() - v[r]) <= 5 * se_r + 1e-12, names[r]
    assert abs(np.mean([d.size for d in batch]) - v.sum()) <= 5 * np.std([d.size for d in batch], ddof=1) / np.sqrt(n)


@pytest.mark.parametrize("name", ["branching", "mutual", "chain"])
def test_finite_almost_surely_and_sampling_from_any_rule(name):
    """II.1(a): every drawn derivation is finite (the draws finish), from every rule used as the start."""
    import grammars as G
    g = getattr(G, name)()
    p = G.__dict__[name]().price()
    for r in g.rules:
        batch = p.sample(300, seed=7, rule=r)
        assert all(d.rule == r and d.size >= 1 for d in batch)


# ------------------------------------------------------------------------------------------------ II.27 (cut pricing)
import l4families as F  # noqa: E402
import l4oracle as L4  # noqa: E402


class FixedComp(scfg.ComponentCharge):
    """A frozen component-supplied charge read as data: `values[(rule, i)]` (default 1) on every production."""

    def __init__(self, values):
        self.values = dict(values)

    def of_component(self, grammar, component, below):
        inside = set(component)
        return np.array([self.values.get((p.rule, p.index), 1.0) for p in grammar.productions
                         if grammar.rule_index(p.rule) in inside])


CUT_FAMILIES = {"kcomp": F.KComp, "below": F.BelowCharge, "diversity": scfg.DiversityCharge}


def _drawn_law_readings(g, P, gamma_prime):
    """My own re-chart readings of the cut law P (rows of the cut pricing, mean matrix on the FULL grammar)."""
    M = O.mean_matrix(g, P)
    assert O.rho(M) < 1.0
    d = np.bincount(g.prod_rule, P * gamma_prime, minlength=len(g.n))
    gbar_prime = np.linalg.solve(np.eye(len(g.n)) - M, d)
    return gbar_prime, O.read_off(g, gamma_prime, P)


def test_witness_II27_the_cut_triple_is_not_the_expectation_on_the_full_grammar():
    """W-II.27: A -> A T | a, T -> t1 | t2, cut charge 1/2 on the stay, 1 elsewhere, equal shares."""
    g = scfg.Grammar.from_text('A -> A T | "a"\nT -> "t1" | "t2"')
    p = scfg.Grammar.price(g, charge=FixedComp({("A", 0): 0.5}))
    assert p.cut
    A, T = g.rule_index("A"), g.rule_index("T")
    gbar = p.solved_charge.array
    assert gbar[T] == pytest.approx(1.0, abs=1e-12)
    assert gbar[A] == pytest.approx((1 + np.sqrt(17)) / 4, abs=1e-12)
    assert p.solved_charge_through.array[0] == pytest.approx(1.7808, abs=1e-4)
    assert p.probabilities.array[0] == pytest.approx(0.3596, abs=1e-4)
    gamma = p.charge.array
    gbar_prime, m1 = _drawn_law_readings(g, p.probabilities.array, gamma)
    assert gbar_prime[A] == pytest.approx(1.8423, abs=1e-4) and abs(gbar_prime[A] - gbar[A]) > 0.5     # Γ̄' on G differs from Γ̄^cut
    assert gbar_prime[T] == pytest.approx(gbar[T], abs=1e-12)
    assert m1[[0, 1]] == pytest.approx([1.3048, 0.6952], abs=1e-4)                    # m' is not the unit shares
    gbar_prod_prime = O.through_of(g, gamma, gbar_prime)
    assert gbar_prod_prime[0] == pytest.approx(3.3423, abs=1e-4)
    # the library's re-chart reads the same
    r = scfg.cut.rechart(p)
    assert np.array(r.shares.array if hasattr(r.shares, "array") else r.shares) == pytest.approx(m1, abs=1e-9)
    assert r.expected_charge.array == pytest.approx(gbar_prime, rel=1e-9)
    # Γ̄_{gamma, m'}(A) on G reproduces the drawn row
    gbar_q = O.solve_fixed_point(g, gamma, m1)
    assert gbar_q == pytest.approx(gbar_prime, rel=1e-8)
    Pq, _ = O.output(g, gamma, m1, gbar_q)
    assert Pq == pytest.approx(p.probabilities.array, rel=1e-8)


@pytest.mark.parametrize("fam", sorted(CUT_FAMILIES))
@pytest.mark.parametrize("seed", range(2))
def test_cut_pricing_piece_and_rechart(grammar, fam, seed):
    """II.27(b): at every positive charge gamma' on G the re-chart m' = chi^{-1}(P^cut) exists, Γ̄' = (I-M)^{-1} d^{gamma'}
    on the full grammar, Γ̄'(·) = y, and the priced law at (gamma', m') is the cut law itself."""
    g = grammar
    rng = np.random.default_rng(seed)
    p = g.price(charge=CUT_FAMILIES[fam](), shares=O.random_shares(g, rng, 0.8))
    assert p.cut
    L4.check_pricing(p)                                                  # solved on the cut skeleton (I.26)
    P = p.probabilities.array
    for gp in (O.random_charge(g, rng, 0.2, 5), p.charge.array):
        gbar_prime, mp = _drawn_law_readings(g, P, gp)
        assert mp is not None and np.all(mp > 0)
        r = scfg.cut.rechart(p, charge=gp)
        assert O.rel(r.expected_charge.array, gbar_prime) < 1e-9
        assert O.rel(np.array(r.shares.array), mp) < 1e-8
        # the priced law on G at (gamma', m') IS the cut law (re-solve with my own fixed point on the full grammar)
        gbar_q = O.solve_fixed_point(g, gp, mp)
        Pq, _ = O.output(g, gp, mp, gbar_q)
        assert O.rel(gbar_q, gbar_prime) < 1e-8 and O.rel(Pq, P) < 1e-8
        # the shares sum to n_R
        assert np.allclose(np.bincount(g.prod_rule, mp, minlength=len(g.n)), g.n, rtol=1e-9)


@pytest.mark.parametrize("fam", sorted(CUT_FAMILIES))
def test_cut_pricing_comparison_at_the_cut_charge(grammar, fam):
    """II.27(c): at gamma' = gamma_cut, Γ̄' >= Γ̄^cut with equality at R exactly when no production of a rule of C(R)
    reachable from R inside C(R) references a rule outside C(R); m' = m at R exactly when Γ̄'(·)/Γ̄'(R) = Γ̄^cut(·)/Γ̄^cut(R)
    on the productions of R."""
    g = grammar
    rng = np.random.default_rng(3)
    p = g.price(charge=CUT_FAMILIES[fam](), shares=O.random_shares(g, rng, 0.6))
    gamma, m, gbar, gbar_prod, P = L4.arrays(p)
    gbar_prime, mp = _drawn_law_readings(g, P, gamma)
    assert np.all(gbar_prime >= gbar * (1 - 1e-12))
    gbar_prod_prime = O.through_of(g, gamma, gbar_prime)
    comps = O.components(g)
    where = {r: ci for ci, (c, _) in enumerate(comps) for r in c}
    A = O.rule_graph(g)
    for R in range(len(g.n)):
        comp = set(comps[where[R]][0])
        inside_reach = {R}
        stack = [R]
        while stack:
            x = stack.pop()
            for y in np.flatnonzero(A[x]):
                if y in comp and y not in inside_reach:
                    inside_reach.add(y)
                    stack.append(y)
        leaves = any(A[x, y] and y not in comp for x in inside_reach for y in range(len(g.n)))
        if leaves:
            assert gbar_prime[R] > gbar[R] * (1 + 1e-12), (g.rules[R], gbar_prime[R], gbar[R])
        else:
            assert gbar_prime[R] == pytest.approx(gbar[R], rel=1e-9)
        ix = np.flatnonzero(g.prod_rule == R)
        same_ratio = np.allclose(gbar_prod_prime[ix] / gbar_prime[R], gbar_prod[ix] / gbar[R], rtol=1e-8, atol=0)
        same_share = np.allclose(mp[ix], m[ix], rtol=1e-8, atol=0)
        assert same_ratio == same_share, (g.rules[R], mp[ix], m[ix])


@pytest.mark.parametrize("fam", ["kcomp", "below"])
def test_cut_pricing_piece_is_the_expectation_over_the_piece(fam):
    """II.27(a): the solved charge Γ̄^cut(R) is the expected gamma_cut-charge over the piece of a drawn derivation (seeded Monte
    Carlo, 5 standard errors), and Γ̄^cut solves x = d + M^cut x with the cut mean matrix."""
    import grammars as G
    g = G.mutual()
    p = g.price(charge=CUT_FAMILIES[fam]())
    gamma, m, gbar, gbar_prod, P = L4.arrays(p)
    gc = L4.cut_grammar(g)
    Mc = O.mean_matrix(gc, P)
    d = np.bincount(g.prod_rule, P * gamma, minlength=len(g.n))
    assert O.rel(np.linalg.solve(np.eye(len(g.n)) - Mc, d), gbar) < 1e-10
    assert O.rel(d + Mc @ gbar, gbar) < 1e-10
    for r in g.rules:
        xs = np.array([scfg.cut.piece_charge(p, dd) for dd in p.sample(3000, seed=11, rule=r)])
        se = xs.std(ddof=1) / np.sqrt(len(xs))
        assert abs(xs.mean() - gbar[g.rule_index(r)]) <= 5 * se + 1e-9, (r, xs.mean(), gbar[g.rule_index(r)], se)
