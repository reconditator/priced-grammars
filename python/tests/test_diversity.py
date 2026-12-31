"""The Diversity charge (Chapter 6, G54), the cut pricing (I.D14, II.D13, II.27) and the re-based charge
at structure changes (VII.D3(b)) with Chapter 7's re-base witnesses."""

import itertools
import math

import numpy as np
import pytest

import scfg
from grammars import BATTERY
from scfg import Grammar, solve
from scfg.cut import effective_charge, piece_charge, rechart
from scfg.families import DiversityCharge, export_map, export_vector_charge, export_vector_pricing, exports
from scfg.structure import Annotate, Equal, Law, exact_depth_limit

D = DiversityCharge()
RTOL = 1e-9


def G(text):
    return Grammar.from_text(text)


def base(g):
    return g.price(charge=D)


def eff(p, rule):
    return exports(p)[rule]


def rows(p, rule):
    return p.probabilities.row(rule)


def radius(M):
    return float(np.max(np.abs(np.linalg.eigvals(M)))) if M.size else 0.0


def random_shares(g, rng, spread=1.0):
    w = np.exp(spread * rng.normal(size=len(g.productions)))
    tot = np.bincount(g.prod_rule, w)
    return w * g.n[g.prod_rule] / tot[g.prod_rule]


def battery():
    return [make() for make in BATTERY]


# -- G54: the positivity condition (IV.2) ----------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_positivity_condition_every_export_at_least_one_and_charge_in_unit_interval(make):
    """IV.2(a): one export vector; `eff_D ≥ 1`; `γ_D ∈ (0, 1]` at every production."""
    g = make()
    p = base(g)
    gamma = p.charge.array
    assert p.cut and np.all(gamma > 0) and np.all(gamma <= 1 + 1e-12)
    e = exports(p).array
    assert np.all(e >= 1 - 1e-12)
    # the charge is the charge at an export vector, the base's own diversities (IV.D5: pool = eff)
    assert np.allclose(export_vector_charge(g, e), gamma, rtol=1e-9)


def test_check_family_passes_positivity_condition_naming_and_merge():
    """IV.2(f), IV.D12: registered against the contract with no added hypothesis."""
    report = scfg.check_family(D, battery())
    assert report.ok, report.failures
    assert report.merges_tested >= 1


@pytest.mark.parametrize("make", BATTERY)
def test_charge_is_one_exactly_where_every_reachable_rule_below_has_one_production(make):
    """IV.2(c)."""
    g = make()
    gamma = base(g).charge.array
    outside = g.C - g.C_cut
    for k, prod in enumerate(g.productions):
        refs = np.flatnonzero(outside[k])
        single = all(
            all(g.n[s] == 1 for s in np.flatnonzero(scfg.graph.reachable(g.C, g.prod_rule, len(g.rules), r)))
            for r in refs
        )
        assert (abs(gamma[k] - 1) < 1e-12) == single, prod.key


def test_productivity_is_the_only_condition_witness():
    """IV.2(d): a rule below that cannot finish leaves no export (no share vector prices it; the gate)."""
    with pytest.raises(scfg.NotProductive):
        G('S -> "a" | X\nX -> "x" X')
    # every productive battery grammar has the charge (the positive half is the positivity condition test above)


def test_the_log_of_the_variety_is_not_a_charge_witness():
    """IV.2(e): `−ln γ_D` vanishes on a component referencing nothing outside, so it is not positive on every active production."""
    g = G('S -> "a" S | "b"')
    log_charge = -np.log(base(g).charge.array)
    assert np.all(log_charge == 0)
    with pytest.raises(scfg.GrammarError):
        g.price(charge=log_charge)


# -- IV.1: the pricing at every export vector is safe --------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_pricing_safe_at_every_export_vector_and_share_vector(make):
    """IV.1(a)–(d): positive charge, proper strictly positive rows, block certificate, ρ(M) < 1."""
    g = make()
    rng = np.random.default_rng(5)
    for _ in range(4):
        pool = np.exp(rng.uniform(0, 4, len(g.rules)))
        m = random_shares(g, rng)
        p = export_vector_pricing(g, pool, m)
        P = p.probabilities.array
        assert np.all(P > 0) and np.allclose(np.bincount(g.prod_rule, P), 1)
        M = p.mean_matrix()
        assert radius(M) < 1
        d = np.bincount(g.prod_rule, P * p.charge.array)
        gbar = p.solved_charge.array
        for comp in g.condensation:
            c = list(comp.rules)
            assert np.allclose(gbar[c], d[c] + M[np.ix_(c, c)] @ gbar[c], rtol=1e-9)        # Γ̄ = d + M_C Γ̄
            assert radius(M[np.ix_(c, c)]) <= 1 - d[c].min() / gbar[c].max() + 1e-12


@pytest.mark.parametrize("make", BATTERY)
def test_decoupling_component_reads_its_own_charge_and_shares(make):
    """IV.1(e) / IV.19(a): `Γ̄|_C`, `P|_C` are functions of `γ|_C` and `m|_C` alone."""
    g = make()
    rng = np.random.default_rng(1)
    p = base(g)
    for comp in g.condensation:
        inside = np.isin(g.prod_rule, comp.rules)
        m = random_shares(g, rng)
        m[inside] = 1.0
        q = p.with_shares(m)
        c = list(comp.rules)
        assert np.allclose(q.solved_charge.array[c], p.solved_charge.array[c], rtol=1e-10)
        assert np.allclose(q.probabilities.array[inside], p.probabilities.array[inside], rtol=1e-10)


# -- IV.3: one bottom-up pass is one global solve -----------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_bottom_up_equals_one_global_cut_solve(make):
    """IV.3(c): the assembled grammar is the single cut pricing at `(γ_D^m, m)`, at any shares m."""
    g = make()
    rng = np.random.default_rng(2)
    for m in (np.ones(len(g.productions)), random_shares(g, rng)):
        res = solve.solve(g, D, m)
        gbar = solve.solve_global_oracle(g, res.charge, m, cut=True)
        assert np.allclose(gbar, res.solved_charge, rtol=1e-9)


@pytest.mark.parametrize("make", BATTERY)
def test_lagged_export_iteration_reaches_the_export_vector_in_height_passes(make):
    """IV.3(b): `pool_{k+1} = eff_{pool_k,m}` from any positive start is exact after |V| passes."""
    g = make()
    rng = np.random.default_rng(3)
    m = random_shares(g, rng)
    target = exports(scfg.priced.price(g, solve.solve(g, D, m).charge, m, cut=True)).array
    pool = np.exp(rng.uniform(0, 3, len(g.rules)))
    for _ in range(len(g.rules)):
        pool = export_map(g, pool, m).array
    assert np.allclose(pool, target, rtol=1e-8)


# -- IV.5: the component-local ledger -----------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_exports_from_the_own_solve_equal_the_ledger(make):
    """IV.5(a)–(c): the supplied charge (from IV.5(a)) equals the charge at the export vector of the full-ledger
    diversities; all-exit rules have `eff = Σ_p below(p)`; cyclic rules `ln eff > ln N_walk`."""
    g = make()
    p = base(g)
    e = exports(p).array
    gbar = p.solved_charge.array
    below = 1 / p.charge.array
    for comp in g.condensation:
        for r in comp.rules:
            if not comp.cyclic:
                assert math.isclose(e[r], below[g.prod_rule == r].sum(), rel_tol=1e-9)
            else:
                assert math.log(e[r]) - math.log(g.n[r] / gbar[r]) > 1e-12


# -- IV.7: exit balancing at depth --------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_exit_balancing_at_depth(make):
    """IV.7(a) at the base; (b) at the frozen charge and any shares: ratio of `eff_D` times shares."""
    g = make()
    p = base(g)
    q = p.with_shares(random_shares(g, np.random.default_rng(4)))
    below = 1 / p.charge.array
    exits = ~g.stays
    for r in range(len(g.rules)):
        ks = np.flatnonzero(exits & (g.prod_rule == r))
        for a, b in itertools.pairwise(ks):
            P, Q, m = p.probabilities.array, q.probabilities.array, q.shares.array
            assert math.isclose(P[a] / P[b], below[a] / below[b], rel_tol=1e-9)
            assert math.isclose(Q[a] / Q[b], below[a] / below[b] * m[a] / m[b], rel_tol=1e-9)


# -- IV.9, IV.10: maximality at equal shares; the acyclic reading -------------------------------


def test_maximality_at_an_all_exit_rule_only_at_equal_shares():
    """IV.9: varying the row of an all-exit rule alone, `eff(R) ≤ Σ_p below(p)`, equality iff `m ≡ 1`."""
    g = G('R -> A | B B | "c"\nA -> "a" A | "x"\nB -> "b1" | "b2"')
    p = base(g)
    top = (1 / p.charge.row("R")).sum()
    assert math.isclose(eff(p, "R"), top, rel_tol=1e-9)
    rng = np.random.default_rng(6)
    for _ in range(10):
        m = np.ones(len(g.productions))
        m[:3] = random_shares(G('R -> "a" | "b" | "c"'), rng)
        assert eff(p.with_shares(m), "R") < top


def test_acyclic_below_is_the_uniform_law_on_derivations():
    """IV.10(a), (b): `eff_D = |Der|`, `Γ̄_D = n/|Der|`, rows = fractions of `Der`; any shares ≤ `|Der|`."""
    g = G('S -> A B | "c"\nA -> "a1" | "a2"\nB -> "b1" | "b2" | "b3"')
    p = base(g)
    assert math.isclose(eff(p, "S"), 7) and math.isclose(p.solved_charge["S"], 2 / 7)
    assert np.allclose(rows(p, "S"), [6 / 7, 1 / 7])
    rng = np.random.default_rng(7)
    for _ in range(10):
        assert exports(p.with_shares(random_shares(g, rng))).array[0] < 7


# -- IV.13: level fairness and its witnesses ----------------------------------------------------


def test_stay_free_and_the_below_hypothesis_witness():
    """IV.13(d): a cyclic `B` below `R`; the stay-free derivations are not equiprobable."""
    p = base(G('R -> "c" | B\nB -> "b" B | "b2"'))
    assert math.isclose(p.solved_charge["B"], math.sqrt(2), rel_tol=1e-12)
    assert math.isclose(eff(p, "B"), 2.35186, rel_tol=1e-5)
    assert math.isclose(p.solved_charge["R"], 2 / (1 + eff(p, "B")), rel_tol=1e-12)
    P_c = p.probability("R", 0)
    P_b = p.probability("R", 1) * p.probability("B", 1)
    assert math.isclose(P_c, 0.29834, rel_tol=1e-4) and math.isclose(P_b, 0.49615, rel_tol=1e-4)


def test_two_stays_in_a_linear_component_witness():
    """IV.13(e): `Γ̄_D(A) = (1+√5)/2`; the two one-stay derivations stand in ratio ≈ 0.61803."""
    p = base(G('A -> A | A T | "a"\nT -> "t1" | "t2"'))
    gbar_A = p.solved_charge["A"]
    assert math.isclose(gbar_A, (1 + math.sqrt(5)) / 2, rel_tol=1e-12)
    assert math.isclose(p.charge[("A", 1)], 0.5)
    ratio = p.probability("A", 1) * 0.5 / p.probability("A", 0)  # A → A T, T → t_i  vs  A → A, then a each
    assert math.isclose(ratio, (1 + gbar_A) / (1 + 2 * gbar_A), rel_tol=1e-9)


def test_level_fairness_single_rule_one_stay():
    """IV.13(b): one stay of multiplicity one, nothing cyclic below: derivations with j stays are
    equiprobable at the base (checked through the closed form)."""
    p = base(G('R -> "a" R | X | "c"\nX -> "x1" | "x2"'))
    gbar = p.solved_charge["R"]
    g_s = math.log(p.solved_charge_through[("R", 0)] / p.charge[("R", 0)])
    for j in range(4):
        expected = ((gbar / 3) * math.exp(-g_s)) ** j * (gbar / 3)
        via_c = p.probability("R", 0) ** j * p.probability("R", 2)
        via_x = p.probability("R", 0) ** j * p.probability("R", 1) * p.probability("X", 0)
        assert math.isclose(via_c, expected, rel_tol=1e-9) and math.isclose(via_x, expected, rel_tol=1e-9)


# -- IV.17, IV.18, IV.19: the base and its frozen charge ----------------------------------------


def test_routing_a_stay_through_an_extra_rule_can_move_the_export():
    """IV.17(a) witness (= VII.27(c), FACTOR under the re-based charge)."""
    assert math.isclose(eff(base(G('L -> "a" "b" L | "c"')), "L"), 2.3518, rel_tol=1e-4)
    assert math.isclose(eff(base(G('L -> "a" M | "c"\nM -> "b" L')), "L"), 1.9612, rel_tol=1e-4)


def test_pruning_neutral_and_sufficient_statistic():
    """IV.17(e) and IV.18(a): the base below a rule depends only on what that rule reaches, and above a
    sub-space only its export matters."""
    big = base(G('S -> T T | "s"\nT -> "t" T | U\nU -> "u1" | "u2"'))
    small = base(G('T -> "t" T | U\nU -> "u1" | "u2"'))
    for R in ("T", "U"):
        assert np.allclose(rows(big, R), rows(small, R))
        assert math.isclose(big.solved_charge[R], small.solved_charge[R])
    one = base(G('S -> X S | "a"\nX -> "x1" | "x2"'))
    two = base(G('S -> X S | "a"\nX -> Y\nY -> "y1" | "y2"'))
    assert np.allclose(rows(one, "S"), rows(two, "S"), rtol=1e-12)


def test_cut_not_priced_in_witness():
    """IV.19(e): the base is the cut pricing; the priced-in solve at `γ_D` differs."""
    g = G('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')
    p = base(g)
    assert math.isclose(p.solved_charge["A"], (11 + math.sqrt(185)) / 16, rel_tol=1e-12)
    assert math.isclose(p.probability("A", 1), 0.2312, rel_tol=1e-3)
    priced_in = g.price(charge=p.charge.array)
    assert math.isclose(priced_in.solved_charge["A"], (7 + math.sqrt(369)) / 16, rel_tol=1e-12)
    assert math.isclose(priced_in.probability("A", 1), 0.1810, rel_tol=1e-3)


@pytest.mark.parametrize("make", BATTERY)
def test_base_solved_once_and_frozen(make):
    """IV.D5, IV.D6, IV.19(a), (b): shares moves and re-charges keep the frozen charge and the cut."""
    g = make()
    p = base(g)
    m = random_shares(g, np.random.default_rng(8))
    q = p.with_shares(m)
    assert q.cut and q.family == D and np.array_equal(q.charge.array, p.charge.array)
    assert np.allclose(g.price(charge=D, shares=m).probabilities.array, q.probabilities.array)
    r = p.recharge({g.productions[0].key: 0.3})
    assert r.cut and r.family is None and r.spectral_radius() < 1
    assert p.certificate().supersolution and p.certificate().stopping_epochs is not None


# -- the cut pricing: piece and re-chart (II.27) --------------------------------------------------


def test_rechart_witness_W_II_27():
    """II.27 witness: `A → A T | a`, `T → t1 | t2`, cut charge 1/2 on the stay (the Diversity charge)."""
    p = base(G('A -> A T | "a"\nT -> "t1" | "t2"'))
    assert math.isclose(p.charge[("A", 0)], 0.5)
    assert math.isclose(p.solved_charge["A"], (1 + math.sqrt(17)) / 4, rel_tol=1e-12)
    assert math.isclose(p.probability("A", 0), 0.3596, rel_tol=1e-3)
    assert math.isclose(p.solved_charge_through[("A", 0)], 1.7808, rel_tol=1e-4)
    r = rechart(p)
    assert math.isclose(r.expected_charge["A"], 1.8423, rel_tol=1e-4)
    assert math.isclose(r.expected_charge["T"], 1.0)
    assert np.allclose(r.shares.row("A"), [1.3048, 0.6952], atol=1e-4)
    again = p.grammar.price(charge=p.charge.array, shares=r.shares.array)     # (γ′, m′) on G: the cut law
    assert np.allclose(again.probabilities.array, p.probabilities.array, rtol=1e-9)


@pytest.mark.parametrize("make", BATTERY)
def test_rechart_comparison_and_piece(make):
    """II.27(b), (c): `Γ̄′ ≥ Γ̄^cut`, equal exactly where no in-component production reaches outside."""
    g = make()
    p = base(g)
    gbar, gbar_prime = p.solved_charge.array, rechart(p).expected_charge.array
    assert np.all(gbar_prime >= gbar * (1 - 1e-10))
    mixed = (g.C - g.C_cut).sum(axis=1) > 0
    for comp in g.condensation:
        for r in comp.rules:
            reach = scfg.graph.reachable(g.C_cut, g.prod_rule, len(g.rules), r)
            leaks = np.any(mixed & reach[g.prod_rule])
            assert (gbar_prime[r] > gbar[r] * (1 + 1e-10)) == leaks


def test_piece_charge_is_cut_expected_charge_on_average():
    """II.27(a): the solved charge `Γ̄^cut(R)` is the expected charge over the piece."""
    p = base(G('A -> A T | "a"\nT -> "t1" | "t2"'))
    draws = p.sample(20000, seed=3)
    mean = np.mean([piece_charge(p, d) for d in draws])
    assert abs(mean - p.solved_charge["A"]) < 0.03


def test_effective_charge_is_the_priced_in_charge():
    g = G('S -> "s" S | T\nT -> "x" | "y"')
    gbar = g.price().solved_charge.array
    gamma = effective_charge(g, np.ones(4), gbar)
    assert np.allclose(gamma, [1, 1 + gbar[1], 1, 1])


# -- masks at the Diversity family (IV.20) --------------------------------------------------------


def test_admissible_mask_solves_a_new_base_and_can_raise_a_charge():
    """IV.20(a), (c): masking an acyclic `S` below a cyclic rule to one terminal drops `eff(S)` to one
    and raises the charge of the production that references it."""
    p = base(G('L -> L S | "a"\nS -> "s1" | "s2"'))
    change = p.mask([("S", 1)])
    q = change.priced
    assert q.cut and q.family == D
    assert math.isclose(eff(q, "S"), 1) and math.isclose(eff(p, "S"), 2)
    assert q.charge[("L", 0)] > p.charge[("L", 0)]
    assert np.allclose(q.charge.array, base(q.grammar).charge.array)
    back = change.undo().priced                                               # VII.38: the base returns
    assert np.allclose(back.probabilities.array, p.probabilities.array, rtol=1e-10)


def test_mask_through_another_rule_may_lower_the_charge():
    """IV.20(c), the computed illustration: `eff(U)` rises 23328 → ≈ 59720.5 and the charge of
    `T → S U` falls from `6⁻⁶` to ≈ 1.674e-5."""
    x = ' '.join(['X'] * 3)
    g = G(f'T -> S U\nU -> S {x} | U {x} | U {x}\nS -> "s1" | "s2"\n'
          'X -> "x1" | "x2" | "x3" | "x4" | "x5" | "x6"')
    p = base(g)
    q = p.mask([("S", 1)]).priced
    assert math.isclose(eff(p, "U"), 23328, rel_tol=1e-6)
    assert math.isclose(eff(q, "U"), 59720.5, rel_tol=1e-5)
    assert math.isclose(p.charge[("T", 0)], 6.0**-6, rel_tol=1e-9)
    assert math.isclose(q.charge[("T", 0)], 1.674e-5, rel_tol=1e-3)


# -- the re-based charge at structure changes (VII) --------------------------------------------------


class ComponentsOfChildren(scfg.ComponentCharge):
    """VII.2(a)′'s witness family: `γ(p) = 1/(1 + k(p))`, `k(p)` the number of distinct components other
    than `p`'s holding a child of `p`; it meets every clause of the contract."""

    def of_component(self, grammar, component, below):
        comp = scfg.graph.component_of(grammar.condensation, len(grammar.rules))
        prods = np.flatnonzero(np.isin(grammar.prod_rule, component))
        here = comp[component[0]]
        return np.array([1 / (1 + len(set(comp[np.flatnonzero(grammar.C[k])]) - {here})) for k in prods])


def test_copies_in_distinct_components_can_move_the_pricing_witness():
    """VII.2(a)′ witness (G31): a split by `ref` of an acyclic rule moves the row of `s` 2/3 → 3/4."""
    fam = ComponentsOfChildren()
    assert scfg.check_family(fam, battery()).ok
    p = G('s -> A A | "b"\nA -> "a" | "a2"').price(charge=fam)
    assert math.isclose(p.solved_charge["s"], 2 / 3) and np.allclose(rows(p, "s"), [2 / 3, 1 / 3])
    q = p.duplicate("A", "ref", shares=Equal()).priced
    assert math.isclose(q.solved_charge[q.grammar.start], 1 / 2)
    assert np.allclose(rows(q, q.grammar.start), [3 / 4, 1 / 4])


def test_cut_preserving_duplication_carries_the_diversity_base():
    """VII.2(a): under the Diversity family a copy within one component carries the base."""
    p = base(G('A -> "a" B | "x"\nB -> "b" A | A A | "y"'))
    q = p.duplicate("B", "ref", shares=Equal()).priced
    assert q.grammar.rules != p.grammar.rules and len(q.grammar.condensation) == 1
    assert np.allclose(rows(q, "A"), rows(p, "A"), rtol=1e-9)
    for R in q.grammar.rules:
        if R != "A":
            assert np.allclose(rows(q, R), rows(p, "B"), rtol=1e-9)
    # the split-in-distinct-components case under Diversity: copies keep A's export, so it carries too
    r = base(G('s -> A A | "b"\nA -> "a" | "a2"'))
    assert np.allclose(rows(r.duplicate("A", "ref", shares=Equal()).priced, "s"), rows(r, "s"))


def test_not_cut_preserving_duplication_moves_it_witness():
    """VII.2(b): `s → A | b`, `A → A | a` split by parent: the row of `s` moves to `((1+x)/(2+x), ·)`."""
    p = base(G('s -> A | "b"\nA -> A | "a"'))
    x = eff(p, "A")
    assert np.allclose(rows(p, "s"), [x / (1 + x), 1 / (1 + x)])
    q = p.duplicate("A", "parent", shares=Equal()).priced
    assert np.allclose(rows(q, "s"), [(1 + x) / (2 + x), 1 / (2 + x)], rtol=1e-9)


def test_annotation_moves_the_diversity_base_witness():
    """VII.3(c): annotating `R` by two values raises `eff_D(T)` 3 → 5 and `P(s → T)` 3/4 → 5/6."""
    p = base(G('s -> T | "c"\nT -> R | "b"\nR -> "a" | "a2"'))
    assert math.isclose(eff(p, "T"), 3) and math.isclose(p.probability("s", 0), 3 / 4)
    q = Annotate({"R": 2}).apply(p, Equal()).priced
    T = next(r for r in q.grammar.rules if r.startswith("T"))
    assert math.isclose(eff(q, T), 5) and math.isclose(q.probability(q.grammar.start, 0), 5 / 6)


def test_factor_moves_the_export_witness():
    """VII.27(c) (G60): factoring the stay of `L → a b L | c` through a fresh rule."""
    p = base(G('L -> "a" "b" L | "c"'))
    q = p.factor(("L", 0), [0], shares=Equal()).priced
    assert math.isclose(eff(p, "L"), 2.3519, rel_tol=1e-4)
    assert math.isclose(eff(q, "L"), 1.9613, rel_tol=1e-4)
    assert np.allclose(q.charge.array, base(q.grammar).charge.array)        # a new base, re-solved


def test_group_carried_when_all_exit_and_moved_in_a_cycle_witness():
    """VII.32(c) (G75)."""
    p = base(G('R -> "a" | "b" | "c"'))
    q = p.group("R", [0, 1], shares=Equal()).priced
    assert math.isclose(eff(q, "R"), 3)
    assert np.allclose(sorted(rows(q, "R")), [1 / 3, 2 / 3])           # c, and ⟨X⟩ carrying {a, b}
    L = base(G('L -> L | "a" | "b"'))
    assert math.isclose(L.solved_charge["L"], math.sqrt(1.5)) and math.isclose(eff(L, "L"), 3.586, rel_tol=1e-3)
    M = L.group("L", [1, 2], shares=Equal()).priced
    assert math.isclose(M.solved_charge["L"], (math.sqrt(17) - 1) / 4, rel_tol=1e-12)
    assert math.isclose(eff(M, "L"), 3.923, rel_tol=1e-3)


def test_inline_reverses_the_group_witness():
    """VII.33(c) (G76): inlining `X` in `L → L | X`, `X → a | b` moves `eff_D(L)` 3.923 → 3.586."""
    p = base(G('L -> L | X\nX -> "a" | "b"'))
    q = p.inline(("L", 1), 0, shares=Equal()).priced
    assert math.isclose(eff(p, "L"), 3.923, rel_tol=1e-3) and math.isclose(eff(q, "L"), 3.586, rel_tol=1e-3)


def test_depth_limit_need_not_return_under_the_re_based_law():
    """VII.26(d) (G58): `s → a | s`; the pricing of `G^{≤K}` at the re-based charge puts `P(a) = 1/K`, the base `√2/2`."""
    p = base(G('s -> "a" | s'))
    assert math.isclose(p.probability("s", 0), math.sqrt(2) / 2)
    for K in (2, 5, 9):
        q = p.depth_limit(K, shares=Equal()).priced
        assert math.isclose(q.probability(q.grammar.start, 0), 1 / K, rel_tol=1e-9)


def test_exact_depth_limit_and_law_policy_under_the_re_based_law():
    """VII.39: the exact depth limit returns to the base under every family; `Law()` reads the new
    base's frozen charge through the cut's chart."""
    p = base(G('s -> "a" | s s'))
    q = exact_depth_limit(p, 4).priced
    assert q.cut and q.family == D and q.spectral_radius() < 1
    assert np.allclose(q.charge.array, base(q.grammar).charge.array)     # the new base, frozen
    d = p.depth_limit(3, shares=Law()).priced
    assert d.cut and np.all(d.probabilities.array > 0)
    # the Law() vector reproduces the base law given height at most 3 on the height-1 derivation `a`
    Pa = p.probability("s", 0)
    h = [0.0]
    for _ in range(3):
        h.append(Pa + (1 - Pa) * h[-1] ** 2)
    start = d.grammar.start
    assert math.isclose(d.probability(start, 0), Pa / h[3], rel_tol=1e-9)


def test_union_weights_each_grammar_by_its_variety():
    """VII.24(d): at equal start shares `ν_i ∝ eff_D(s_i)` under the Diversity family."""
    a = base(G('A -> "a1" | "a2" | "a3"'))
    b = base(G('B -> "b" B | "c"'))
    u = scfg.union(a, b, shares=Equal()).priced
    start = rows(u, u.grammar.start)
    assert np.allclose(start / start.sum(), np.array([3, eff(b, "B")]) / (3 + eff(b, "B")), rtol=1e-9)


def test_g31_mask_round_trip_and_keep_policy():
    """VII.38: undo after a change returns the base (skeleton returned, base re-solved)."""
    p = base(G('S -> "s" S | T\nT -> T T | "(" T ")" | D\nD -> "0" | "1"'))
    for change in (p.duplicate("T", "parent"), p.factor(("T", 1), [0]), p.group("D", [0, 1])):
        back = change.undo(Equal()).priced
        assert np.allclose(np.sort(back.probabilities.array), np.sort(p.probabilities.array), rtol=1e-9)


# -- the cut base through the levers (G44 cut arm, G64 re-based arm, V.D11) ---------------------


def test_share_mixing_at_a_cut_pricing_is_safe():
    """G44 at a cut pricing: mixing two share vectors at the frozen charge stays safe."""
    g = G('S -> S S | X | "a"\nX -> "x1" | "x2"')
    p = base(g)
    q = p.with_shares(random_shares(g, np.random.default_rng(9), 2.0))
    for t in (0.0, 0.3, 1.0):
        r = scfg.mix(p, q, t)
        assert r.cut and r.spectral_radius() < 1


def test_counter_skeleton_at_a_cut_base_draws_the_stage_law():
    """V.D11, V.30(c) (PricedGrammars.Book.ChapterV.counterSkeleton_admissible_install, PricedGrammars.Book.ChapterV.counterLaw_safe_existsUnique_chart): at a cut base the counter skeleton carries the base's FROZEN
    charge lifted by copying (the fresh start at 1), never re-based; G^𝒥 is priced whole, and the stage
    pricing's law at the share vector the chart reads off it is the stage law."""
    from scfg.counting import SizeTables
    from scfg.sweep.counter import CounterSkeleton

    g = G('S -> S X | "a"\nX -> "x1" | "x2"')
    b = base(g)
    tables = SizeTables.of(b, 64)
    cs = CounterSkeleton.build(b, tables, 6)
    assert not cs.cut
    for q, value in zip(cs.product.grammar.productions, cs.charge):
        origin = cs.product.origin[q.key]
        assert value == pytest.approx(1.0 if origin is None else b.charge.array[origin], rel=1e-12)
    rows_ = cs.rows_below.copy()
    start = [cs.product.grammar.production_positions[p.key]
             for p in cs.product.grammar.rule(cs.product.grammar.start)]
    q = np.ones(len(start)) / len(start)
    rows_[start] = q
    m = scfg.chart.read_off(cs.product.grammar, rows_, cs.charge)
    priced = scfg.priced.price(cs.product.grammar, cs.charge, m)
    assert np.allclose(priced.probabilities.array, rows_, rtol=1e-9)


def test_cut_base_from_a_recipe_and_sweep_draw():
    """V.D11: a `Base` recipe at the Diversity charge builds a cut base; the sweep draws from it."""
    from scfg.bases import UnitBase

    g = G('S -> "a" S | "b" | "c"')
    b = UnitBase().build(g, D)
    assert b.cut and np.allclose(b.probabilities.array, g.unit_base().probabilities.array)
    d = scfg.Sweep(base(g), budget=0.05).draw(3, seed=1)
    assert d.size >= 1


def test_product_with_itself_prices_as_the_grammar_and_law_is_the_product_of_experts():
    """VII.34(b), (c) (G77) under the re-based charge: the Diversity family reads no production data, so
    the identity product is `G` up to renaming; `Law()` installs the product of experts."""
    p = base(G('S -> S S | X | "a"\nX -> "x1" | "x2"'))
    q = scfg.product(p, p, shares=Equal()).priced
    assert q.cut and np.allclose(np.sort(q.probabilities.array), np.sort(p.probabilities.array), rtol=1e-9)
    r = scfg.product(p, p, shares=Law()).priced
    assert r.cut and r.spectral_radius() < 1


def test_a_diversity_charge_far_below_the_float_range_prices_in_logs():
    """Varieties multiply up the condensation: on the scale check's 250-rule grammar the Diversity
    charge reaches `e^{-10^9}`. It is carried in anchored logs through the cut solve and the pricing:
    the law is proper and subcritical, its logs are finite, and a share move keeps it."""
    import pathlib
    import sys
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "examples"))
    import scale_check

    from scfg.logsolve import log_sum_exp

    g = scale_check.synthetic(250, 0)
    p = g.price(charge=scfg.DiversityCharge())
    assert p.charge.log.min() < -1e8 and np.all(np.isfinite(p.charge.log))
    assert np.all(np.isfinite(p.probabilities.log))
    sums = np.exp(log_sum_exp(p.probabilities.log, g.prod_rule, len(g.rules)))
    assert np.allclose(sums, 1.0, atol=1e-12)
    assert p.spectral_radius() < 1 and p.solution.residual <= 1e-10
    q = p.with_shares(np.ones(len(g.productions)))
    assert np.allclose(q.probabilities.log, p.probabilities.log, rtol=1e-9, atol=1e-9)


@pytest.mark.slow
def test_diversity_on_plsql_reads_every_value_through_the_logs():
    """`grammars/real/plsql.json` (5,208 rules): log-charges down to about −67,785. The pricing, its
    certificate and the exports come through the anchored logs with no overflow or underflow warning;
    a plain float view shows 0 only where the value lies below the smallest double."""
    import pathlib
    import warnings

    from scfg.logsolve import log_sum_exp

    path = pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real" / "plsql.json"
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        g = Grammar.load(str(path))
        p = g.price(charge=D)
        cert = p.certificate(max_epochs=100_000)
        e = exports(p)
        q = p.with_shares(np.ones(len(g.productions)))
    tiny = math.log(np.finfo(float).tiny)
    assert p.charge.log.min() < -6e4 and np.all(np.isfinite(p.charge.log))
    for view in (p.charge, p.solved_charge, p.solved_charge_through):
        assert np.all(np.isfinite(view.log))
        assert np.all(view.log[view.array == 0] < tiny)          # 0 only below the smallest double
        assert np.all(view.array[view.log > tiny + 1] > 0)
    assert p.solved_charge[g.start] == 0.0 and p.solved_charge.log[g.start_index] < tiny
    sums = np.exp(log_sum_exp(p.probabilities.log, g.prod_rule, len(g.rules)))
    assert np.allclose(sums, 1.0, atol=1e-12)
    assert cert.supersolution and cert.residual <= 1e-10 and cert.spectral_radius < 1
    assert cert.stopping_epochs is not None
    assert np.all(np.isfinite(e.log)) and np.all(e.log >= -1e-9) and e.log[g.start_index] > 6e4
    assert np.allclose(q.probabilities.log, p.probabilities.log, rtol=1e-9, atol=1e-9)


# -- the supplied charge's certified band (IV.21, III.18(d)) and which charge a certificate is about ---------


def test_the_band_rides_with_the_frozen_charge_through_shares_recharge_and_a_face():
    """The band (`ChargeBand`) of the Diversity charge is carried wherever the frozen charge goes: another share
    vector (IV.19(a)), a re-charge `γ_D·e^h` (IV.19(b)), a closed face (IV.20(d)); each certificate is then about the
    exact supplied charge (`charge_certified == "band"`) and its bracket contains the float charge's."""
    g = G('S -> A B | "s"\nA -> "a" A | "x" | "y"\nB -> B B | "b"')
    b = base(g)
    m = np.array([1.5, 0.5, 2.0, 0.5, 0.5, 1.2, 0.8])
    moved = [b, b.with_shares(m), b.recharge(np.linspace(-1, 1, 7)), scfg.cut.price_face(b, [2, 0, 1, 1, 1, 1, 1])[0]]
    for q in moved:
        cert = q.certificate()
        assert cert.charge_certified == "band", q
        assert 0.0 <= cert.charge_error < 1e-12 and cert.row_error_factor < 1 + 1e-11
        lo, hi = cert.bracket
        assert np.all(lo.array <= q.solved_charge.array) and np.all(q.solved_charge.array <= hi.array)
        P = q.probabilities.array
        assert np.all(cert.output_lo.array <= P) and np.all(cert.output_hi.array >= P)
        assert cert.subcriticality.finite


def test_which_charge_a_certificate_is_about():
    """`Certificate.charge_certified`: "exact" at a data family or a fixed charge (the stored charge is the charge;
    `charge_error == 0`); "band" at the Diversity family; "stored" at a family that reads the solution below and
    certifies no interval of its charge (`ComponentCharge.supply_band` by default): the bracket is then the float
    charge's, and `charge_error` is None."""

    class BelowSum(scfg.ComponentCharge):
        def of_component(self, grammar, component, below):
            prods = np.flatnonzero(np.isin(grammar.prod_rule, component))
            return np.array([1.0 + np.nansum(below.solved_charge[np.flatnonzero(grammar.C[k])]) for k in prods])

    g = G('S -> A A | "s"\nA -> "a" A | "x"')
    data = g.price().certificate()
    assert data.charge_certified == "exact" and data.charge_error == 0.0 and data.row_error_factor == 1.0
    fixed = scfg.priced.price(g, np.linspace(1, 2, 4), cut=True).certificate()
    assert fixed.charge_certified == "exact" and fixed.charge_error == 0.0
    assert base(g).certificate().charge_certified == "band"
    stored = g.price(charge=BelowSum()).certificate()
    assert stored.charge_certified == "stored" and stored.charge_error is None and stored.row_error_factor is None
    assert stored.bracket is not None


def test_a_family_names_its_own_frozen_share_vector():
    """I.D4: a family that reads the solution below is solved once "at the family's own frozen share vector"
    (`ComponentCharge.frozen_shares`; equal shares unless the family names another — the Diversity family's 𝟙,
    IV.D5). A family freezing at other shares is resolved there, and a pricing at equal shares is then a fresh
    solve at that frozen charge, not the frozen solve read at the wrong shares."""

    class Skewed(DiversityCharge):
        def frozen_shares(self, grammar):
            m = np.ones(len(grammar.productions))
            m[0], m[1] = 1.5, 0.5
            return m

    g = G('A -> "a" A | "b"\n')
    fam = Skewed()
    at = fam.resolve_at(g, [1.5, 0.5])
    res = fam.resolve(g)
    assert np.allclose(res.values, at.values) and np.allclose(res.solution_shares, [1.5, 0.5])
    p = g.price(charge=fam)
    fresh = scfg.priced.price(g, scfg.charge.Resolved(res.values, True, None), cut=True)
    assert np.allclose(p.probabilities.array, fresh.probabilities.array, rtol=1e-12)
    assert np.allclose(np.asarray(D.frozen_shares(g)), 1.0)
