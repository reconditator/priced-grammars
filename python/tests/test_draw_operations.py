"""The drawing operations of VII.D28 (VII.49–VII.51) and its readings (the complement, labelled
draws, paired draws) on the drawing layer's facade.

Oracles: `reach_oracle` (every derivation up to a size enumerated; `P(τ)` and the reach-label law written straight
from VII.D27's rule), `forced_oracle` (the forced law's decorated outcomes, summed), the class masses of the base
by enumeration, and CONSTRAIN's acceptance probability on the product automaton.
- Coverage (`Drawer.coverage`, VII.49): every draw uses the rule(s); top-down against rejection (two-sample
  chi-square) and against `P(τ)/P(occurs)` enumerated; the cost `−ln P(occurs)` three ways (the fold tables,
  CONSTRAIN, rejection's mean draws); the set form against the product of the one-rule automata; its density
  against the reach label's (one odds against two: the reach label is not this conditional, W-VII.48 at `K = 2`).
- The regular mixture (`Drawer.mixture`, VII.50): at the node counter its state masses are the stage draw's class
  masses and at `w = f` its law is the stage law (density for density on the enumerated derivations, two-sample
  chi-square); at `w = q / P_𝒜` the quota law; at `w ≡ 1` the conditional law (draw for draw); the mass formula
  `π(q) P(τ) / P_𝒜(s, q)` against enumeration (exact state masses on a height window, chi-square of the draws,
  top-down and rejection); its door share vector's pricing output has the start row `π`.
- The density reading and the importance estimate (VII.51): `Q(τ) = density(τ) P(τ)` against each oracle; from
  50 000 draws of the reach-label law, the forced law, the stage law and a conditional law, the importance estimate
  of `𝔼_P f` is within three standard errors of the enumerated value (VII.51(b)); at a conditional law `P/Q = P(A)`
  on `A` (VII.51(c)).
- The readings: the complement (rejection keeping the rejected), labelled draws, common-random-number pairs and
  antithetic pairs: marginals by chi-square, and a smaller variance of the paired statistic than of independent
  draws.
"""

import collections
import math

import numpy as np
import pytest
from forced_oracle import derivations, outcomes
from reach_oracle import base, preorder, reach, trees
from scipy.stats import chisquare
from test_draw import same, snapshot
from test_draw_instances import WITNESS, chi_square_one, chi_square_two

import scfg
from grammars import branching, expression, mutual, ternary
from scfg import Grammar
from scfg.bases import UnitBase
from scfg.derivation import assemble
from scfg.draw import Cover, Drawer, Labelled, Mixture, log_probability
from scfg.structure import HeightWindow, NodeCounter, ProductAutomaton, ProductionCounter
from scfg.structure.automaton import Complement, Coverage, run
from scfg.structure.automaton_draw import FoldTables
from scfg.structure.constrain import acceptance_probability, rejection_sampler
from scfg.sweep import Sweep
from scfg.sweep.laps import ForcedLaw, Ranges

N = 20000
TWO = 'S -> S S | A | B | "c"\nA -> "a"\nB -> "b"'  # two optional rules: P(A occurs) < 1


def derivation_of(priced, tree):
    g = priced.grammar
    return assemble(g.productions, [g.production_positions[k] for k in preorder(tree)])


def enumerated(priced, max_size):
    """`[(derivation, tree)]` for every derivation of at most `max_size` nodes from the start."""
    g = priced.grammar
    return [(derivation_of(priced, t), t) for n in range(1, max_size + 1) for t in trees(g, g.start, n)]


def uses(d, rules):
    names = {n.rule for n in d.nodes()}
    return all(r in names for r in ((rules,) if isinstance(rules, str) else rules))


# -- coverage (VII.49) ---------------------------------------------------------------------------------------------


COVER_CASES = [
    ("witness", lambda: Grammar.from_text(WITNESS).price(), "R", 9),
    ("two-exits", lambda: UnitBase().build(Grammar.from_text(TWO)), "A", 9),
    ("two-exits-set", lambda: UnitBase().build(Grammar.from_text(TWO)), ("A", "B"), 9),
    ("mutual", lambda: UnitBase().build(mutual()), "B", 9),
]


@pytest.mark.parametrize("name,make,rules,max_size", COVER_CASES)
def test_the_coverage_law_uses_the_rules_and_is_the_conditional(name, make, rules, max_size):
    """VII.49(a),(b): every draw uses the rule(s); top-down against rejection (two-sample chi-square) and against
    `P(τ) / P(occurs)` on the enumerated derivations that use them (chi-square)."""
    p = make()
    top, rej = Drawer(p).coverage(rules), Drawer(p).coverage(rules, method="rejection")
    assert top.kind == rej.kind == "coverage"
    x, y = top.draws(N, seed=41), rej.draws(N, seed=42)
    assert all(uses(d, rules) for d in x) and all(uses(d, rules) for d in y)
    cells, pvalue = chi_square_two(x, y)
    assert cells >= 5 and pvalue > 1e-4, (cells, pvalue)
    P_A = top.fold.acceptance()
    law = {preorder(t): base(p, t) / P_A for d, t in enumerated(p, max_size) if uses(d, rules)}
    cells, pvalue = chi_square_one(x, law, N)
    assert cells >= 5 and pvalue > 1e-4, (cells, pvalue)


@pytest.mark.parametrize("name,make,rules,max_size", COVER_CASES)
def test_the_coverage_cost_is_minus_log_the_occurrence_probability(name, make, rules, max_size):
    """VII.49(b): `−ln P(occurs)` from the fold tables = CONSTRAIN's acceptance on the coverage automaton = (for a set)
    CONSTRAIN's on the product of the one-rule automata; at least the enumerated mass; rejection's mean base draws
    `e^{D}` (4 000 draws, five standard errors)."""
    p = make()
    d = Drawer(p).coverage(rules)
    P_A = d.fold.acceptance()
    assert d.law.divergence() == pytest.approx(-math.log(P_A), rel=1e-10)
    assert acceptance_probability(p, Coverage(rules)) == pytest.approx(P_A, rel=1e-10)
    if not isinstance(rules, str):
        prod = ProductAutomaton(Coverage(rules[0]), Coverage(rules[1]))
        assert acceptance_probability(p, prod) == pytest.approx(P_A, rel=1e-10)
    assert sum(base(p, t) for dd, t in enumerated(p, max_size) if uses(dd, rules)) <= P_A * (1 + 1e-12)
    one = rejection_sampler(p, d.automaton, seed=43)
    counts = np.array([one().draws for _ in range(4000)])
    e = 1 / P_A
    assert counts.mean() == pytest.approx(e, abs=5 * math.sqrt((e * e - e) / len(counts)) + 1e-9)


def test_the_coverage_law_is_not_the_reach_label_law():
    """VII.49(c) on W-VII.48 at `K = 2`: under coverage the density against `P` is the one constant `1/P(R occurs)`
    on its support; under the reach label it takes the two values `c` and `c²`, `c = 1/(1 − P(a))`, there, so the
    laws differ; the reach label raises the occurrence probability (`P(R occurs)` from the enumeration bound)."""
    p = Grammar.from_text(WITNESS).price()
    cov, rl = Drawer(p).coverage("R"), Drawer(p).reach("R", 2)
    P_A = cov.fold.acceptance()
    assert P_A < 1
    cov_d, reach_d = set(), set()
    for d, t in enumerated(p, 7):
        if uses(d, "R"):
            cov_d.add(round(cov.density(d), 9))
            assert rl.density(d) == pytest.approx(reach(p, "R", 2, t) / base(p, t), rel=1e-12)
            reach_d.add(round(rl.density(d), 9))
        else:
            assert cov.density(d) == 0.0
    assert cov_d == {round(1 / P_A, 9)}
    assert len(reach_d) >= 2
    c = 1 / (1 - float(p.probabilities[("S", 2)]))
    assert round(c, 9) in reach_d and round(c * c, 9) in reach_d
    assert np.mean([uses(t, "R") for t in cov.draws(2000, seed=1)]) == 1.0


def test_the_coverage_drawer_refuses_and_reads():
    p = Grammar.from_text(WITNESS).price()
    with pytest.raises(scfg.UnknownName):
        Drawer(p).coverage("Q")
    for bad in ((), ("R", "R"), 3):
        with pytest.raises(scfg.InvalidArgument):
            Drawer(p).coverage(bad)
    with pytest.raises(scfg.InvalidArgument):
        Cover("R", method="exact")
    d = Drawer(p, Cover(("S", "R")))
    assert d.automaton.rules == ("S", "R") and d.law.automaton == d.automaton
    np.testing.assert_allclose(d._door_share_vector().array, d.oracle()[0].shares.array)


# -- the regular mixture (VII.50) ----------------------------------------------------------------------------------


@pytest.mark.parametrize("make", [mutual, expression, ternary])
def test_the_mixture_by_the_node_counter_at_f_is_the_stage_law(make):
    """VII.50(c): the state masses of the node counter's fold tables are the stage draw's class masses (same tables);
    at `w = f` (the stage member's class factor) the mixture's density is the stage law's on every enumerated
    derivation, its start law is the member's class law, and its draws match the stage drawer's (two-sample
    chi-square)."""
    sw = Sweep(make(), budget=0.3, base=UnitBase())
    st = sw.stage(sw.clock.end(2))
    stage = st.drawer
    member, tables = stage.member, stage.tables
    p, J = stage.pricing, tables.frontier
    s = p.grammar.start_index
    fold = FoldTables(p, NodeCounter(J))
    np.testing.assert_allclose(fold.beta[s], np.exp(tables.log_mass[s, 1:J + 1]), rtol=1e-8, atol=1e-300)  # the saturated class: a tail estimate
    f = dict(zip((int(k) for k in member.classes.sizes), np.exp(member.log_factor - np.max(member.log_factor))))
    mix = Drawer(p).mixture(NodeCounter(J), f)
    start = mix.law.start_law()
    for k, qk in zip(member.classes.sizes, member.class_law):
        assert start[int(k)] == pytest.approx(qk, rel=1e-8, abs=1e-15)
    for d, _ in enumerated(p, 7):
        assert mix.log_density(d) == pytest.approx(stage.log_density(d), rel=1e-9, abs=1e-9)
    cells, pvalue = chi_square_two(mix.draws(N, seed=51), stage.draws(N, seed=52))
    assert cells >= 5 and pvalue > 1e-4, (cells, pvalue)


@pytest.mark.parametrize("make,q", [(expression, [0.0, 0.0, 0.3, 0.0, 0.3, 0.4]), (mutual, [0.3, 0.2, 0.0, 0.25, 0.25])])
def test_the_mixture_at_q_over_the_class_mass_is_the_quota_law(make, q):
    """VII.50(c): at `w(k) = q_k / P_𝒜(s, k)` the mixture is the quota law (density for density; the size law `q` by
    chi-square on 20 000 draws)."""
    p = UnitBase().build(make())
    J = len(q)
    quota = Drawer(p).quota(q)
    fold = FoldTables(p, NodeCounter(J))
    beta = fold.beta[p.grammar.start_index]
    w = [q[k - 1] / beta[k - 1] if beta[k - 1] > 0 else 0.0 for k in range(1, J + 1)]
    mix = Drawer(p).mixture(NodeCounter(J), w)
    assert [mix.law.start_law()[k] for k in range(1, J + 1)] == pytest.approx(q, abs=1e-12)
    for d, _ in enumerated(p, 7):
        a, b = mix.log_density(d), quota.log_density(d)
        assert (a == b == -np.inf) or a == pytest.approx(b, rel=1e-9, abs=1e-9)
    sizes = collections.Counter(min(t.size, J) for t in mix.draws(N, seed=53))
    live = [k for k in range(1, J + 1) if q[k - 1] > 0]
    assert set(sizes) <= set(live)
    assert chisquare([sizes[k] for k in live], [q[k - 1] * N for k in live]).pvalue > 1e-4


def test_the_mixture_at_unit_weights_is_the_conditional_law():
    """VII.50(c): at `w ≡ 1` the mixture is the conditional law given acceptance: the window drawer's draws, draw for
    draw (the same tables, the same random numbers), and its density."""
    p = UnitBase().build(branching())
    A = ProductionCounter(("S", 0), 3, 1, 2)
    mix, win = Drawer(p).mixture(A, lambda q: 1.0), Drawer(p).window("count", 1, 2, production=("S", 0))
    assert mix.draws(300, seed=5) == win.draws(300, seed=5)
    for d, _ in enumerated(p, 9):
        assert mix.density(d) == pytest.approx(win.density(d), rel=1e-12)


@pytest.mark.parametrize("make,hi,w", [(branching, 3, {1: 1.0, 2: 3.0, 3: 0.5}), (mutual, 4, {2: 1.0, 3: 0.2, 4: 2.0})])
def test_the_mixture_mass_formula_against_enumeration(make, hi, w):
    """VII.50(b): mass `π(q) P(τ) / P_𝒜(s, q)` on `τ` evaluating to `q`, zero on a rejected `τ`, on the height window
    `[1, hi]` (every derivation of height `≤ hi` enumerated: the state masses exact). The tables' state masses and
    start law against the enumerated ones; the density against the formula; the draws, top-down and by rejection,
    against the formula (chi-square)."""
    p = UnitBase().build(make())
    A = HeightWindow(1, hi)
    mix = Drawer(p).mixture(A, w)
    rows = enumerated(p, 2 ** hi if make is branching else 15)
    state_mass = collections.defaultdict(float)
    for d, t in rows:
        q = run(A, d)
        if A.accepts(q):
            state_mass[q] += base(p, t)
    tabled = mix.law.state_mass()
    for q in range(1, hi + 1):
        assert tabled[q] == pytest.approx(state_mass[q], rel=1e-9, abs=1e-15)
    Z = sum(w.get(q, 0.0) * state_mass[q] for q in state_mass)
    pi = {q: w.get(q, 0.0) * state_mass[q] / Z for q in state_mass}
    start = mix.law.start_law()
    assert {q: start[q] for q in pi} == pytest.approx(pi, rel=1e-9)
    law = {}
    for d, t in rows:
        q = run(A, d)
        formula = pi[q] * base(p, t) / state_mass[q] if A.accepts(q) and pi.get(q, 0) > 0 else 0.0
        assert mix.density(d) * base(p, t) == pytest.approx(formula, rel=1e-9, abs=1e-300)
        if formula > 0:
            law[preorder(t)] = formula
    assert sum(law.values()) == pytest.approx(1.0, rel=1e-9)
    for method, seed in (("topdown", 54), ("rejection", 55)):
        cells, pvalue = chi_square_one(Drawer(p).mixture(A, w, method=method).draws(N, seed=seed), law, N)
        assert cells >= 5 and pvalue > 1e-4, (method, cells, pvalue)


def test_the_mixture_door_share_vector_prices_the_start_law():
    """VII.50(a), on request: the mixture's door share vector (CONSTRAIN's product, the start row read as `π`,
    its shares read off by the chart) prices a start row equal to `π` and the conditional rows below."""
    p = UnitBase().build(branching())
    A = HeightWindow(1, 3)
    mix = Drawer(p).mixture(A, {1: 1.0, 2: 3.0, 3: 0.5})
    priced, product = mix.oracle()
    g = priced.grammar
    pi = mix.law.start_law()
    for r in g.rule(g.start):
        assert float(priced.probabilities[r.key]) == pytest.approx(pi[product.start_state[r.key]], rel=1e-9)
    cond = Drawer(p).window("height", 1, 3).oracle()[0]
    others = [i for i, q in enumerate(g.productions) if q.rule != g.start]
    np.testing.assert_allclose(priced.probabilities.array[others], cond.probabilities.array[others], rtol=1e-9)
    assert mix._door_share_vector() is not None


def test_the_mixture_refuses():
    p = UnitBase().build(branching())
    with pytest.raises(scfg.WrongType):
        Mixture(scfg.structure.SizeWindow(1, 3), {1: 1.0})
    for bad in ({1: -1.0}, {9: 1.0}, [1.0, 2.0], {1: math.inf}):
        with pytest.raises(scfg.InvalidArgument):
            Drawer(p).mixture(HeightWindow(1, 3), bad)
    with pytest.raises(scfg.Refused):  # no accepting state of positive mass at a positive weight
        Drawer(Grammar.from_text('S -> "a" | "b"').price()).mixture(HeightWindow(1, 3), {2: 1.0})


# -- the density reading and the importance estimate (VII.51) -----------------------------------------------------


def test_the_density_reading_against_the_oracles():
    """VII.51(a): `density(τ) P(τ)` is the draw law's mass — the reach label's (enumerated from VII.D27's rule), the
    forced law's (summed decorations, `forced_oracle`), the stage law's (`q_c / p_c` with `p_c` enumerated) and the
    conditional's (`P(τ)/P(A)` on `A`); the plain drawer's density is one."""
    p = Grammar.from_text(WITNESS).price()
    r = Drawer(p).reach("R", 3)
    for d, t in enumerated(p, 8):
        assert r.density(d) * base(p, t) == pytest.approx(reach(p, "R", 3, t), rel=1e-12, abs=1e-300)
        assert Drawer(p).density(d) == 1.0
        assert log_probability(p, d) == pytest.approx(math.log(base(p, t)), rel=1e-12)
    q = UnitBase().build(branching())
    law = ForcedLaw(q, Ranges((2,), (2,)))
    lp = Drawer(q, law)
    for d, mass in derivations(law, outcomes(law, max_size=11)):
        assert lp.density(d) * math.exp(log_probability(q, d)) == pytest.approx(mass, rel=1e-9)
    quota = Drawer(q).quota([0.4, 0.0, 0.3, 0.0, 0.3])
    for k in (1, 3):
        pk = sum(base(q, t) for t in trees(q.grammar, "S", k))
        for d, _ in enumerated(q, k)[-1:]:
            assert quota.density(d) == pytest.approx(quota.on.vector()[k - 1] / pk, rel=1e-9)
    w = Drawer(q).window("height", 2, 3)
    for d, t in enumerated(q, 7):
        assert w.density(d) == pytest.approx(1 / w.fold.acceptance() if w.automaton.accepts(run(w.automaton, d))
                                             else 0.0, rel=1e-12)


def _expectation_case(name):
    """`(drawer, f, E_P f)` for the importance test: `f(τ) = |τ| · [|τ| ≤ m] · [Q(τ) > 0]` (a statistic supported on
    the law's support, VII.51(c)), `E_P f` enumerated."""
    if name == "reach":
        p = Grammar.from_text(WITNESS).price()
        d, m = Drawer(p).reach("R", 2), 7
    elif name == "forced":
        p = UnitBase().build(branching())
        d, m = Drawer(p, ForcedLaw(p, Ranges((2,), (2,)))), 9
    elif name == "stage":
        sw = Sweep(expression(), budget=0.3, base=UnitBase())
        d = sw.stage(sw.clock.end(2)).drawer
        p, m = d.pricing, 6
    elif name == "quota":
        p = UnitBase().build(mutual())
        d, m = Drawer(p).quota([0.3, 0.2, 0.0, 0.25, 0.25]), 6
    else:
        p = UnitBase().build(Grammar.from_text(TWO))
        d, m = Drawer(p).coverage(("A", "B")), 6
    exact = sum(base(p, t) * dd.size for dd, t in enumerated(p, m) if d.log_density(dd) > -np.inf)

    def f(t):
        return t.size if t.size <= m and d.log_density(t) > -np.inf else 0.0

    return d, f, exact


@pytest.mark.parametrize("name", ["reach", "forced", "stage", "quota", "conditional"])
def test_the_importance_estimate_is_unbiased(name):
    """VII.51(b): from 50 000 draws of the law, the importance estimate of `𝔼_P f` is within three standard errors of
    the enumerated value."""
    d, f, exact = _expectation_case(name)
    draws = d.draws(50000, seed=61)
    terms = np.array([f(t) for t in draws]) * d.importance_weights(draws)
    estimate = d.importance(f, draws)
    assert estimate == pytest.approx(terms.mean(), rel=1e-12)
    se = terms.std(ddof=1) / math.sqrt(len(terms))
    assert exact > 0 and se > 0
    assert abs(estimate - exact) <= 3 * se, (estimate, exact, se)


def test_the_importance_weight_at_a_conditional_is_the_event_probability():
    """VII.51(c): at a conditional law given `A` the weight `P/Q` is `P(A)` on `A`, so the importance estimate of
    `f · 1_A` is `P(A)` times the mean of `f` over the draws."""
    p = UnitBase().build(expression())
    for d in (Drawer(UnitBase().build(Grammar.from_text(TWO))).coverage("A"), Drawer(p).window("count", 1, 2, production=("Term", 0)),
              Drawer(p, scfg.structure.SizeWindow(3, 6))):
        P_A = math.exp(-d.law.divergence())
        draws = d.draws(500, seed=62)
        np.testing.assert_allclose(d.importance_weights(draws), P_A, rtol=1e-9)
        def f(t):
            return float(t.size)
        assert d.importance(f, draws) == pytest.approx(P_A * np.mean([f(t) for t in draws]), rel=1e-9)
    with pytest.raises(scfg.InvalidArgument):
        Drawer(p).importance(len, ())


# -- the readings -------------------------------------------------------------------------------------------------


def test_the_complement_keeps_the_rejected():
    """The complement: every draw is rejected by the automaton; its law is `P(τ) / (1 − P(A))` off `A` (chi-square
    against enumeration); its density reads `1 / (1 − P(A))` there."""
    p = UnitBase().build(Grammar.from_text(TWO))
    cov = Drawer(p).coverage(("A", "B"))
    comp = cov.complement()
    assert comp.kind == "rejection" and isinstance(comp.automaton, Complement)
    x = comp.draws(N, seed=71)
    assert not any(uses(t, ("A", "B")) for t in x)
    P_not = 1 - cov.fold.acceptance()
    law = {preorder(t): base(p, t) / P_not for d, t in enumerated(p, 11) if not uses(d, ("A", "B"))}
    cells, pvalue = chi_square_one(x, law, N)
    assert cells >= 5 and pvalue > 1e-4, (cells, pvalue)
    assert comp.density(x[0]) == pytest.approx(1 / P_not, rel=1e-9)
    with pytest.raises(scfg.InvalidArgument):
        Drawer(p).complement()


def test_labelled_draws_carry_the_labels_of_the_same_draw():
    """`labelled=True` returns `(derivation, labels)` with the derivation the unlabelled draw gives from the same
    random numbers; the labels read what they say (the reach label's counts along one path; the size classes; the
    automaton's states; Laps' labels one per node)."""
    p = UnitBase().build(mutual())
    sw = Sweep(mutual(), budget=0.3, base=UnitBase())
    stage = sw.stage(sw.clock.end(2)).drawer
    drawers = [Drawer(p).reach("B", 2), stage, Drawer(p).quota([0.4, 0.3, 0.0, 0.3]),
               Drawer(p).window("height", 2, 4), Drawer(p).window("height", 2, 4, method="rejection"),
               Drawer(p).coverage("B"), Drawer(p).mixture(NodeCounter(4), [1.0, 2.0, 1.0, 1.0]),
               Drawer(p, ForcedLaw(p, Ranges((1,), (2,))))]
    for d in drawers:
        plain = d.draws(40, seed=81)
        labelled = d.draws(40, seed=81, labelled=True)
        assert all(isinstance(x, Labelled) for x in labelled)
        assert tuple(x.derivation for x in labelled) == plain, d.kind
        for x in labelled:
            nodes = list(x.derivation.nodes())
            assert len(x.labels) == len(nodes)
            if d.kind in ("stage", "quota"):
                J = d.tables.frontier
                assert x.labels == tuple(min(n.size, J) for n in nodes)
            if d.kind in ("window", "coverage", "mixture"):
                assert x.labels == tuple(run(d.automaton, n) for n in nodes)
                assert d.automaton.accepts(x.labels[0])
            if d.kind == "reach":
                assert x.labels[0] == 2 and all(0 <= k <= 2 for k in x.labels)
    with pytest.raises(scfg.InvalidArgument):
        Drawer(p).draw(np.random.default_rng(0), labelled=True)


PAIR_GRAMMAR = 'S -> S S | R | "a"\nR -> "b" | "c"'


def _pairs_case():
    g = Grammar.from_text(PAIR_GRAMMAR)
    return g.price(), g.price(shares=[0.9, 1.0, 1.1, 1.2, 0.8])


def test_common_random_number_pairs_have_the_draw_laws_and_a_smaller_variance():
    """`paired(other)`: each coordinate's draws have its pricing's law (chi-square against enumeration); the paired
    difference of the size has a smaller variance than the difference of independent draws (20 000 pairs)."""
    a, b = _pairs_case()
    pairs = Drawer(a).paired(b).draws(N, seed=91)
    for k, p in ((0, a), (1, b)):
        law = {preorder(t): base(p, t) for _, t in enumerated(p, 9)}
        cells, pvalue = chi_square_one([x[k] for x in pairs], law, N)
        assert cells >= 8 and pvalue > 1e-4, (k, cells, pvalue)
    def size(t):
        return min(t.size, 60)
    paired = np.var([size(x) - size(y) for x, y in pairs])
    ind = np.var([size(x) - size(y) for x, y in zip(a.sample(N, seed=92), b.sample(N, seed=93))])
    assert paired < 0.5 * ind, (paired, ind)
    # under a conditioning: the other pricing drawn under the same conditioning
    cp = Drawer(a).coverage("R").paired(b)
    assert cp.second.kind == "coverage" and cp.second.pricing is b
    assert all(uses(x, "R") and uses(y, "R") for x, y in cp.draws(200, seed=94))


def test_antithetic_pairs_have_the_draw_law_and_a_smaller_variance_of_the_mean():
    """`antithetic()`: both coordinates have the drawer's law (chi-square against enumeration), and the mean of the
    statistic over a pair has a smaller variance than over two independent draws (20 000 pairs)."""
    p = Grammar.from_text(PAIR_GRAMMAR).price()
    pairs = Drawer(p).antithetic().draws(N, seed=95)
    law = {preorder(t): base(p, t) for _, t in enumerated(p, 9)}
    for k in (0, 1):
        cells, pvalue = chi_square_one([x[k] for x in pairs], law, N)
        assert cells >= 8 and pvalue > 1e-4, (k, cells, pvalue)
    def stat(t):
        return float(t.size == 1)
    anti = np.var([(stat(x) + stat(y)) / 2 for x, y in pairs])
    ind = np.var([(stat(x) + stat(y)) / 2 for x, y in zip(p.sample(N, seed=96), p.sample(N, seed=97))])
    assert anti < 0.8 * ind, (anti, ind)


def test_the_new_operations_install_nothing():
    """Coverage, the mixture, the density and importance readings, the complement, labelled draws and the pairs
    leave the pricing's shares, output, charge and solved charges identical, entry for entry."""
    p = UnitBase().build(mutual())
    before = snapshot(p)
    c = Drawer(p).coverage(("A", "B"))
    xs = c.draws(100, seed=1)
    c.law.divergence(), c._door_share_vector(), c.importance(lambda t: t.size, xs), c.complement().draws(20, seed=2)
    m = Drawer(p).mixture(HeightWindow(1, 4), {1: 0.5, 2: 1.0, 3: 2.0, 4: 1.0})
    m.draws(50, seed=3), m.draws(20, seed=3, labelled=True), m.oracle(), m.law.start_law()
    Drawer(p).reach("B", 2).importance(lambda t: t.size, Drawer(p).reach("B", 2).draws(50, seed=4))
    Drawer(p).paired(UnitBase().build(mutual())).draws(20, seed=5), Drawer(p).antithetic().draws(20, seed=6)
    assert same(before, snapshot(p))
