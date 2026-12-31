"""The finite-machine weighting and the machine drawer (VII.D31, VII.56; `structure/weighting.py`, `draw.py`).

Every instance of VII.56(c) is checked against the drawer that already draws its law: the machine's density
`ln W(τ) − ln Z` against the existing drawer's `log_density` on drawn derivations, the totals against the existing
tables (`P(A)`, `P(occurs)`, the quota's one, the reach label's one, `Z_s(x)`), the draws against the existing
drawer's draws (two-sample chi-square). Also: the product table (the masked table of an automaton, the reach rows,
the replica law of ANNOTATE at `Law()`), the run weights of the one-run machines, the root row and the total, the
trim part against the raw live part, the totals on the trim part, the refusal at `Z = 0`, the run-mass bound
(`W ≤ 1` keeps the size-weighted total below `P`'s expected size), and the window at the caller's odds given any
automaton's event (VII.52(c), (d)).
"""

import itertools
import math

import numpy as np
import pytest
from reach_oracle import base, preorder, reach, trees
from test_draw_instances import chi_square_one, chi_square_two

import scfg
from grammars import mutual
from scfg import Drawer, Grammar, InvalidArgument, Refused, WrongType
from scfg.bases import UnitBase
from scfg.derivation import assemble
from scfg.draw import log_probability, own_odds_window
from scfg.structure import (
    Coverage,
    HeightAutomaton,
    HeightWindow,
    Law,
    NodeCounter,
    ProductAutomaton,
    ProductionCounter,
    Weighting,
)
from scfg.structure.automaton import run
from scfg.structure.automaton_draw import FoldTables
from scfg.structure.constrain import acceptance_probability
from scfg.sweep.laps import ForcedLaw, Ranges

TWO = 'S -> S S | A | B | "c"\nA -> "a"\nB -> "b"'
WITNESS = 'S -> S S | R | "a"\nR -> "b"'
FORCED = 'S -> T "z" | "w" | S S\nT -> A | "t"\nA -> "a" B | "x"\nB -> "b" A | A A | "y"'
FORCED_ACYCLIC_START = 'S -> T "z" | "w"\nT -> A | "t"\nA -> "a" B | "x"\nB -> "b" A | A A | "y"'
N = 12000


def two():
    return UnitBase().build(Grammar.from_text(TWO))


def enumerated(priced, max_size):
    g = priced.grammar
    return [(assemble(g.productions, [g.production_positions[k] for k in preorder(t)]), t)
            for n in range(1, max_size + 1) for t in trees(g, g.start, n)]


def same_density(machine, other, draws, tol=1e-9):
    for d in draws:
        a, b = machine.log_density(d), other.log_density(d)
        if np.isfinite(b):
            assert a == pytest.approx(b, abs=tol), d.tree()
        else:
            assert a == -np.inf, d.tree()


# -- item 22: the weighting and its run weight (VII.D31) ---------------------------------------------------------


def test_the_constructor_checks_its_input():
    with pytest.raises(InvalidArgument):
        Weighting((), (), lambda q, p, c: 1.0)
    with pytest.raises(InvalidArgument):
        Weighting((0, 0), (1, 1), lambda q, p, c: 1.0)
    with pytest.raises(InvalidArgument):
        Weighting((0,), (1,))  # neither weight nor table
    with pytest.raises(InvalidArgument):
        Weighting((0,), (-1.0,), lambda q, p, c: 1.0)
    p = two()
    bad = Weighting((0,), (1.0,), lambda q, p, c: -1.0)
    with pytest.raises(InvalidArgument):
        bad.product(p)
    with pytest.raises(WrongType):
        Weighting.of_automaton("not an automaton")
    w = Weighting((0, 1), {1: 2.0}, lambda q, p, c: 1.0)
    assert list(w.start_weight) == [0.0, 2.0]
    d = p.sample(1, seed=3)[0]
    assert w.weight(1, d.production, tuple(0 for _ in d.children)) == 1.0


def test_an_automaton_is_the_zero_one_case():
    """VII.56 (`PricedGrammars.Book.ChapterVII.ofAutomaton_productTable_eq_maskedTable`): the product table is the transition-masked table `P(p|R)·[δ(p, c) = q]`; the run weight is
    the acceptance indicator."""
    p = two()
    a = HeightWindow(2, 3)
    w = Weighting.of_automaton(a)
    prod = w.product(p)
    g = p.grammar
    P = {pp.key: float(x) for pp, x in zip(g.productions, p.probabilities.array)}
    for R in g.rules:
        for q in a.states:
            got = {(k, c): x for k, c, x in prod.table(R, q)}
            want = {(pp.key, c): P[pp.key] for pp in g.rule(R)
                    for c in itertools.product(a.states, repeat=len(pp.refs)) if a.step(pp, c) == q}
            assert got.keys() == want.keys()
            for key in want:
                assert got[key] == pytest.approx(want[key], rel=1e-14)
    for d in p.sample(200, seed=5):
        assert w.run_weight(d) == float(a.accepts(run(a, d)))


def test_the_counters_have_one_run():
    """VII.56 (`PricedGrammars.Book.ChapterVII.ofSynchronizer_runWeight_eq_one`; a synchroniser: the counter): exactly one run of positive weight on every
    derivation, `W(τ) = f(min(|τ|, 𝒥))`; at `f ≡ 1`, `W ≡ 1`."""
    p = two()
    f = {1: 0.5, 2: 2.0, 3: 1.5, 4: 3.0}
    w = Weighting.of_counter(4, f)
    one = Weighting.of_counter(4)
    for d in p.sample(100, seed=8):
        if d.size <= 6:
            nodes = list(d.nodes())
            positive = 0
            for assign in itertools.product(w.states, repeat=len(nodes)):
                at = {id(n): s for n, s in zip(nodes, assign)}
                x = w.start_weight[w.index[assign[0]]]
                for n in nodes:
                    x *= w.weight(at[id(n)], n.production, tuple(at[id(c)] for c in n.children))
                positive += x > 0
            assert positive == 1
        assert w.run_weight(d) == pytest.approx(f[min(d.size, 4)], rel=1e-14)
        assert one.run_weight(d) == 1.0


def test_the_reach_label_is_nondeterministic():
    """VII.56 (`PricedGrammars.Book.ChapterVII.ofReach_productTable_eq_reachTable`): the product table is the reach rows (proper at every pending copy); `P(τ)·W(τ)` is the reach-label
    mass written from VII.D27 (`reach_oracle.reach`); the start's derivation `S → S S` with the target twice below has
    two runs."""
    p = Grammar.from_text(WITNESS).price()
    w = Weighting.of_reach(p, "R", 2)
    prod = w.product(p)
    for R in p.grammar.rules:
        for k in w.states:
            row = prod.table(R, k)
            if row:
                assert sum(x for _, _, x in row) == pytest.approx(1.0, abs=1e-12)
    for d, t in enumerated(p, 7):
        assert base(p, t) * w.run_weight(d) == pytest.approx(reach(p, "R", 2, t), rel=1e-10, abs=1e-300)
    d = p.grammar
    two_r = assemble(d.productions, [d.production_positions[k] for k in
                                     [("S", 0), ("S", 1), ("R", 0), ("S", 1), ("R", 0)]])
    nodes = list(two_r.nodes())
    runs = 0
    for assign in itertools.product(w.states, repeat=len(nodes)):
        at = {id(n): s for n, s in zip(nodes, assign)}
        x = w.start_weight[w.index[assign[0]]]
        for n in nodes:
            x *= w.weight(at[id(n)], n.production, tuple(at[id(c)] for c in n.children))
        runs += x > 0
    assert runs == 2


# -- item 23: the product (VII.56(a), (b)) --------------------------------------------------------------------------


def test_the_root_row_and_the_total():
    """VII.56(a) (`PricedGrammars.Book.ChapterVII.rootedProductTable_root_eq_startLaw`): the start law `α(q)·Z_q(s)/Z`, `Z = Σ_q α(q)·Z_q(s)` within its certified bracket, and
    `Z = Σ_τ P(τ)·W(τ)` (a finite language: every derivation enumerated)."""
    g = Grammar.from_text('S -> A A | A "x" | "y"\nA -> "a" | "b" | B\nB -> "c"')
    p = g.price()
    w = Weighting((0, 1, 2), (0.3, 1.2, 0.0), lambda q, prod, c: (1 + q) * (1 + sum(c)) / (2 + prod.index))
    prod = w.product(p)
    Zq = np.array([prod.copy_total("S", q) for q in w.states])
    Z = float(np.dot(w.start_weight, Zq))
    assert prod.total == pytest.approx(Z, rel=1e-13)
    assert prod.log_total_bracket[0] <= prod.log_total <= prod.log_total_bracket[1]
    assert prod.start_law == pytest.approx(w.start_weight * Zq / Z, rel=1e-13)
    full = sum(base(p, t) * w.run_weight(d) for d, t in enumerated(p, 7))  # the largest has five nodes
    assert prod.total == pytest.approx(full, rel=1e-12)


@pytest.mark.parametrize("make", [
    lambda p: Weighting.of_automaton(HeightWindow(2, 3)),
    lambda p: Weighting.of_coverage(("A", "B")),
    lambda p: Weighting.of_reach(p, "A", 3),
    lambda p: Weighting.of_counter(3, [1.0, 0.0, 2.0]),
    lambda p: Weighting.of_mixture(ProductionCounter(("S", 1), 2, 0, 2), [0.0, 1.0, 3.0]),
])
def test_the_trim_part(make):
    """VII.56(a), (b) (`PricedGrammars.Book.ChapterVII.finiteMachineWeighting_trim_theory`, `PricedGrammars.Book.ChapterVII.trimPart_treeTotal_ne_zero_ne_top_of_mem_reachSet`): the trim part is the raw live part exactly when `Z < ∞` and every copy the
    raw table reaches has a nonzero total; every copy of the trim part has a positive finite total, inside its
    certified bracket; the named rows are proper at every trim copy."""
    p = two()
    prod = make(p).product(p)
    assert prod.trim_is_live() == prod.live_part_agrees()
    for R, q in prod.trim:
        z = prod.copy_total(R, q)
        assert 0 < z < math.inf
        i, j = p.grammar.rule_index(R), prod.weighting.index[q]
        assert prod.log_totals_lower[i, j] <= prod.log_totals[i, j] <= prod.log_totals_upper[i, j]
        assert sum(x for _, _, x in prod.named_rows(R, q)) == pytest.approx(1.0, abs=1e-12)
    assert set(prod.trim) <= set(prod.raw_live)


def test_an_unproductive_copy_makes_the_raw_part_not_trim():
    """VII.56(a) (`PricedGrammars.Book.ChapterVII.finiteMachineWeighting_trim_theory`): the height window reaches `(A, 2)` through `S → A` at height 3, and `A → a` has height one: a
    copy of zero total in the raw live part."""
    p = two()
    prod = Weighting.of_automaton(HeightWindow(2, 3)).product(p)
    assert ("A", 2) in prod.raw_live and ("A", 2) not in prod.trim
    assert not prod.trim_is_live() and not prod.live_part_agrees()
    assert any(prod.copy_total(R, q) == 0.0 for R, q in prod.raw_live)


def test_zero_total_is_the_refusal():
    """VII.56(b), (c) (`PricedGrammars.Book.ChapterVII.finiteMachineWeighting_refusal_theory`, `PricedGrammars.Book.ChapterVII.ofAutomaton_conditional_theory`): `Z = 0` exactly when no derivation has `P(τ)·W(τ) > 0`; the drawer
    refuses, as CONSTRAIN does."""
    g = Grammar.from_text('S -> A | S A\nA -> "a"')
    p = g.price()
    a = HeightWindow(1, 1)
    prod = Weighting.of_automaton(a).product(p)
    assert prod.refused and prod.total == 0.0 and prod.trim == ()
    assert all(Weighting.of_automaton(a).run_weight(d) == 0 for d, _ in enumerated(p, 6))
    with pytest.raises(Refused, match="Z = 0"):
        Drawer(p, Weighting.of_automaton(a))
    with pytest.raises(Refused):
        scfg.structure.Constrain(a).apply(p, Law())
    with pytest.raises(Refused):
        prod.trim_grammar()
    ok = Weighting.of_automaton(HeightWindow(2, 3)).product(p)
    assert not ok.refused and ok.total > 0


def test_the_run_mass_bound():
    """VII.56(c) (`PricedGrammars.Book.ChapterVII.finiteMachineWeighting_runMass_theory`; VII.43(c)): a weighting with `W ≤ 1` has size-weighted total at most `P`'s expected size."""
    p = two()
    for w in (Weighting.of_automaton(HeightWindow(2, 4)), Weighting.of_coverage("A"), Weighting.of_counter(5),
              Weighting.of_mixture(ProductionCounter(("S", 1), 3, 1, 3), [0.0, 1.0, 0.5, 0.2])):
        assert w.product(p).size_total() <= p.expected_size() * (1 + 1e-12)
    assert Weighting.of_counter(5).product(p).size_total() == pytest.approx(p.expected_size(), rel=1e-10)


# -- item 24: the machine drawer ----------------------------------------------------------------------------------


def test_the_machine_drawer_draws_the_image():
    """VII.56(b), (c) (`PricedGrammars.Book.ChapterVII.weightingDrawLaw_singleton_eq`, `PricedGrammars.Book.ChapterVII.weightingDrawLaw_drawDensity_eq`): the machine's draws against `P·W/Z` on the enumerated derivations
    (chi-square); `log_density = ln W − ln Z`; labelled draws carry the states; the law reads the product."""
    p = Grammar.from_text(WITNESS).price()
    w = Weighting.of_reach(p, "R", 2)
    drawer = Drawer(p, w)
    assert drawer.kind == "machine" and drawer.law is drawer.machine
    law = {preorder(t): reach(p, "R", 2, t) for d, t in enumerated(p, 9)}
    drawn = drawer.draws(N, seed=56)
    cells, pvalue = chi_square_one(drawn, law, N)
    assert cells >= 5 and pvalue > 1e-4
    for d in drawn[:200]:
        assert drawer.log_density(d) == pytest.approx(w.log_run_weight(d) - math.log(drawer.law.total), abs=1e-12)
        assert drawer.density(d) == pytest.approx(math.exp(drawer.machine.log_image_mass(d) - log_probability(p, d)))
    for d, labels in drawer.draws(50, seed=3, labelled=True):
        assert len(labels) == d.size and set(labels) <= set(w.states)
    assert repr(drawer).startswith("<Drawer machine")
    assert Drawer(p).machine(w).kind == "machine"


INSTANCES = [
    # name, priced, the weighting, the existing drawer
    ("constrain", two, lambda p: Weighting.of_automaton(HeightWindow(2, 4)), lambda p: Drawer(p, HeightWindow(2, 4))),
    ("coverage", two, lambda p: Weighting.of_coverage("A"), lambda p: Drawer(p).coverage("A")),
    ("coverage-set", two, lambda p: Weighting.of_coverage(("A", "B")), lambda p: Drawer(p).coverage(("A", "B"))),
    ("counter-factor", two, lambda p: Weighting.of_counter(5, {1: 1, 2: 2, 3: 0.5, 4: 1, 5: 3}),
     lambda p: Drawer(p).mixture(NodeCounter(5), {1: 1, 2: 2, 3: 0.5, 4: 1, 5: 3})),
    ("quota", two, lambda p: Weighting.of_quota(p, [0.4, 0.3, 0.0, 0.3]), lambda p: Drawer(p).quota([0.4, 0.3, 0.0, 0.3])),
    ("mixture", two, lambda p: Weighting.of_mixture(ProductionCounter(("S", 1), 3, 1, 3), [0, 1, 2, 3]),
     lambda p: Drawer(p).mixture(ProductionCounter(("S", 1), 3, 1, 3), [0, 1, 2, 3])),
    ("window", two, lambda p: Weighting.of_window(8, 3, 6, x=0.9), lambda p: own_odds_window(p, 3, 6, 8, x=0.9)),
    ("reach", two, lambda p: Weighting.of_reach(p, "A", 2), lambda p: Drawer(p).reach("A", 2)),
    ("forced", lambda: UnitBase().build(mutual()), lambda p: Weighting.of_forced(ForcedLaw(p, Ranges((1,), (2,)))),
     lambda p: Drawer(p, ForcedLaw(p, Ranges((1,), (2,))))),
    ("forced-two", lambda: UnitBase().build(Grammar.from_text(FORCED)),
     lambda p: Weighting.of_forced(ForcedLaw(p, Ranges((1, 0), (3, 2)))),
     lambda p: Drawer(p, ForcedLaw(p, Ranges((1, 0), (3, 2))))),
    ("forced-switch", lambda: UnitBase().build(Grammar.from_text(FORCED_ACYCLIC_START)),
     lambda p: Weighting.of_forced(ForcedLaw(p, Ranges((1,), (3,)), True)),
     lambda p: Drawer(p, ForcedLaw(p, Ranges((1,), (3,)), True))),
]


@pytest.mark.parametrize("name,make,weighting,existing", INSTANCES, ids=[c[0] for c in INSTANCES])
def test_each_instance_reproduces_the_existing_draw(name, make, weighting, existing):
    """VII.56(c): the machine's density is the existing drawer's on 300 derivations of `P`; the image's total is the
    existing normaliser; the draws of the two drawers agree (two-sample chi-square)."""
    p = make()
    w = weighting(p)
    assert w.offered
    machine, other = Drawer(p, w), existing(p)
    same_density(machine, other, p.sample(300, seed=17))
    total = machine.law.total
    if name in ("constrain", "coverage", "coverage-set"):
        assert total == pytest.approx(acceptance_probability(p, other.automaton), rel=1e-10)
    elif name in ("quota", "reach") or name.startswith("forced"):
        assert total == pytest.approx(1.0, abs=1e-12)
    elif name in ("counter-factor", "mixture"):
        assert total == pytest.approx(math.exp(other.law.log_normaliser()), rel=1e-10)
    x, y = machine.draws(6000, seed=1), other.draws(6000, seed=2)
    cells, pvalue = chi_square_two(x, y)
    assert cells >= 3 and pvalue > 1e-4, (cells, pvalue)


def test_the_start_laws_are_the_existing_ones():
    """VII.56(c): PricedGrammars.Book.ChapterVII.ofAutomaton_conditional_theory (VII.46(c)'s start law), PricedGrammars.Book.ChapterVII.finiteMachineWeighting_quota_theory (the size law is q), PricedGrammars.Book.ChapterVII.finiteMachineWeighting_mixture_theory (the
    regular mixture's start law), PricedGrammars.Book.ChapterVII.finiteMachineWeighting_nodeCounterAt_theory (`Z = Σ_k f(k)·P_𝒜(s, k)`)."""
    p = two()
    a = HeightWindow(2, 4)
    assert Weighting.of_automaton(a).product(p).start_law == pytest.approx(FoldTables(p, a).start_law(), abs=1e-12)
    q = [0.4, 0.3, 0.0, 0.3]
    assert Weighting.of_quota(p, q).product(p).start_law == pytest.approx(q, abs=1e-12)
    pc = ProductionCounter(("S", 1), 3, 1, 3)
    m = Drawer(p).mixture(pc, [0, 1, 2, 3])
    assert Weighting.of_mixture(pc, [0, 1, 2, 3]).product(p).start_law == pytest.approx(
        [m.law.start_law()[s] for s in pc.states], abs=1e-12)
    f = np.array([1.0, 2.0, 0.5, 1.0, 3.0])
    mass = FoldTables(p, NodeCounter(5)).beta[p.grammar.start_index]
    assert Weighting.of_counter(5, f).product(p).total == pytest.approx(float(f @ mass), rel=1e-12)
    with pytest.raises(Refused):
        Weighting.of_quota(Grammar.from_text('S -> "a" | "b" S S').price(), [0.0, 0.5, 0.5])  # no size two


def test_the_saturated_counter_and_the_annotation_give_back_P():
    """VII.56(c) (`PricedGrammars.Book.ChapterVII.finiteMachineWeighting_nodeCounter_theory`, `PricedGrammars.Book.ChapterVII.finiteMachineWeighting_annotation_theory`): `W ≡ 1`, `Z = 1`, the image `P` (density zero); the annotation's
    product table is ANNOTATE's replica law at `Law()`, `P(p|R)/n_p`."""
    p = UnitBase().build(Grammar.from_text(FORCED))
    ds = p.sample(200, seed=4)
    for w in (Weighting.of_counter(4), Weighting.of_annotation(p.grammar, {"A": 2, "B": ["u", "v", "w"]})):
        drawer = Drawer(p, w)
        assert drawer.law.total == pytest.approx(1.0, abs=1e-12)
        assert all(abs(drawer.log_density(d)) < 1e-12 for d in ds)
    w = Weighting.of_annotation(p.grammar, {"A": 2, "B": ["u", "v", "w"]})
    prod = w.product(p)
    ann = p.annotate({"A": 2, "B": ["u", "v", "w"]}, shares=Law()).priced
    name = {("A", 1): "A_1", ("A", 2): "A_2", ("B", "u"): "B_u", ("B", "v"): "B_v", ("B", "w"): "B_w"}
    for (R, j) in [("B", "u"), ("A", 2)]:
        got = sorted(x for _, _, x in prod.table(R, (R, j)))
        want = sorted(float(ann.probabilities[pp.key]) for pp in ann.grammar.rule(name[(R, j)]))
        assert got == pytest.approx(want, rel=1e-10)


def test_the_decoration_labels_alone_have_run_weight_one():
    """VII.56(c) (`PricedGrammars.Book.ChapterVII.finiteMachineWeighting_forced_theory`): the decoration labels without the kept sets have run weight one on every derivation."""
    for text, ranges, switch in [(FORCED, ((1, 0), (3, 2)), False), (FORCED_ACYCLIC_START, ((1,), (3,)), True)]:
        p = UnitBase().build(Grammar.from_text(text))
        w = Weighting.of_forced(ForcedLaw(p, Ranges(*ranges), switch), labels_only=True)
        for d in p.sample(150, seed=6):
            assert w.run_weight(d) == pytest.approx(1.0, abs=1e-12)


def test_the_size_tilt():
    """VII.56(c) (`PricedGrammars.Book.ChapterVII.finiteMachineWeighting_sizeTilt_theory`): `W = x^{|τ|}`; below the radius the image is the tilt's law (`moves.size_tilt`), beyond it
    refused."""
    from scfg.moves.laws import size_tilt

    p = two()
    w = Weighting.size_tilt(1.1)
    tilted = size_tilt(p, 1.1)
    drawer = Drawer(p, w)
    for d in p.sample(200, seed=9):
        assert w.run_weight(d) == pytest.approx(1.1 ** d.size, rel=1e-12)
        assert drawer.log_density(d) == pytest.approx(log_probability(tilted, d) - log_probability(p, d), abs=1e-9)
    with pytest.raises(Refused):
        Drawer(p, Weighting.size_tilt(10.0))
    with pytest.raises(InvalidArgument):
        Weighting.size_tilt(0.0)


# -- item 27: a window at the caller's odds given any automaton's event (VII.52(c), (d)) ----------------------------


def test_a_window_given_an_event():
    """VII.52(c) (`PricedGrammars.Book.ChapterVII.regularMixture_prod_windowedNodeCounter_theory`): the law ∝ the caller's table on the derivations of size in `[a, b]` that the automaton accepts, exactly
    (every such derivation enumerated), by the machine of the event's product with the node counter; the caller's
    entry hands back draws only. VII.52(d) (`PricedGrammars.Book.ChapterVII.regularMixture_prod_windowedNodeCounter_run`): the draws' mean size converges to the law's (five standard errors)
    and the empirical law matches (chi-square)."""
    g = Grammar.from_text(TWO)
    table = {"S": [0.3, 0.3, 0.2, 0.2], "A": [1.0], "B": [1.0]}  # a caller's table (critical-free: mean 0.6)
    event = HeightAutomaton(3)  # any automaton (not a fold automaton)
    a, b = 2, 6
    rows, rep = g.recast(table)
    p = g.import_probabilities(rows)
    drawer = own_odds_window(p, a, b, x=rep.x, event=event)
    assert drawer.kind == "machine"
    omega = {("S", 0): 0.3, ("S", 1): 0.3, ("S", 2): 0.2, ("S", 3): 0.2, ("A", 0): 1.0, ("B", 0): 1.0}
    kept = [(d, t) for d, t in enumerated(p, b) if d.size >= a and event.accepts(run(event, d))]
    weights = {preorder(t): math.prod(omega[k] for k in preorder(t)) for d, t in kept}
    total = sum(weights.values())
    for d, t in kept:
        assert math.exp(drawer.machine.log_image_mass(d)) == pytest.approx(weights[preorder(t)] / total, rel=1e-9)
    law = {k: v / total for k, v in weights.items()}
    hidden = Drawer.window_own_odds(g, table, a, b, event=event)
    assert hidden.kind == "machine"
    with pytest.raises(AttributeError):
        _ = hidden.pricing
    with pytest.raises(AttributeError):
        _ = hidden.law
    drawn = hidden.draws(N, seed=52)
    assert all(a <= d.size <= b and event.accepts(run(event, d)) for d in drawn)
    cells, pvalue = chi_square_one(drawn, law, N)
    assert cells >= 5 and pvalue > 1e-4
    mean = sum(law[k] * len(k) for k in law)
    var = sum(law[k] * (len(k) - mean) ** 2 for k in law)
    sizes = np.array([d.size for d in drawn], float)
    assert abs(sizes.mean() - mean) < 5 * math.sqrt(var / N)
    with pytest.raises(InvalidArgument):
        own_odds_window(p, a, b, x=rep.x, event=event, method="rejection")
    # without an event the machine of the plain window is the regular mixture's law
    plain = Drawer(p, Weighting.of_window(b + 1, a, b, x=rep.x))
    same_density(plain, own_odds_window(p, a, b, x=rep.x), p.sample(200, seed=2))
    # the product automaton with a fold event is also drawn: coverage given a size window
    cov = own_odds_window(p, a, b, x=rep.x, event=ProductAutomaton(Coverage("A"), Coverage("B")))
    assert all({n.rule for n in d.nodes()} >= {"A", "B"} for d in cov.draws(200, seed=4))
