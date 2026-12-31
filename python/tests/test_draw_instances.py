"""The three drawers of VII.D27 / VII.48 on the drawing layer's facade, each against an independent oracle.

- The reach label (`Drawer.reach`): its draws against the reach-label law enumerated straight from
  VII.D27's rule (`reach_oracle.reach`, derivation for derivation, chi-square on 20 000+ draws); budget 0
  is the plain draw, draw for draw; the witness W-VII.48 (`S → ⟨S⟩⟨S⟩ | ⟨R₀⟩ | a`): two different odds
  against the caller's law (so the law is not a conditional of it). At budget 1 the odds are ONE
  (the law is the caller's law given that the root's production is in the reach row): the witness needs
  budget 2 — `test_the_witness_at_budget_one_is_a_conditional` asserts that.
- The windows (`Drawer.window`): the top-down fold drawer against rejection (two-sample chi-square) and
  both against the conditional law enumerated (`P(τ)/P(window)` on the accepted derivations); the cost
  `−ln P(window)` read three ways (the fold tables, CONSTRAIN's acceptance probability, the enumerated
  mass) and the rejection draws' mean against `e^{−ln P(window)}` (VII.47).
- The quota law (`Drawer.quota`, `Drawer.stratified`): the size law is `q` exactly (the class law the
  start draws from, and the start row of the door share vector's pricing on the counter skeleton), the
  class masses against enumeration, the draws' size law against `q` and the base's odds within each class
  (chi-square), the divergence `Σ q_k ln(q_k/P_𝒜(s, k))`.
- Nothing is installed (`test_draw.py`'s no-install check extended to the three).
"""

import collections
import math

import numpy as np
import pytest
from reach_oracle import base, preorder, reach, trees
from scipy.stats import chi2, chisquare
from test_draw import same, snapshot

import scfg
from grammars import branching, expression, mutual, ternary
from scfg import Grammar, NotFormed
from scfg.bases import UnitBase
from scfg.draw import Drawer, Quota, Reach, Window
from scfg.structure import HeightWindow, Law, ProductionCounter
from scfg.structure.automaton import run
from scfg.structure.constrain import Constrain, acceptance_probability, rejection_sampler

WITNESS = 'S -> S S | R | "a"\nR -> "b"'


def key(d):
    out, stack = [], [d]
    while stack:
        n = stack.pop()
        out.append(n.production.key)
        stack.extend(reversed(n.children))
    return tuple(out)


def table(priced, max_size, mass):
    """`{preorder: mass(tree)}` over every derivation of at most `max_size` nodes from the start."""
    g = priced.grammar
    return {preorder(t): mass(t) for n in range(1, max_size + 1) for t in trees(g, g.start, n)}


def chi_square_one(drawn, law, N, least=20):
    """Chi-square of `drawn` (derivations) against `law` (`{preorder: probability}`), the cells of
    expected count below `least` and the mass outside `law` pooled."""
    seen = collections.Counter(key(d) for d in drawn)
    keys = [s for s, p in law.items() if p * N >= least]
    obs = [seen[s] for s in keys]
    exp = [law[s] * N for s in keys]
    rest = N - sum(exp)
    if rest > 1e-6 * N:
        obs.append(N - sum(obs))
        exp.append(rest)
    else:
        assert sum(obs) == N
    return len(keys), chisquare(np.array(obs, float), np.array(exp, float) * (sum(obs) / sum(exp))).pvalue


def chi_square_two(a, b, least=40):
    A0, B0 = collections.Counter(map(key, a)), collections.Counter(map(key, b))
    common = [k for k in set(A0) | set(B0) if A0[k] + B0[k] >= least]
    A = np.array([A0[k] for k in common], float)
    B = np.array([B0[k] for k in common], float)
    ra, rb = len(a) - A.sum(), len(b) - B.sum()
    if ra + rb > 0:
        A, B = np.append(A, ra), np.append(B, rb)
    return len(common), float(chi2.sf(np.sum((A - B) ** 2 / (A + B)), len(A) - 1))


# -- the reach label ---------------------------------------------------------------------------------------------


REACH_CASES = [
    ("witness", lambda: Grammar.from_text(WITNESS).price(), "R", 2, 9),
    ("witness", lambda: Grammar.from_text(WITNESS).price(), "R", 3, 9),
    ("mutual", lambda: UnitBase().build(mutual()), "B", 2, 9),
    ("expression", lambda: expression().price(), "Var", 3, 9),
    ("ternary", lambda: Grammar.from_text('S -> S S S | T | "a"\nT -> "(" S ")" | "b"').price(), "T", 2, 9),
]


@pytest.mark.parametrize("name,make,target,budget,max_size", REACH_CASES)
def test_the_reach_draws_have_the_reach_label_law(name, make, target, budget, max_size):
    """20 000 draws of the reach drawer against `P^{R₀,K}` enumerated from VII.D27's rule (chi-square)."""
    p = make()
    law = table(p, max_size, lambda t: reach(p, target, budget, t))
    N = 20000
    cells, pvalue = chi_square_one(Drawer(p).reach(target, budget).draws(N, seed=11), law, N)
    assert cells >= 8, cells
    assert pvalue > 1e-4, pvalue


def test_the_reach_label_at_budget_zero_is_the_plain_draw():
    for p, target in ((Grammar.from_text(WITNESS).price(), "R"), (expression().price(), "Var")):
        d = Drawer(p).reach(target, 0)
        assert d.kind == "reach"
        assert d.draws(60, seed=9) == p.sample(60, seed=9)
        for t in trees(p.grammar, p.grammar.start, 5):
            assert reach(p, target, 0, t) == pytest.approx(base(p, t), rel=1e-14)
    # the start as the target: done from the root, the plain draw at every budget
    q = Grammar.from_text(WITNESS).price()
    assert Drawer(q).reach("S", 4).draws(40, seed=2) == q.sample(40, seed=2)


def test_the_witness_has_two_different_odds_against_the_callers_law():
    """W-VII.48 at budget 2: `S → R → b` has odds `c = 1/(1 − P(a))` against `P`; the derivation `S → S S` whose
    two children are both `S → R → b` has odds `c²` (either child may be the pending one). `c ≠ c²` at every pricing,
    since `0 < P(a) < 1`, so `P^{R₀,2}` is not `P` given any event (on which the odds would be one constant). A third
    value: with `S → S S` over `S → R → b` and `S → a` at the left and `S → a` at the right the odds are `c²/2` (the
    pending child must be the left one, half the time), which is `c` at `P(a) = 1/2`."""
    p = Grammar.from_text(WITNESS).price()
    Pa = float(p.probabilities[("S", 2)])
    c = 1 / (1 - Pa)
    odds = {}
    for n in range(1, 8):
        for t in trees(p.grammar, "S", n):
            r = reach(p, "R", 2, t)
            if r > 0:
                odds[preorder(t)] = r / base(p, t)
    tau1 = (("S", 1), ("R", 0))
    tau2 = (("S", 0), ("S", 1), ("R", 0), ("S", 1), ("R", 0))
    tau3 = (("S", 0), ("S", 0), ("S", 1), ("R", 0), ("S", 2), ("S", 2))
    assert odds[tau1] == pytest.approx(c, rel=1e-12)
    assert odds[tau2] == pytest.approx(c * c, rel=1e-12)
    assert odds[tau3] == pytest.approx(c * c / 2, rel=1e-12)
    assert c * c - c > 1e-3
    assert len({round(v, 9) for v in odds.values()}) >= 2
    # the drawer's empirical odds of the two (40 000 draws) agree with the enumerated ones
    N = 40000
    seen = collections.Counter(map(key, Drawer(p).reach("R", 2).draws(N, seed=5)))
    P1 = base(p, next(t for t in trees(p.grammar, "S", 2) if preorder(t) == tau1))
    assert seen[tau1] / N == pytest.approx(c * P1, abs=4 * math.sqrt(c * P1 / N))


def test_the_witness_at_budget_one_is_a_conditional():
    """VII.48(a) names budget 1 for the witness; there the reach row is read at the root only and every child is
    `done`, so `P^{R₀,1}` is `P` given that the root's production is in the reach row: ONE odds `1/(1 − P(a))`
    on its support. The witness needs budget 2 (above). Asserted so the difference from VII.48(a) stays visible."""
    p = Grammar.from_text(WITNESS).price()
    c = 1 / (1 - float(p.probabilities[("S", 2)]))
    for n in range(1, 8):
        for t in trees(p.grammar, "S", n):
            r = reach(p, "R", 1, t)
            assert r == pytest.approx(0.0 if preorder(t) == (("S", 2),) else c * base(p, t), rel=1e-12, abs=1e-300)


def test_the_reach_label_raises_the_occurrence_probability():
    """VII.48(a): when the target is reachable within the budget along the reach rows, the probability that it occurs
    is at least `P`'s (here read on the draws: 20 000 each, four standard errors)."""
    for p, target, budget in ((Grammar.from_text(WITNESS).price(), "R", 2), (expression().price(), "Var", 3),
                              (UnitBase().build(mutual()), "B", 1)):
        N = 20000
        def occurs(ds):
            return np.mean([any(n.rule == target for n in d.nodes()) for d in ds])
        a, b = occurs(Drawer(p).reach(target, budget).draws(N, seed=3)), occurs(p.sample(N, seed=4))
        assert a >= b - 4 * math.sqrt(0.25 / N)


def test_the_reach_drawer_refuses_and_its_door_share_vector_is_a_theorem():
    p = Grammar.from_text(WITNESS).price()
    with pytest.raises(scfg.UnknownName):
        Drawer(p).reach("Q", 1)
    with pytest.raises(scfg.WrongType):
        Drawer(p).reach(3, 1)
    with pytest.raises(scfg.InvalidArgument):
        Drawer(p).reach("R", -1)
    d = Drawer(p, Reach("R", 2))
    assert d.law.target == "R" and d.law.budget == 2 and d.law.pricing is p
    with pytest.raises(NotFormed, match=r"VII\.48\(a\)"):
        d._door_share_vector()
    with pytest.raises(NotFormed):
        d.oracle()


# -- the windows ---------------------------------------------------------------------------------------------------


WINDOW_CASES = [
    ("count", branching, dict(production=("S", 0)), 2, 4, 13),
    ("count", expression, dict(production=("Term", 0)), 1, 2, 11),
    ("height", ternary, {}, 2, 3, 13),
    ("height", mutual, {}, 3, 5, 11),
]


@pytest.mark.parametrize("kind,make,extra,a,b,max_size", WINDOW_CASES)
def test_the_window_drawn_top_down_is_the_rejection_law(kind, make, extra, a, b, max_size):
    """Top-down against rejection (two-sample chi-square, 20 000 each); each against `P(τ)/P(window)` on the
    accepted derivations enumerated (chi-square); every draw lies in the window."""
    p = UnitBase().build(make())
    top = Drawer(p).window(kind, a, b, method="topdown", **extra)
    rej = Drawer(p).window(kind, a, b, method="rejection", **extra)
    N = 20000
    x, y = top.draws(N, seed=21), rej.draws(N, seed=22)
    A = top.automaton
    assert all(A.accepts(run(A, d)) for d in x[:2000]) and all(A.accepts(run(A, d)) for d in y[:2000])
    cells, pvalue = chi_square_two(x, y)
    assert cells >= 5 and pvalue > 1e-4, (cells, pvalue)
    P_A = top.law.acceptance_probability()
    g = p.grammar
    law = {preorder(t): base(p, t) / P_A for n in range(1, max_size + 1) for t in trees(g, g.start, n)
           if A.accepts(_state(A, g, t))}
    cells, pvalue = chi_square_one(x, law, N)
    assert cells >= 5 and pvalue > 1e-4, (cells, pvalue)


def _state(A, g, t):
    k, kids = t
    return A.step(g.rule(k[0])[k[1]], tuple(_state(A, g, c) for c in kids))


@pytest.mark.parametrize("kind,make,extra,a,b,max_size", WINDOW_CASES)
def test_the_window_cost_is_minus_log_its_probability(kind, make, extra, a, b, max_size):
    """`−ln P(window)` (VII.47, VII.48(b)): the fold tables' acceptance = CONSTRAIN's = the enumerated mass (the
    count window's derivations beyond `max_size` are unread, so its enumerated mass is a lower bound; the height
    window's is exact); `law.divergence()` is its minus
    log, and rejection's mean number of base draws is `e^{divergence}`."""
    p = UnitBase().build(make())
    d = Drawer(p).window(kind, a, b, **extra)
    P_A = d.fold.acceptance()
    assert pytest.approx(acceptance_probability(p, d.automaton), rel=1e-10) == P_A
    assert d.law.acceptance_probability() == pytest.approx(P_A, rel=1e-10)
    assert d.law.divergence() == pytest.approx(-math.log(P_A), rel=1e-10)
    g = p.grammar
    enumerated = sum(base(p, t) for n in range(1, max_size + 1) for t in trees(g, g.start, n)
                     if d.automaton.accepts(_state(d.automaton, g, t)))
    assert enumerated <= P_A * (1 + 1e-12)
    if kind == "height":  # every derivation of height ≤ b has at most (branching)^b nodes: exact when enumerated
        assert enumerated == pytest.approx(P_A, rel=1e-3)
    one = rejection_sampler(p, d.automaton, seed=31)
    counts = np.array([one().draws for _ in range(4000)])
    expected = math.exp(d.law.divergence())
    assert counts.mean() == pytest.approx(expected, abs=5 * math.sqrt((expected ** 2 - expected) / len(counts)) + 1e-9)


def test_the_window_door_share_vector_is_constrains_law_and_the_automata():
    p = UnitBase().build(branching())
    d = Drawer(p, Window("count", 1, 2, production=("S", 0)))
    assert d.kind == "window" and isinstance(d.automaton, ProductionCounter) and d.automaton.cap == 3
    law = Constrain(d.automaton).apply(p, Law()).priced
    np.testing.assert_allclose(d._door_share_vector().array, law.shares.array, rtol=1e-12)
    h = Drawer(p).window("height", 2, 4)
    assert isinstance(h.automaton, HeightWindow)
    assert Drawer(p).window("height", 2, 4, method="rejection").draws(20, seed=3) == tuple(
        r.derivation for r in (lambda one: [one() for _ in range(20)])(rejection_sampler(p, h.automaton, seed=3)))
    # the automata read what they say
    t = Grammar.from_text('S -> S S | "a"').price().sample(1, seed=4)[0]
    occurrences = sum(1 for n in t.nodes() if n.production.key == ("S", 0))
    assert run(ProductionCounter(("S", 0), 50, 0, 50), t) == min(50, occurrences)
    for bad in (dict(kind="width"), dict(kind="count"), dict(kind="height", production=("S", 0)),
                dict(kind="height", cap=3), dict(kind="height", method="exact")):
        with pytest.raises(scfg.InvalidArgument):
            Window(**{**dict(lo=1, hi=2), **bad})
    with pytest.raises(scfg.InvalidArgument):
        ProductionCounter(("S", 0), 2, 1, 3)
    with pytest.raises(scfg.InvalidArgument):
        HeightWindow(0, 2)
    with pytest.raises(scfg.Refused):  # VII.48(b): a window no derivation meets is refused
        Drawer(Grammar.from_text('S -> "a" | "b"').price()).window("height", 2, 3)


# -- the quota law -------------------------------------------------------------------------------------------------


QUOTAS = [(expression, [0.0, 0.0, 0.3, 0.0, 0.3, 0.4]), (mutual, [0.3, 0.2, 0.0, 0.25, 0.25]),
          (branching, [0.25, 0.0, 0.25, 0.0, 0.25, 0.0, 0.25])]


@pytest.mark.parametrize("make,q", QUOTAS)
def test_the_quota_law_has_size_law_q_exactly(make, q):
    """The size law is `q`: exactly, as the class law the start draws from and as the start row of the door share
    vector's pricing on the counter skeleton (the chart identity); the base's class masses below the frontier
    against enumeration; the divergence `Σ q_k ln(q_k/P_𝒜(s, k))`."""
    p = UnitBase().build(make())
    d = Drawer(p).quota(q)
    assert d.kind == "quota"
    np.testing.assert_allclose(d.law.class_law[np.isin(d.law.classes.sizes, np.flatnonzero(np.array(q)) + 1)],
                               [x for x in q if x > 0], rtol=1e-12)
    priced, product = d.oracle()
    start = priced.grammar.rule(priced.grammar.start)
    out = {product.start_state[r.key]: float(priced.probabilities[r.key]) for r in start}
    assert out == pytest.approx({k + 1: x for k, x in enumerate(q) if x > 0}, rel=1e-9)
    g = p.grammar
    J = len(q)
    s = g.start_index
    for k in range(1, J):
        mass = sum(base(p, t) for t in trees(g, g.start, k))
        tabled = math.exp(d.tables.log_mass[s, k]) if np.isfinite(d.tables.log_mass[s, k]) else 0.0
        assert tabled == pytest.approx(mass, rel=1e-10, abs=1e-300)
    pk = np.exp(d.tables.log_mass[s, 1:J + 1])
    qa = np.array(q)
    live = qa > 0
    assert d.law.relative_entropy == pytest.approx(float(np.sum(qa[live] * np.log(qa[live] / pk[live]))), rel=1e-9)


@pytest.mark.parametrize("make,q", QUOTAS)
def test_the_quota_draws_keep_q_and_the_bases_odds_within_each_class(make, q):
    """20 000 draws (a quota draw): the size classes against `q` (chi-square) and, within each class below the
    frontier, the derivations against the base's odds `P(τ)/P_𝒜(s, k)` (chi-square per class)."""
    p = UnitBase().build(make())
    N = 20000
    drawn = Drawer(p).stratified(N, q, seed=17)
    J = len(q)
    classes = collections.Counter(min(t.size, J) for t in drawn)
    live = [k for k in range(1, J + 1) if q[k - 1] > 0]
    assert set(classes) <= set(live)
    assert chisquare([classes[k] for k in live], [q[k - 1] * N for k in live]).pvalue > 1e-4
    g = p.grammar
    tested = 0
    for k in live:
        if k == J:
            continue
        ts = trees(g, g.start, k)
        if len(ts) < 2:
            continue
        mass = np.array([base(p, t) for t in ts])
        seen = collections.Counter(key(t) for t in drawn if t.size == k)
        obs = np.array([seen[preorder(t)] for t in ts], float)
        exp = mass / mass.sum() * obs.sum()
        keep = exp >= 10
        if keep.sum() < 2:
            continue
        o, e = np.append(obs[keep], obs[~keep].sum()), np.append(exp[keep], exp[~keep].sum())
        o, e = (o, e) if e[-1] > 0 else (o[:-1], e[:-1])
        assert chisquare(o, e).pvalue > 1e-4
        tested += 1
    assert tested >= 1


def test_the_quota_drawer_refuses_and_reads_its_quotas():
    p = UnitBase().build(branching())  # sizes 1, 3, 5, …: class 2 has no base mass
    with pytest.raises(scfg.Refused):
        Drawer(p).quota([0.5, 0.5, 0.0])
    for bad in ([0.5, 0.6], [-0.1, 1.1], [], {1: 1.0}):
        with pytest.raises(scfg.InvalidArgument):
            Drawer(p, Quota(bad))
    d = Drawer(p, Quota({1: 0.5, 3: 0.5}, frontier=3))
    assert {min(t.size, 3) for t in d.draws(200, seed=1)} == {1, 3}  # class 3 saturated: size ≥ 3
    assert isinstance(d._door_share_vector().start()[1], np.ndarray)
    assert Drawer(p).stratified(10, [0.5, 0.0, 0.5], seed=4) == Drawer(p).quota([0.5, 0.0, 0.5]).draws(10, seed=4)


# -- nothing is installed ------------------------------------------------------------------------------------------


def test_no_new_drawer_installs_anything():
    """The reach, window and quota drawers — draws, laws, door share vectors, oracles, a quota draw — leave the
    pricing's shares, output, charge and solved charges identical, entry for entry."""
    p = UnitBase().build(mutual())
    before = snapshot(p)
    r = Drawer(p).reach("B", 2)
    r.draws(200, seed=1), r.law
    for method in ("topdown", "rejection"):
        w = Drawer(p).window("count", 1, 2, production=("B", 1), method=method)
        w.draws(100, seed=2), w.law.acceptance_probability(), w.law.divergence(), w._door_share_vector(), w.oracle()
        h = Drawer(p).window("height", 2, 4, method=method)
        h.draws(100, seed=3), h._door_share_vector()
    qd = Drawer(p).quota([0.4, 0.3, 0.0, 0.3])
    qd.draws(100, seed=4), qd._door_share_vector().start(), qd.oracle(), qd.law.relative_entropy
    Drawer(p).stratified(50, [0.4, 0.3, 0.0, 0.3], seed=5)
    assert same(before, snapshot(p))
