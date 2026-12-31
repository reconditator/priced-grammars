"""The drawing layer's facade (`scfg/draw.py`) and the two oracle tests of its laws.

Oracles (independent of the drawers they check):
- Laps: `forced_oracle.outcomes`, the brute-force enumeration of every decorated outcome of the generator read
  off the skeleton's tables, summed per derivation — the FULL derivation law of the forced law, against which
  the generator's draws are tested by chi-square (cells of expected count at least 20, the rest pooled);
- the ramp's stage draw: the materialised counter skeleton priced at the door share vector (`Stage.oracle`),
  drawn by the plain drawer (`sample.py`, an independent walk of an explicit skeleton) and forgotten back
  (`product.forget`); the two samples of derivations are compared by a two-sample chi-square on a non-flat base.
The facade: each drawer draws exactly what the drawer it wraps draws; nothing a drawer does installs anything
(the pricing's shares, output and charge are identical, entry for entry, before and after a run); the stage
draw never builds its class charges unless the door share vector is asked for (the cost guard of the top-down draw); the
door share vector read by the drawer's INTERNAL reader (not on the public surface) and checked against the
oracle (the stage's start row; rejection's against CONSTRAIN's `Law()`); for Laps the reader raises
`NotFormed` naming V.37(a)'s Lean theorem (`PricedGrammars.Book.ChapterV.chart_installedShares_eq_maskedRows_unique`).
"""

import collections

import numpy as np
import pytest
from forced_oracle import outcomes
from scipy.stats import chi2, chisquare

import scfg
from grammars import branching, expression, mutual, ternary
from scfg import Grammar, NotFormed
from scfg.bases import UnitBase
from scfg.draw import Drawer, _StageDoorShares, count_generator, pricing_rows
from scfg.structure import Law, SizeWindow
from scfg.structure.constrain import Constrain, acceptance_probability, rejection_sampler
from scfg.sweep import Sweep
from scfg.sweep.laps import ForcedLaw, Laps, Ranges
from scfg.sweep.topdown import ClassTables


def preorder(d):
    """A derivation as its preorder tuple of production positions (one key per derivation)."""
    out, stack = [], [d]
    while stack:
        n = stack.pop()
        out.append(n.production.key)
        stack.extend(reversed(n.children))
    return tuple(out)


def snapshot(p):
    return (p.shares.log.copy(), p.probabilities.log.copy(), np.asarray(p.charge.array).copy(),
            p.solved_charge.log.copy() if hasattr(p.solved_charge, "log") else np.asarray(p.solved_charge.array).copy())


def same(a, b):
    return all(np.array_equal(x, y) for x, y in zip(a, b))


# -- the two oracle tests ----------------------------------------------------------------------------------------


@pytest.mark.parametrize("make,L,W", [(branching, 2, 2), (mutual, 1, 3)])
def test_the_laps_draws_have_the_forced_law_derivation_for_derivation(make, L, W):
    """The full derivation law of the forced law's draws equals the enumerated sum over decorations (chi-square)."""
    q = UnitBase().build(make())
    k = sum(1 for c in q.grammar.condensation if c.cyclic)
    law = ForcedLaw(q, Ranges((L,) * k, (W,) * k))
    table = outcomes(law, max_size=11)
    N = 40000
    pos = law.sk.position
    drawn = Drawer(q, law).draws(N, seed=3)
    seen = collections.Counter(tuple(pos[x] for x in preorder(d)) for d in drawn)
    keys = [s for s, p in table.items() if p * N >= 20]
    assert len(keys) >= 10
    obs = np.array([seen[s] for s in keys] + [N - sum(seen[s] for s in keys)], float)
    exp = np.array([table[s] * N for s in keys] + [N * (1 - sum(table[s] for s in keys))], float)
    assert chisquare(obs, exp).pvalue > 1e-4


@pytest.mark.parametrize("make", [mutual, expression, ternary])
def test_the_stage_draw_has_the_oracles_law_forgotten(make):
    """The top-down stage draw against the materialised counter skeleton's own draws, forgotten back to the caller's
    grammar, on the unit base (not uniform within a size): a two-sample chi-square over the derivations."""
    sw = Sweep(make(), budget=0.3, base=UnitBase())
    st = sw.stage(sw.clock.end(2))
    priced, product = st.oracle()
    N = 20000
    rng = np.random.default_rng(1)
    a = collections.Counter(preorder(st.draw(rng)) for _ in range(N))
    b = collections.Counter(preorder(product.forget(d)) for d in priced.sample(N, seed=np.random.default_rng(2)))
    common = [k for k in set(a) | set(b) if a[k] + b[k] >= 40]
    assert len(common) >= 5
    A = np.array([a[k] for k in common], float)
    B = np.array([b[k] for k in common], float)
    rest_a, rest_b = N - A.sum(), N - B.sum()
    if rest_a + rest_b > 0:
        A, B = np.append(A, rest_a), np.append(B, rest_b)
    stat = float(np.sum((A - B) ** 2 / (A + B)))
    assert chi2.sf(stat, len(A) - 1) > 1e-4


# -- nothing is installed -------------------------------------------------------------------------------------


def test_no_drawer_installs_anything():
    """Every drawer (the reach label, the windows and the quota law of VII.D27 included), its law, its door share
    vector and its oracle, and whole runs of the sweep and of Laps, leave the pricing's shares, output, charge and
    solved charges identical, entry for entry."""
    g = mutual()
    p = UnitBase().build(g)
    before = snapshot(p)
    rng = np.random.default_rng(0)
    plain = Drawer(p)
    plain.draws(50, seed=1)
    plain._door_share_vector(), plain.oracle(), plain.law
    sw = Sweep(p, budget=0.3)
    for count in range(1, 60):
        sw.draw(count, seed=5)
    st = sw.stage(sw.clock.end(1))
    d = st.drawer
    d.draws(50, seed=2)
    d.draw(rng)
    st.draw(rng, record=True)
    d._door_share_vector().start()
    d.oracle()
    laps = Laps(p, budget=0.3)
    for count in range(1, 30):
        laps.draw(count, seed=7)
    ld = laps.stage(1).drawer
    ld.draws(30, seed=3)
    with pytest.raises(NotFormed):
        ld._door_share_vector()
    rej = Drawer(p, SizeWindow(2, 6))
    rej.draws(30, seed=4)
    rej._door_share_vector()
    for new in (plain.reach("B", 2), plain.window("count", 1, 2, production=("B", 1)),
                plain.window("height", 2, 4, method="rejection"), plain.quota([0.4, 0.3, 0.0, 0.3])):
        new.draws(30, seed=6), new.law
        if new.kind != "reach":
            new._door_share_vector()
    plain.stratified(20, [0.4, 0.3, 0.0, 0.3], seed=7)
    assert same(before, snapshot(p))
    assert same(before, snapshot(sw.base)) and same(before, snapshot(laps.base))


def test_the_stage_draw_forms_no_share_unless_asked():
    """The cost guard of the top-down draw: a stage drawer's class tables build their class charges only when the door share vector
    is read — never on an unrecorded draw."""
    sw = Sweep(expression(), budget=0.3)
    member = sw.stage(sw.clock.end(1)).member
    d = Drawer(sw.base, member)
    assert isinstance(d.tables, ClassTables)
    d.draws(200, seed=1)
    assert "log_charge" not in vars(d.tables) and "log_solved_charge" not in vars(d.tables)
    ks, shares = d._door_share_vector().start()
    assert "log_solved_charge" in vars(d.tables) and len(ks) == len(shares)


# -- the facade wraps without changing a draw ----------------------------------------------------------------------


def test_the_plain_drawer_is_sample():
    p = Grammar.from_text('S -> S S | "a" | "b"').price()
    assert Drawer(p).kind == "plain"
    assert Drawer(p).draws(30, seed=9) == p.sample(30, seed=9)
    assert Drawer(p).law is p and Drawer(p)._door_share_vector() is p.shares


def test_the_stage_drawer_is_the_stage_draw_and_its_door_share_vector_is_the_oracles():
    sw = Sweep(mutual(), budget=0.3, base=UnitBase())
    st = sw.stage(sw.clock.end(1))
    d = st.drawer
    assert d.kind == "stage" and d.law is st.member
    rng = np.random.default_rng(4)
    assert d.draws(20, seed=4) == tuple(st.draw(rng) for _ in range(20))
    vector = d._door_share_vector()
    assert isinstance(vector, _StageDoorShares)
    pr, product = d.oracle()
    start = pr.grammar.rule(pr.grammar.start)
    oracle_m = {product.start_state[q.key]: pr.shares[q.key] for q in start}
    ks, m = vector.start()
    assert all(m[i] == pytest.approx(oracle_m[int(k)], rel=1e-8) for i, k in enumerate(ks))
    # a drawer built from the member alone builds its own oracle: the same pricing
    alone = Drawer(sw.base, st.member)
    np.testing.assert_allclose(alone.oracle()[0].shares.array, pr.shares.array, rtol=1e-8)


def test_the_laps_drawer_is_the_forced_law():
    q = UnitBase().build(branching())
    law = ForcedLaw(q, Ranges((2,), (2,)))
    for on in (law, Ranges((2,), (2,)), (Ranges((2,), (2,)), False)):
        d = Drawer(q, on)
        assert d.kind == "laps"
        rng = np.random.default_rng(6)
        assert d.draws(25, seed=6) == tuple(law.draw(rng) for _ in range(25))
    with pytest.raises(NotFormed, match=r"V\.37\(a\)"):
        Drawer(q, law)._door_share_vector()
    with pytest.raises(NotFormed):
        Drawer(q, law).oracle()
    with pytest.raises(scfg.InvalidArgument):
        Drawer(UnitBase().build(mutual()), law)


def test_the_rejection_drawer_and_its_door_share_vector():
    p = Grammar.from_text('S -> S S | "a" | "b"').price()
    window = SizeWindow(3, 5)
    d = Drawer(p, window)
    assert d.kind == "rejection"
    draws = d.draws(40, seed=8)
    assert all(3 <= t.size <= 5 for t in draws)
    one = rejection_sampler(p, window, seed=8)
    assert draws == tuple(one().derivation for _ in range(40))
    law = Constrain(window).apply(p, Law()).priced
    np.testing.assert_allclose(d._door_share_vector().array, law.shares.array, rtol=1e-12)
    assert d.law.acceptance_probability() == pytest.approx(acceptance_probability(p, window))


def test_the_one_read_and_the_seed_rule():
    p = Grammar.from_text('S -> S S | "a" | "b"').price()
    rows = pricing_rows(p)
    assert rows is pricing_rows(p)
    np.testing.assert_array_equal(rows.log, p.probabilities.log)
    np.testing.assert_array_equal(rows.array, p.probabilities.array)
    prods, cum = rows.cumulative()[0]
    assert list(prods) == [0, 1, 2] and cum[-1] == pytest.approx(1.0)
    a, b = count_generator(3, 7).random(), count_generator(3, 7).random()
    assert a == b != count_generator(3, 8).random()
    with pytest.raises(scfg.WrongType):
        count_generator("3", 1)
    with pytest.raises(scfg.WrongType):
        Drawer(p, on="a size")
    with pytest.raises(scfg.WrongType):
        Drawer(p.grammar)


def test_the_door_share_vector_is_not_on_the_public_surface():
    """The door share vector is a theorem's object, never formed for the caller and never taken back in; no
    drawer and no stage offers it publicly (the tests read it through the internal reader)."""
    p = Grammar.from_text('S -> S S | "a" | "b"').price()
    sw = Sweep(p, budget=0.3)
    st = sw.stage(sw.clock.end(1))
    for obj in (Drawer(p), st.drawer, st, sw, Drawer(p, SizeWindow(2, 4))):
        assert not hasattr(obj, "door_share_vector")
