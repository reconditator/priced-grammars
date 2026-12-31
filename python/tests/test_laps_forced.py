"""The forced law (V.D20): the base setting is the caller's law; masses, collisions, sizes and the bound against a
brute-force enumeration of the generator's decorations (exit rules take forced stays, exit-free rules pass the count);
the labels' clauses V.37(a)-(c) on draws; V.39's witnesses."""

import math
import pathlib

import numpy as np
import pytest
from forced_oracle import derivations, outcomes
from scipy.stats import chisquare

import scfg
from grammars import BATTERY, branching, chain, mutual, right_linear
from scfg.bases import DiversityBase, UnitBase
from scfg.sweep.laps import (
    ForcedLaw,
    Ranges,
    cross_collision,
    forced,
    forced_one_law,
    forced_skeleton,
    heavy_head,
    heavy_head_forced,
)
from scfg.sweep.laps.forced import ENTRY, skeleton
from scfg.sweep.laps.head import _forced_walk

GRAMMARS = pathlib.Path(__file__).resolve().parent.parent / "grammars"


def text(t):
    return scfg.Grammar.from_text(t)


def law(g, ranges, switch=False, base=UnitBase):
    b = g if isinstance(g, scfg.PricedGrammar) else base().build(g)
    L, w = zip(*ranges) if ranges else ((), ())
    return ForcedLaw(b, Ranges(L, w), switch)


def general_collision(a, b):
    """The pair skeleton's value at the start, never the shortcut of two base settings."""
    sk = a.sk
    values = forced._pair_values(sk, a, b)
    s = sk.start
    y = values[sk.comp_of[s]][:, sk.local[s]] if sk.start_cyclic else \
        values[sk.comp_of[s]][:, int(a.labelled_start), int(b.labelled_start)]
    return np.exp(y)


# -- 1. the base setting is the caller's law ---------------------------------------------------------------------


@pytest.mark.parametrize("kind", [UnitBase, DiversityBase])
@pytest.mark.parametrize("make", BATTERY)
def test_the_base_setting_draws_as_the_base(make, kind):
    """V.37(e): at L ≡ 0, w ≡ 1, switch off the generator consumes the seed as `sample` does: the same draws."""
    q = kind().build(make())
    rng = np.random.default_rng(11)
    mine = [ForcedLaw.base_law(q).draw(rng) for _ in range(40)]
    assert mine == list(q.sample(40, seed=np.random.default_rng(11)))


@pytest.mark.parametrize("kind", [UnitBase, DiversityBase])
@pytest.mark.parametrize("make", BATTERY)
def test_the_base_setting_measures_as_the_base(make, kind):
    """Collision probability (pair skeleton against the caller's certified system), expected size, masses and the
    head."""
    q = kind().build(make())
    b = ForcedLaw.base_law(q)
    lo, val, hi = general_collision(b, b)
    ref = cross_collision(q, q)
    assert lo <= ref.upper and ref.lower <= hi and val == pytest.approx(ref.value, rel=1e-10)
    assert b.expected_size() == pytest.approx(q.expected_size(), rel=1e-10)
    head = heavy_head(q, 1e-3, 200)
    walked = _forced_walk(b, 1e-3, 200)
    assert set(walked.derivations) == set(head.derivations) and walked.complete == head.complete
    logp = np.asarray(q.probabilities.log)
    pos = q.grammar.production_positions
    for d in head.derivations[:30]:
        expect = sum(logp[pos[n.production.key]] for n in d.nodes())
        assert b.log_mass(d) == pytest.approx(expect, rel=1e-12, abs=1e-12)
    assert b.start_bound() == pytest.approx(math.log(head.masses[0]), rel=1e-12)


# -- 2. the oracles ----------------------------------------------------------------------------------------------

CASES = {
    "branching": ('S -> S S | "a"', [(2, 2)], [(1, 3)], False, 13),
    "right_linear": ('S -> "a" S | "b"', [(2, 3)], [(0, 5)], False, 16),
    "two_stays": ('S -> "a" S | "b" S | "c"', [(1, 3)], [(2, 1)], False, 9),
    "component_free_option": ('S -> "a" | T\nT -> "x" T | "y"', [(1, 2)], [(2, 1)], True, 14),
    "two_components": ('S -> A B | "c"\nA -> "a" A | "x"\nB -> "b" B B | "y"', [(1, 2), (2, 1)], [(0, 1), (1, 2)], True,
                  12),
    "mutual": ('A -> "a" B | "x"\nB -> "b" A | A A | "y"', [(1, 2)], [(2, 2)], False, 11),
    # exit-free rules (every production a stay) pass the count: E, and the two-rule exit-free cycle A, B
    "exit_free": ('E -> T | E "+" T\nT -> "n" | "(" E ")"', [(1, 2)], [(2, 1)], False, 16),
    "exit_free_cycle": ('A -> B "x" | B A\nB -> A "y" | C\nC -> A | "c"', [(1, 2)], [(2, 1)], False, 13),
}
PROBS = {"exit_free": {"E": [0.85, 0.15], "T": [0.85, 0.15]},
         "exit_free_cycle": {"A": [0.9, 0.1], "B": [0.15, 0.85], "C": [0.15, 0.85]}}


def case(name, second=False):
    t, r1, r2, sw, size = CASES[name]
    g = text(t)
    b = g.import_probabilities(PROBS[name]) if name in PROBS else UnitBase().build(g)
    a = ForcedLaw(b, Ranges(*zip(*r1)), sw)
    return (a, ForcedLaw(b, Ranges(*zip(*r2)), not sw)) if second else (a, size)


def expr_case():
    g = scfg.Grammar.load(str(GRAMMARS / "expr.json"))
    b = UnitBase().build(g)
    return ForcedLaw(b, Ranges((1,), (2,))), 7


def test_exit_rules_and_exit_free_rules():
    """An exit rule has an exit production; an exit-free rule has none (expr: `factor` is the exit rule, `expr`, `term`
    pass)."""
    sk = expr_case()[0].sk
    g = sk.grammar
    assert [g.rules[R] for R in range(sk.n_rules) if sk.is_exit_rule[R]] == ["factor"]
    assert {g.rules[R] for R in range(sk.n_rules) if sk.cyc[R] >= 0 and not sk.is_exit_rule[R]} == {"expr", "term"}


@pytest.mark.parametrize("name", list(CASES) + ["expr"])
def test_log_mass_is_the_sum_over_decorations(name):
    """Every enumerated derivation's `log_mass` is the oracle's summed probability (several decorations each)."""
    a, size = expr_case() if name == "expr" else case(name)
    table = outcomes(a, max_size=size)
    assert len(table) > 5
    for d, pr in derivations(a, table):
        assert a.log_mass(d) == pytest.approx(math.log(pr), rel=1e-11, abs=1e-12)


def test_the_referee_witness_sums_two_decorations():
    """`A → aA | b` at `L = 1, w = 2`: "two turns, then b" has decorations r = 1 and r = 2; its mass is their sum."""
    g = text('A -> "a" A | "b"')
    b = g.import_probabilities({"A": [0.5, 0.5]})
    a = ForcedLaw(b, Ranges((1,), (2,)))
    tau = [d for d, _ in derivations(a, outcomes(a, max_size=3)) if d.size == 3][0]
    assert a.mass(tau) == pytest.approx(3 / 8, rel=1e-12)
    head = heavy_head_forced(a, 1 / 3, 10)
    assert tau in head.derivations and head.complete
    assert a.collision(a).value == pytest.approx(sum(p * p for p in outcomes(a, max_size=60).values()), rel=1e-9)


@pytest.mark.parametrize("name", list(CASES))
def test_collision_and_cross_collision_against_the_enumeration(name):
    """`⟨μ, μ⟩` and `⟨μ, μ′⟩` lie between the enumerated sum and that sum plus the un-enumerated mass; brackets hold."""
    a, b = case(name, second=True)
    size = CASES[name][4]
    ta, tb = outcomes(a, max_size=size), outcomes(b, max_size=size)
    for x, y, tx, ty in ((a, a, ta, ta), (a, b, ta, tb), (b, a, tb, ta)):
        enum = sum(p * ty.get(s, 0.0) for s, p in tx.items())
        tail = min(1 - sum(tx.values()), 1 - sum(ty.values()))
        m = x.collision(y)
        assert m.lower <= m.value <= m.upper and m.upper - m.lower <= 1e-9 * m.upper
        assert enum - 1e-12 <= m.value <= enum + tail + 1e-12


@pytest.mark.parametrize("name", list(CASES))
def test_expected_size_against_the_enumeration_and_draws(name):
    """The size system's value is at least the enumerated sizes' sum and matches the mean of 4000 draws."""
    a, size = case(name)
    table = outcomes(a, max_size=size)
    lower = sum(len(s) * p for s, p in table.items())
    z = a.expected_size()
    assert z >= lower - 1e-9
    rng = np.random.default_rng(5)
    sizes = np.array([a.draw(rng).size for _ in range(4000)])
    assert abs(sizes.mean() - z) <= 5 * sizes.std() / math.sqrt(len(sizes)) + 1e-9


@pytest.mark.parametrize("name", list(CASES))
def test_the_bound_is_above_every_mass_from_every_label(name):
    """`W(R, ℓ) ≥ Q(τ)` for every enumerated derivation from `(R, ℓ)`, every rule and label (V.D22)."""
    a, size = case(name)
    sk = a.sk
    W = a.heaviest_log_mass()
    for R in range(sk.n_rules):
        labs = range(a.ranges.top(sk.cyc[R]) + 1) if sk.cyc[R] >= 0 else ((0, 1) if sk.reaches_cyclic[R] else (0,))
        for lab in labs:
            table = outcomes(a, R, lab, max_size=min(size, 10))
            if table:
                assert W[R, lab] >= math.log(max(table.values())) - 1e-12
    assert a.start_bound() >= math.log(max(outcomes(a, max_size=size).values())) - 1e-12


HEADS = [('S -> S S | "a"', [(1, 2)], False, 15), ('S -> "a" S | "b"', [(2, 3)], False, 18),
         ('S -> "a" | T\nT -> "x" T | "y"', [(1, 2)], True, 16),
         ('S -> A B | "c"\nA -> "a" A | "x"\nB -> "b" B B | "y"', [(1, 2), (1, 1)], True, 14),
         ('A -> "a" B | "x"\nB -> "b" A | A A | "y"', [(1, 2)], False, 13)]


@pytest.mark.parametrize("t,ranges,switch,size", HEADS)
def test_the_forced_head_is_the_enumerated_heavy_set(t, ranges, switch, size):
    """The walk lists exactly the derivations of summed mass at least `t` (t above the un-enumerated mass)."""
    a = law(text(t), ranges, switch)
    table = outcomes(a, max_size=size)
    tail = 1 - sum(table.values())
    t = max(1.01 * tail + 1e-4, 0.002)
    head = heavy_head_forced(a, t, 4096)
    expected = {d for d, p in derivations(a, table) if p >= t}
    assert head.complete and set(head.derivations) == expected and len(expected) >= 2
    assert np.all(np.diff(head.masses) <= 1e-15)
    assert not heavy_head_forced(a, 0.0, 2).complete


@pytest.mark.parametrize("t", ['A -> "a" B | "x"\nB -> "b" A C | "y"\nC -> "c" | "d"',
                               'A -> "a" B | "x"\nB -> "b" A C\nC -> "c" | "d"',
                               'A -> "a" B | "x"\nB -> "b" C\nC -> "c" A | "y"',
                               'A -> "a" B\nB -> "b" C D\nC -> "c" A | "y"\nD -> "d" | "e"'])
@pytest.mark.parametrize("flag", [True, False])
def test_closed_forms_of_a_no_choice_component_match_its_tower(flag, t, monkeypatch):
    """A no-choice component (one stay, one in-component child per rule; exit rules and exit-free rules mixed, one or
    two exit rules, an entry at an exit-free rule) read in closed form equals its count tower."""
    g = text(t)
    q = UnitBase().build(g)
    got = {}
    for closed in (True, False):
        monkeypatch.setattr(forced_skeleton, "CLOSED_FORMS", closed)
        sk = skeleton(q)
        sk.pair_cache.clear(), sk.size_cache.clear(), sk.bound_cache.clear()
        a, b = ForcedLaw(q, Ranges((3,), (40,)), flag), ForcedLaw(q, Ranges((5,), (33,)))
        got[closed] = (a.collision(b).value, a.collision(a).value, a.expected_size(), a.heaviest_log_mass(50)[:2])
    assert got[True][:3] == pytest.approx(got[False][:3], rel=1e-11)
    np.testing.assert_allclose(got[True][3], got[False][3], rtol=1e-10)  # the closed form rounds up


def test_a_wide_no_choice_component_costs_what_a_narrow_one_does():
    """`S → aS | b` at a width of 2^40: closed forms, collision about `1/w`, size about `w/2`."""
    a = law(right_linear(), [(0, 2 ** 40)])
    c = a.collision(a)
    assert c.lower <= c.value <= c.upper and c.value == pytest.approx(2.0 ** -40, rel=0.5)
    assert a.expected_size() == pytest.approx(2 ** 39, rel=1e-3)


# -- 3. the labels on draws: V.37(a)-(c) ----------------------------------------------------------------------------


def labelled(a, rng):
    labels = []
    d = a.draw(rng, labels)
    nodes = list(d.nodes())
    return nodes, labels


def forced_stay_depths(a, nodes, labels):
    """Per entry: (drawn count, the most forced stays — exit-rule nodes with a positive count — down any in-component
    path, the forced stays along the chain: the path that follows the continuation, the child carrying the count on)."""
    sk = a.sk
    pos = sk.position
    index = {id(n): k for k, n in enumerate(nodes)}
    kids_of = [[index[id(c)] for c in n.children] for n in nodes]
    parent = {c: k for k, cs in enumerate(kids_of) for c in cs}
    rule = [int(sk.prod_rule[pos[n.production.key]]) for n in nodes]
    comp = [int(sk.comp_of[R]) for R in rule]

    def walk(k):  # (most forced stays down any path, forced stays down the chain)
        if labels[k] == 0:
            return 0, 0
        ins = [c for c in kids_of[k] if comp[c] == comp[k]]
        forced_stay = int(bool(sk.is_exit_rule[rule[k]]))
        carried = labels[k] - forced_stay
        assert ins and all(labels[c] <= carried for c in ins) and any(labels[c] == carried for c in ins)
        if not forced_stay:  # the count passes to exactly one child; every other draws below it
            assert sum(labels[c] == carried for c in ins) == 1
        deep = max(walk(c)[0] for c in ins)
        chain_len = max(walk(c)[1] for c in ins if labels[c] == carried)
        return forced_stay + deep, forced_stay + chain_len

    out = []
    for k in range(len(nodes)):
        if sk.cyc[rule[k]] >= 0 and (k == 0 or comp[parent[k]] != comp[k]):
            out.append((labels[k], *walk(k)))
    return out


@pytest.mark.parametrize("t,ranges", [('S -> S S | "a"', [(3, 3)]),
                                      ('A -> "a" B | "x"\nB -> "b" A A | "y"', [(2, 4)]),
                                      ('S -> "a" S | "b"', [(4, 5)]),
                                      (CASES["exit_free"][0], [(2, 3)]),
                                      (CASES["exit_free_cycle"][0], [(1, 3)])])
def test_every_draw_ends_and_its_chain_has_exactly_its_drawn_forced_stays(t, ranges):
    """V.37(a), (c): every entry with drawn count `m` has a chain of exactly `m` forced stays and no path with more; an
    exit rule lowers the count it carries on by one, an exit-free rule passes it to one child and draws lower ones for
    the rest."""
    probs = {CASES[k][0]: PROBS[k] for k in PROBS}
    a = law(text(t).import_probabilities(probs[t]) if t in probs else text(t), ranges)
    rng = np.random.default_rng(2)
    L, w = ranges[0]
    for _ in range(200):
        nodes, labels = labelled(a, rng)
        for m, deepest, chain_len in forced_stay_depths(a, nodes, labels):
            assert L <= m <= L + w - 1 and deepest == m and chain_len == m


def test_below_a_spent_count_the_law_is_the_callers_down_to_the_next_entry():
    """V.37(b): A-nodes at count 0 choose by the caller's row (chi-square); the lower cyclic component D is entered
    forced (every D entry runs at least L_D = 2 turns) and its own spent nodes are the caller's again."""
    g = text('S -> A\nA -> "a" A | B\nB -> D\nD -> "d" D | "e"')
    q = g.import_probabilities({"S": [1.0], "A": [0.6, 0.4], "B": [1.0], "D": [0.3, 0.7]})
    sk = skeleton(q)
    iA, iD = sk.cyc[q.grammar.rule_index("A")], sk.cyc[q.grammar.rule_index("D")]
    L = [0, 0]
    W = [1, 1]
    L[iA], W[iA], L[iD], W[iD] = 2, 2, 2, 1
    a = ForcedLaw(q, Ranges(tuple(L), tuple(W)))
    rng = np.random.default_rng(9)
    counts = {"A": np.zeros(2), "D": np.zeros(2)}
    for _ in range(4000):
        nodes, labels = labelled(a, rng)
        d_run = 0
        for n, lab in zip(nodes, labels):
            if n.rule in counts and lab == 0:
                counts[n.rule][n.production.index] += 1
            if n.rule == "D":
                d_run += n.production.index == 0
        assert d_run >= 2
    for rule, row in (("A", [0.6, 0.4]), ("D", [0.3, 0.7])):
        assert chisquare(counts[rule], np.array(row) * counts[rule].sum()).pvalue > 1e-4


def test_the_switch_walks_the_start_into_a_cyclic_component():
    """With the switch on, a start with an acyclic option never takes it; the component-reaching branch is the
    caller's."""
    a = law(text('S -> "a" | T\nT -> "x" T | "y"'), [(0, 1)], switch=True)
    rng = np.random.default_rng(1)
    assert all(a.draw(rng).production.index == 1 for _ in range(200))
    assert a.collision(a).value == pytest.approx(sum(p * p for p in outcomes(a, max_size=60).values()), rel=1e-9)


# -- 4. V.39's witnesses --------------------------------------------------------------------------------------------


@pytest.mark.parametrize("L", [0, 3, 10])
def test_a_one_rule_no_choice_minimum_moves_no_mass(L):
    """V.39(b): on `S → aS | b` at `w = 1`, "L turns then b" has exactly the caller's mass of "b"."""
    q = right_linear().import_probabilities({"S": [0.3, 0.7]})
    a = ForcedLaw(q, Ranges((L,), (1,)))
    tau = [d for d, _ in derivations(a, outcomes(a, max_size=L + 1)) if d.size == L + 1][0]
    assert a.mass(tau) == pytest.approx(0.7, rel=1e-12)


def test_a_several_rule_no_choice_minimum_can_concentrate_mass():
    """V.39(b)'s witness: `A → aB (½) | x (½)`, `B → bA (0.1) | y (0.9)` at `L = 1`: "a B y" has mass 0.9."""
    q = text('A -> "a" B | "x"\nB -> "b" A | "y"').import_probabilities({"A": [0.5, 0.5], "B": [0.1, 0.9]})
    a = ForcedLaw(q, Ranges((1,), (1,)))
    table = outcomes(a, max_size=2)
    (tau, p), = [(d, p) for d, p in derivations(a, table) if d.size == 2]
    assert a.mass(tau) == pytest.approx(0.9, rel=1e-12) and p == pytest.approx(0.9)
    assert ForcedLaw.base_law(q).start_bound() == pytest.approx(math.log(0.5))


@pytest.mark.parametrize("w", [1, 2, 5, 16, 1000])
def test_on_a_self_loop_two_counts_collide_at_most_one_in_w(w):
    """V.39(c): derivations of `S → aS | b` are their turn counts, so the collision probability is P(T = T′) ≤ 1/w."""
    a = law(right_linear(), [(4, w)])
    assert a.collision(a).upper <= 1.0 / w + 1e-12


def test_the_residues_witness_with_one_exit_rule_collides_at_one_in_w():
    """V.39(c)'s witness: `A → aB (p) | x`, `B → bA`, `w = 4`, small `p`: `B` is exit-free, the cycle has one exit rule,
    so two entries' forced-stay counts collide with chance → 1/4 = g_C / W_C."""
    p = 1e-6
    q = text('A -> "a" B | "x"\nB -> "b" A').import_probabilities({"A": [p, 1 - p], "B": [1.0]})
    a = ForcedLaw(q, Ranges((0,), (4,)))
    assert a.sk.parts[0].g == 1
    assert a.collision(a).value == pytest.approx(1 / 4, abs=1e-5)


def test_the_residues_witness_with_two_exit_rules_passes_one_in_w():
    """V.39(c)'s witness for `g_C > 1`: `A → aB (p) | x`, `B → bA (q) | y`, `w = 3`, `p → 0`, `q → 1`: counts 1 and 2
    give the same derivation, so the collision → 5/9 > 1/3, below g_C / W_C = 2/3."""
    p, qq = 1e-7, 1 - 1e-7
    q = text('A -> "a" B | "x"\nB -> "b" A | "y"').import_probabilities({"A": [p, 1 - p], "B": [qq, 1 - qq]})
    a = ForcedLaw(q, Ranges((0,), (3,)))
    assert a.sk.parts[0].g == 2
    c = a.collision(a).value
    assert c == pytest.approx(5 / 9, abs=1e-5) and 1 / 3 < c <= 2 / 3


def test_expr_takes_forced_stays_at_its_exit_rule():
    """V.39 on expr at Diversity: at `L = 1`, `w = 1` every derivation contains `( expr )` (the exit rule `factor`
    must take a forced stay); the heaviest mass halves per unit of `L`, and the bound `W` at the start is that mass."""
    g = scfg.Grammar.load(str(GRAMMARS / "expr.json"))
    q = DiversityBase().build(g)
    one = ForcedLaw(q, Ranges((1,), (1,)))
    rng = np.random.default_rng(4)
    for _ in range(300):
        d = one.draw(rng)
        assert any(n.rule == "factor" and n.production.index == 0 for n in d.nodes())
    for d, p in derivations(one, outcomes(one, max_size=9)):
        assert any(n.rule == "factor" and n.production.index == 0 for n in d.nodes())
        assert one.log_mass(d) == pytest.approx(math.log(p), rel=1e-11)
    heaviest = [heavy_head_forced(ForcedLaw(q, Ranges((L,), (1,))), 0.0, 5).masses[0] for L in range(6)]
    np.testing.assert_allclose(np.array(heaviest[1:]) / np.array(heaviest[:-1]), 0.5, rtol=1e-12)
    for L in range(6):
        assert ForcedLaw(q, Ranges((L,), (1,))).start_bound() == pytest.approx(math.log(heaviest[L]), rel=1e-9)


def test_ranges_are_checked():
    with pytest.raises(scfg.errors.InvalidArgument):
        Ranges((0,), (0,))
    with pytest.raises(scfg.errors.InvalidArgument):
        Ranges((-1,), (1,))
    with pytest.raises(scfg.errors.InvalidArgument):
        ForcedLaw(UnitBase().build(chain()), Ranges((0,), (1,)))
    r = Ranges((0,), (7,))
    assert r.wider(0).w == (8,) and r.wider(0).wider(0).w == (16,) and r.deeper(0).L == (1,)
    assert Ranges.base(2).is_base and not r.is_base


def _stay_depth(d, sk):
    """The most stays along one root path of in-component nodes from the root (one cyclic component)."""
    if not sk.stay[sk.position[d.production.key]]:
        return 0
    return 1 + max((_stay_depth(c, sk) for c in d.children if sk.cyc[sk.grammar.rule_positions[c.production.rule]] >= 0),
                   default=0)


@pytest.mark.parametrize("t,L", [('S -> "a" S | "b"', 3), ('S -> S S | "a"', 2), ('S -> S S | "a"', 3)])
def test_the_support_is_the_derivations_with_a_path_of_L_forced_stays(t, L):
    """V.47: "outside the support the forced law is zero; on the support it is positive. The support is the set of
    derivations in which, from every entry into a cyclic component `C`, some in-component path has at least `L_C`
    forced stays, less the derivations that enter no cyclic component when the switch is on" (Book theorem
    `PricedGrammars.Book.ChapterV.forcedLaw_pos_iff_mem_forcedSupport`). Every derivation of size ≤ 9 of a one-rule cyclic start (one
    entry, the root): `log_mass` is finite exactly when some root path carries `L` stays; with the switch on at an
    acyclic start, exactly the derivations entering a cyclic component are charged."""
    a = law(text(t), [(L, 1)])
    sk = a.sk
    every = derivations(a, outcomes(ForcedLaw.base_law(a.base), max_size=9))
    assert len(every) > 5
    seen = set()
    for d, _ in every:
        inside = _stay_depth(d, sk) >= L
        seen.add(inside)
        assert np.isfinite(a.log_mass(d)) == inside
    assert seen == {True, False}
    sw = law(text('S -> A | "c"\nA -> "a" A | "x"'), [(0, 1)], switch=True)
    for d, _ in derivations(sw, outcomes(ForcedLaw.base_law(sw.base), max_size=7)):
        assert np.isfinite(sw.log_mass(d)) == (d.size > 1)  # S → c enters no cyclic component


def test_ENTRY_is_not_a_count():
    assert ENTRY < 0
    a = law(branching(), [(1, 1)])
    assert a.draw(np.random.default_rng(0)).size >= 3
    a = law(mutual(), [(1, 3)])
    assert isinstance(a.expected_size(), float)


def test_a_derivation_off_the_support_has_log_mass_minus_infinity():
    """Below a minimum the mass is zero, read as `-inf` (never nan), on a cyclic and on a labelled acyclic path."""
    a = law(branching(), [(2, 1)])
    g = a.sk.grammar
    S_SS, S_a = g.productions
    from scfg.derivation import Derivation
    leaf = Derivation(S_a)
    assert a.log_mass(Derivation(S_SS, (leaf, leaf))) == -np.inf
    two = law(text('S -> A B | "c"\nA -> "a" A | "x"\nB -> "b" B B | "y"'), [(0, 1), (2, 1)], switch=True)
    sk = two.sk
    gr = sk.grammar
    pick = {p.key: p for p in gr.productions}
    tau = Derivation(pick[("S", 0)], (Derivation(pick[("A", 1)]), Derivation(pick[("B", 1)])))
    assert two.log_mass(tau) == -np.inf


# -- the closed-form bound at a pending entry into a no-choice component -----------------------------------


NO_CHOICE = [('S -> "a" S | "b"', [(2, 5)], 30), ('A -> "a" B | "x"\nB -> "b" A | "y"', [(1, 6)], 24),
             ('A -> "a" B | "x"\nB -> "b" A C\nC -> "c" | "d"', [(0, 7)], 22),
             ('S -> "a" | T\nT -> "x" T | "y"', [(3, 4)], 22)]


@pytest.mark.parametrize("t,ranges,size", NO_CHOICE)
def test_the_no_choice_entry_bound_is_above_every_mass_and_leaves_the_head_unchanged(t, ranges, size, monkeypatch):
    """V.D22: at a pending entry into a no-choice component the walk's bound is the closed-form largest mass
    through it: at least every enumerated mass, at most the sum-over-counts bound, and the head the walk lists is the
    one a walk under the sum-over-counts bound lists wherever that walk completes."""
    a = law(text(t), ranges)
    table = outcomes(a, max_size=size)
    best = max(table.values())
    assert a.start_bound() >= math.log(best) - 1e-12
    for threshold in (best * 0.9, best * 0.3, 1e-3):
        closed = heavy_head_forced(a, threshold, 4096)
        sk = a.sk
        monkeypatch.setattr(forced_one_law, "_no_choice_entry", lambda *args: None)
        sk.bound_cache.clear()
        summed_law = ForcedLaw(a.base, a.ranges, a.switch)
        summed = heavy_head_forced(summed_law, threshold, 4096)
        assert summed_law.start_bound() >= a.start_bound() - 1e-12
        monkeypatch.undo()
        sk.bound_cache.clear()
        if summed.complete:
            assert closed.complete and set(closed.derivations) == set(summed.derivations)


def test_a_wide_no_choice_walk_stops_at_once():
    """`S → a S | b` at `w = 2^20`: every derivation has mass about `1/w`, the bound says so at the root, and a walk at
    a threshold above it ends complete and empty without expanding."""
    a = law(right_linear(), [(0, 2 ** 20)])
    assert a.start_bound() <= math.log(2.0 ** -20) + 1e-6
    head = heavy_head_forced(a, 1e-4, 4096, walk_cap=1)
    assert head.complete and len(head) == 0


def test_the_parity_hump_of_a_component_whose_exit_rules_alternate():
    """The parity hump's witness, json_value's `value`/`object` pattern on three rules: at `L = 1` the last forced stay is at `V`
    and `O`, `A` at count zero take their empty exits (mass concentrates, collision rises); at `L = 2` it falls below
    the caller's. A step of 2 crosses the hump."""
    q = text('V -> "s" | O | A\nO -> "{" "}" | "{" V "}"\nA -> "[" "]" | "[" V "]"').import_probabilities(
        {"V": [0.34, 0.33, 0.33], "O": [0.9, 0.1], "A": [0.9, 0.1]})
    c = [ForcedLaw(q, Ranges((L,), (1,))).collision(ForcedLaw(q, Ranges((L,), (1,)))).value for L in range(3)]
    assert c[1] > c[0] > c[2]


# -- 5. V.39(a)'s and V.39(a)′'s constants and bounds; V.40′'s atom bound ---------------------------------------------------------

ROUNDS = 'A -> "a" B | "b" B | "x"\nB -> "c" A | "y"'


def _heaviest(a):
    """The heaviest derivation's mass: the head walk's first at threshold zero (its bound is valid, so the first
    complete derivation popped is the heaviest)."""
    h = heavy_head_forced(a, 0.0, 50)
    return h.masses[0] if len(h) else None


def test_the_round_witness_falls_per_round_of_the_exit_rules():
    """V.39(a)′: "When `f_C = 1` because some exit rule's only stay leads straight to another exit rule while that one
    has a choice (`A → a B | b B | x`, `B → c A | y`: `B`'s segment has probability one), the mass still falls
    geometrically per round of the exit rules, hence per forced stay: at the same settings the mass is at
    most `c_C · f_round^{⌊m/g_C⌋}` ... hence at most `(c_C / f_round) · (f_round^{1/g_C})^m` whenever `f_round > 0`"
    (Book theorems `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_rounds`, `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_perForcedStay`; Lean `Laps.DecoratedSkeleton.forcedLaw_singleton_le_rounds`,
    `Laps.DecoratedSkeleton.forcedLaw_singleton_le_perForcedStay`). The constants by hand at the unit base: `A`'s two stays
    split its stays-row in half, `B`'s one stay is the whole row, so `f_C = 1`, `g_C = 2`, `f_round = 1/2`, `c_C` the
    heavier of the caller's `x` and `y`; the heaviest mass (the head walk's first, and the enumeration's largest) under
    the bound at every `m`."""
    q = UnitBase().build(text(ROUNDS))
    rf, = ForcedLaw.base_law(q).forced_stay_factors().values()
    P = q.probabilities.array
    assert rf.rules == ("A", "B") and rf.g == 2 and rf.f == pytest.approx(1.0) and rf.f_round == pytest.approx(0.5)
    assert rf.c == pytest.approx(max(P[2], P[4]), rel=1e-12)
    for m in range(11):
        a = ForcedLaw(q, Ranges((m,), (1,)))
        heaviest = heavy_head_forced(a, 0.0, 3).masses[0]
        enumerated = max(outcomes(a, max_size=2 * m + 3).values())
        assert enumerated <= heaviest * (1 + 1e-12)
        assert heaviest <= rf.round_bound(m) * (1 + 1e-12) <= rf.c * 0.5 ** (m // 2) * (1 + 1e-9)
        assert heaviest <= rf.forced_stay_bound(m) * (1 + 1e-12)
        assert heaviest <= rf.geometric_bound(m) * (1 + 1e-12)  # f_C = 1: no fall claimed by c_C f_C^m alone
    # the fall per round is real: two forced stays halve the heaviest mass
    h = [heavy_head_forced(ForcedLaw(q, Ranges((m,), (1,))), 0.0, 3).masses[0] for m in range(2, 12, 2)]
    np.testing.assert_allclose(np.array(h[1:]) / np.array(h[:-1]), 0.5, rtol=1e-9)


@pytest.mark.parametrize("t", ['S -> S S | "a"', 'S -> "a" S | "b" S | "c"',
                               'A -> "a" B | "c" B | "x"\nB -> "b" A | A A | "y"'])
def test_a_component_with_choice_falls_geometrically_in_the_minimum(t):
    """V.39(a): "`f_C < 1` exactly when every segment has a production chosen with probability below one or a side
    reference; then every derivation that enters `C` has, under the forced law at minimum `L_C = m`, any width and either
    position of the switch, mass at most `c_C · f_C^{m}`, as long as no other cyclic component reachable from `C` is forced" (Book theorems `PricedGrammars.Book.ChapterV.forcedStayFactor_largestSubtreeMass_lt_one_iff`, `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_spine`). `f_round ≤ min(1, f_C^{g_C})`."""
    q = DiversityBase().build(text(t))
    rf, = ForcedLaw.base_law(q).forced_stay_factors().values()
    assert 0 < rf.c < 1 and rf.f < 1 and rf.f_round <= min(1.0, rf.f ** rf.g) * (1 + 1e-12)
    for m, width in [(m, w) for m in range(5) for w in (1, 3)]:
        a = ForcedLaw(q, Ranges((m,), (width,)))
        heaviest = _heaviest(a)
        assert heaviest is not None and heaviest <= rf.geometric_bound(m) * (1 + 1e-12)
        assert heaviest <= rf.round_bound(m) * (1 + 1e-12)
        for p in outcomes(a, max_size=9).values():
            assert p <= rf.geometric_bound(m) * (1 + 1e-12)


def test_a_no_choice_component_has_forced_stay_factor_one():
    """V.39(b): "if every rule of `C` has exactly one stay and that stay has one in-component child ... `f_C = 1`"
    (Book theorem `PricedGrammars.Book.ChapterV.forcedStayFactor_eq_one_of_isNoChoice`)."""
    for t in ('S -> "a" S | "b"', 'A -> "a" B | "x"\nB -> "b" A | "y"'):
        rf, = ForcedLaw.base_law(UnitBase().build(text(t))).forced_stay_factors().values()
        assert rf.f == pytest.approx(1.0) and rf.f_round == pytest.approx(1.0)


@pytest.mark.parametrize("kind", [UnitBase, DiversityBase])
@pytest.mark.parametrize("make", [m for m in BATTERY if m.__name__ not in ("acyclic", "wide")])
def test_the_atom_bound_with_the_switch_on_and_every_width_at_least_W(make, kind):
    """V.40′: "with the switch on every derivation enters some cyclic component, where its count is drawn uniformly on
    `W_C` values, so every derivation's mass under the stage law is at most `B / W → 0`, `W` the least width, with ...
    `1 / (1 − ρ)`, where `ρ < 1` bounds the probability of every single stay at every exit rule" (Lean
    `Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le_width`,
    `Laps.DecoratedSkeleton.one_sub_mul_decorationCountSum_add_le`, `PricedGrammars.Laps.exists_setting_forcedLaw_singleton_le`;
    the bound feeds V.40, `PricedGrammars.Book.ChapterV.exists_setting_headExactReading_le`). At a cyclic start the switch-off law is read too: the
    Lean's start law reads the switch only at an acyclic start, so that law is the switch-on law the theorem bounds
    (by the definition, not a shipped lemma).
    `ρ` here is the largest caller's probability of a single stay at an exit rule. Checked on the heaviest derivation
    (the head walk's first) and on every enumerated derivation; `start_bound` (the head walk's bound, a sum over the
    labels and a max over the structure) is not this bound and can be looser on a branching component."""
    q = kind().build(make())
    rho = forced.largest_exit_stay(q)
    assert 0 < rho < 1
    n = len(skeleton(q).cyclic)
    for W in (1, 3, 8, 64):
        a = ForcedLaw(q, Ranges((0,) * n, (W,) * n), True)
        bound = a.atom_bound()
        assert bound == pytest.approx(1.0 / ((1.0 - rho) * W), rel=1e-15)
        h = _heaviest(a)
        assert h is not None and h <= bound * (1 + 1e-12)
        if W <= 8:
            assert max(outcomes(a, max_size=7).values()) <= bound * (1 + 1e-12)
    assert ForcedLaw.base_law(q).atom_bound() is None or skeleton(q).start_cyclic
