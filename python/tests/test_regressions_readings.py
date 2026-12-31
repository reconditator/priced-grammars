"""The readings at their edges: what each does with a law, a table, a count or a file at the border of its hypotheses.

Every expected value is computed here, by hand (in the comment beside it), by exact fractions or in decimals of a
hundred digits, or by enumerating the derivations.
"""

import copy
import json
import math
import pathlib
import pickle
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction

import numpy as np
import pytest

import scfg
from scfg import Derivation, Drawer, Grammar, GrammarError, Ref, chart, counting, dial, finishing, linear, named, phases
from scfg import parse_by_theorem as parsing
from scfg.draw import Mixture, Quota, count_generator, log_probability, own_odds_window
from scfg.enumeration import Canonical, ProbabilityOrder
from scfg.errors import InvalidArgument, NotFormed, OutOfRange, Refused, Undecided, WrongType
from scfg.structure import NodeCounter, ProductionCounter

NAN = float("nan")


def binary():
    return Grammar.from_text('S -> S S | "a"')


def stuck_on_a_cycle():
    """`D` calls itself with probability one, on a cycle with `S`: `q_D = q_D q_S`, whose least solution is 0."""
    return Grammar.from_text('S -> "a" | D\nD -> "d" D S | "z"'), {"S": [0.5, 0.5], "D": [1.0, 0.0]}


# ------------------------------------------------------------------------------ finishing


def test_a_rule_that_never_finishes_on_a_cycle_with_one_that_does():
    """`q_D = 0`, so `q_S = 1/2 + q_D/2 = 1/2`, and RECAST reads the one derivation left, `S -> "a"`."""
    g, law = stuck_on_a_cycle()
    Q = np.array([0.5, 0.5, 1.0, 0.0])
    assert finishing.finishing_probabilities(g, Q) == pytest.approx([0.5, 0.0], abs=1e-15)
    assert phases.phase(g, law).finishing == pytest.approx([0.5, 0.0], abs=1e-15)
    rows, report = scfg.recast(g, law)
    assert rows.array == pytest.approx([1.0, 0.0, 0.0, 0.0])
    assert report.finishing_probability == pytest.approx(0.5) and report.dead == ("D",)
    drawer = Drawer.window_own_odds(g, law, 1, 3)
    assert {d.text for d in drawer.draws(5, seed=1)} == {"a"}


@pytest.mark.parametrize("Q", [[0.1, 0.3], [NAN, 0.5], [-0.5, 1.5], [1.0]])
def test_the_finishing_probabilities_read_proper_rows_only(Q):
    with pytest.raises(InvalidArgument):
        finishing.finishing_probabilities(binary(), np.array(Q))
    with pytest.raises(InvalidArgument):
        finishing.failure_probabilities(binary(), np.array(Q))


@pytest.mark.parametrize("e", [[NAN], [-0.1], [1.5]])
def test_the_tree_iteration_reads_probabilities(e):
    with pytest.raises(InvalidArgument):
        finishing.complement_iterate(binary(), np.array([0.5, 0.5]), np.array(e))


# --------------------------------------------------- the laws given a node at a great depth


def deep_oracle(n, t=1):
    """`S -> S S | "a"` at (7/10, 3/10), `F(s) = 7/10 s² + 3/10`, `q = 3/7`, in 200-digit decimals: Yaglom's transform
    `(F^n(s q) − F^n(0)) / (q − F^n(0))` at `s = e^{−t/n}`, and the law of generation 2 given a node at depth `n`,
    `P(Z_2 = j) (q^j − F^{n−2}(0)^j) / (q − F^n(0))`; `P(Z_2 = 4) = (7/10)³`, `P(Z_2 = 2) = 2 (7/10)²(3/10)`."""
    with localcontext() as context:
        context.prec = 200
        a, b = Decimal(7) / 10, Decimal(3) / 10
        q = Decimal(3) / 7

        def power(x, k):
            for _ in range(k):
                x = a * x * x + b
            return x

        zero, s = Decimal(0), (-Decimal(t) / n).exp()
        tail = q - power(zero, n)
        yaglom = (power(s * q, n) - power(zero, n)) / tail
        below = power(zero, n - 2)
        generation = {(4,): a**3 * (q**4 - below**4) / tail, (2,): 2 * a * a * b * (q**2 - below**2) / tail}
        return float(yaglom), {k: float(v) for k, v in generation.items()}


@pytest.mark.parametrize("n", [3, 20, 60, 100, 300])
def test_the_deep_laws_of_a_supercritical_law_keep_their_digits(n):
    g, Q = binary(), np.array([0.7, 0.3])
    yaglom, generation = deep_oracle(n)
    assert phases.yaglom_transform(g, Q, n, 1.0, [1.0])[0] == pytest.approx(yaglom, rel=1e-11)
    got = phases.deep_generation_law(g, Q, "S", 2, n)
    assert got[(0,)] == 0.0 and sum(got.values()) == pytest.approx(1.0, rel=1e-11)
    for k, v in generation.items():
        assert got[k] == pytest.approx(v, rel=1e-11)


def test_the_deep_root_law_of_a_supercritical_law_reaches_its_limit():
    """`S -> S S S | S S | "a"` at (.4, .3, .3): `q` solves `.4 q² + .7 q − .3 = 0` (divide `.4 q³ + .3 q² + .3 = q` by
    `q − 1`), and at a great depth the root is `p` with odds `Q(p) c_p q^{c_p}`: `3·.4 q³ : 2·.3 q²`."""
    g = Grammar.from_text('S -> S S S | S S | "a"')
    q = (-0.7 + math.sqrt(0.49 + 0.48)) / 0.8
    three, two = 1.2 * q**3, 0.6 * q**2
    for n in (100, 3000):
        law = phases.deep_root_law(g, np.array([0.4, 0.3, 0.3]), n)
        assert law == pytest.approx([three / (three + two), two / (three + two), 0.0], rel=1e-9)


def test_the_deep_laws_far_below_the_smallest_double():
    """A subcritical law at depth 5000: the chance of such a derivation is about `.7^5000 = 10^{−774}`, the laws given it
    are ordinary numbers. The root's odds tend to `Q(p) c_p`: `.1·3 : .2·2`."""
    g, Q = Grammar.from_text('S -> S S S | S S | "a"'), np.array([0.1, 0.2, 0.7])
    assert phases.deep_root_law(g, Q, 5000) == pytest.approx([3 / 7, 4 / 7, 0.0], rel=1e-9)
    assert 0 < phases.yaglom_transform(g, Q, 5000, 1.0, [1.0])[0] < 1
    assert sum(phases.deep_generation_law(g, Q, "S", 1, 5000).values()) == pytest.approx(1.0, rel=1e-9)


def test_a_depth_no_derivation_reaches_has_no_law():
    g, Q = Grammar.from_text('S -> T\nT -> "a"'), np.array([1.0, 1.0])
    assert phases.deep_root_law(g, Q, 0)[0] == 1.0  # S -> T has a node at depth 1
    assert np.isnan(phases.deep_root_law(g, Q, 1)).all()
    assert np.isnan(phases.yaglom_transform(g, Q, 2, 1.0, [1.0, 1.0])).all()
    with pytest.raises(Refused):
        phases.deep_generation_law(g, Q, "S", 1, 2)


# --------------------------------------------------------------------- the critical size law


def test_the_size_law_constant_along_the_sizes_that_carry_mass():
    """`S -> S S | "a"` at (1/2, 1/2): size `2k + 1` has mass `Catalan(k) 2^{−(2k+1)}`, every even size none. Along the odd
    sizes `n^{3/2} P(n) → 2/√(2π)`; the matrix (1) has period one and the sizes have span two."""
    r = phases.critical_reading(binary(), np.array([0.5, 0.5]))
    assert (r.size_span, r.size_residue.tolist(), r.period, r.primitive) == (2, [1], 1, True)
    k = 10**6
    n = 2 * k + 1
    log_mass = math.lgamma(2 * k + 1) - 2 * math.lgamma(k + 1) - math.log(k + 1) - n * math.log(2)
    assert r.size_law_constant[0] == pytest.approx(math.exp(log_mass) * n**1.5, rel=1e-5)
    assert r.size_law_constant[0] == pytest.approx(2 / math.sqrt(2 * math.pi), rel=1e-9)


def test_the_span_of_the_sizes():
    """An aperiodic law has span one. In `S -> A A | "a"`, `A -> S "x"` the sizes from `S` are 1, 5, 9, … (each `A` one
    more than its `S`): span four, residues 1 at `S` and 2 at `A`."""
    one = phases.critical_reading(Grammar.from_text('S -> S S | S "x" | "a"'), np.array([0.25, 0.5, 0.25]))
    assert one.size_span == 1
    g = Grammar.from_text('S -> A A | "a"\nA -> S "x"')
    r = phases.critical_reading(g, np.array([0.5, 0.5, 1.0]))
    assert (r.size_span, r.size_residue.tolist(), r.period) == (4, [1, 2], 2)
    counts = Canonical(g)
    assert [n for n in range(1, 20) if counts.count(n)] == [1, 5, 9, 13, 17]


# ------------------------------------------------------- a law in any of the package's forms


def test_the_phases_read_a_law_in_every_form():
    g = binary()
    priced = g.price()
    want = phases.phase(g, priced.probabilities.array)
    rows, _ = scfg.recast(g, {"S": [0.5, 0.5]}, target=5.0)
    assert phases.phase(g, priced.probabilities).spectral_radius == want.spectral_radius
    assert phases.phase(g, rows).phase == "subcritical"
    assert phases.phase(g, {"S": [0.5, 0.5]}).phase == "critical"
    assert phases.phase(g, {("S", 0): 0.7, ("S", 1): 0.3}).phase == "supercritical"
    with pytest.raises(InvalidArgument, match=r"sums to 0\.9"):
        phases.phase(g, {"S": [0.5, 0.4]})


def test_a_rule_the_law_never_visits_needs_no_row():
    g = Grammar.from_text('S -> "a" | T\nT -> "b"')
    assert phases.phase(g, {"S": [1.0, 0.0]}).phase == "subcritical"
    with pytest.raises(InvalidArgument):
        phases.phase(g, {"S": [0.5, 0.5]})


@pytest.mark.parametrize("rule", [5, -1, True, 0.0])
def test_a_rule_index_is_one_of_the_rules(rule):
    g = binary()
    with pytest.raises(InvalidArgument):
        phases.generation_law(g, np.array([0.4, 0.6]), rule, 1)
    with pytest.raises(InvalidArgument):
        dial.perron_vectors(g, {"S": [0.5, 0.5]}, rule)


@pytest.mark.parametrize("n", [True, 1.0, -1])
def test_a_depth_is_a_whole_number(n):
    with pytest.raises(InvalidArgument):
        phases.generation_means(binary(), np.array([0.4, 0.6]), n)


def test_the_phase_never_forms_the_dense_mean_matrix(monkeypatch):
    sparse_only = linear.mean_matrix

    def mean_matrix(grammar, Q, sparse=False):
        assert sparse, "a dense matrix over every pair of rules"
        return sparse_only(grammar, Q, sparse=True)

    monkeypatch.setattr(linear, "mean_matrix", mean_matrix)
    g = Grammar.from_text('S -> A S | "a"\nA -> A "x" | "y"')
    report = phases.phase(g, {"S": [0.25, 0.75], "A": [0.5, 0.5]})
    assert report.spectral_radius == pytest.approx(0.5) and report.whole_radius == pytest.approx(0.5)


# -------------------------------------------------------- the window at the caller's own odds


@pytest.mark.parametrize("target", [None, 3.0, 20.0])
@pytest.mark.parametrize("method", ["topdown", "rejection"])
def test_the_own_odds_window_reads_the_callers_table(target, method):
    """`S -> S S | "a"` at (1/2, 1/2): sizes 1, 3, 5 have the masses 1/2, 1/8, 2/32, together 11/16, whatever the target;
    the window's density is 16/11, and weighting its draws back gives `P(|τ| = 1) = 1/2`."""
    o = Drawer.window_own_odds(binary(), {"S": [0.5, 0.5]}, 1, 5, target=target, method=method)
    draws = o.draws(4000, seed=3)
    assert [o.density(d) for d in draws[:20]] == pytest.approx([16 / 11] * 20, rel=1e-9)
    assert o.importance_weights(draws[:3]) == pytest.approx([11 / 16] * 3, rel=1e-9)
    # the draws of size 1 are 8/11 of the window: five standard errors of the mean of 11/16 · [size 1]
    assert abs(o.importance(lambda d: d.size == 1, draws) - 0.5) < 5 * 11 / 16 * math.sqrt(8 / 11 * 3 / 11 / 4000)
    seven = next(d for d in Canonical(binary()).uniform(7, 1, seed=0))
    assert o.log_density(seven) == -math.inf
    mass = o.law.state_mass()
    assert [mass[k] for k in range(1, 6)] == pytest.approx([1 / 2, 0, 1 / 8, 0, 1 / 16], rel=1e-9)
    assert 6 not in mass  # "six or more" is not read off the tilted pricing
    assert o.law.log_normaliser() == pytest.approx(math.log(11 / 16), rel=1e-9)


def test_the_own_odds_window_applies_the_callers_productions():
    """`D` never finishes, so `S -> D` is dropped inside: the draws, the event and the densities still speak of the
    caller's productions. Sizes 1, 2, 3 are "a", "ba", "bba", of masses 1/4, 1/16, 1/64."""
    g = Grammar.from_text('S -> D | "a" | "b" S\nD -> "d" D | "z"')
    table = {"S": [0.5, 0.25, 0.25], "D": [1.0, 0.0]}
    for method in ("topdown", "rejection"):
        o = Drawer.window_own_odds(g, table, 1, 3, method=method)
        for d, labels in o.draws(200, seed=1, labelled=True):
            assert all(node.production is g.production(*node.production.key) for node in d.nodes())
            assert d.text == "b" * (d.size - 1) + "a" and labels[0] == d.size
            assert o.density(d) == pytest.approx(64 / 21, rel=1e-9)
    once = Drawer.window_own_odds(g, table, 1, 3, event=ProductionCounter(("S", 2), 3, 1, 1))  # one use of "b" S
    drawn = once.draws(20, seed=2)
    assert {d.text for d in drawn} == {"ba"}
    assert once.density(drawn[0]) == pytest.approx(16.0, rel=1e-9)
    a, ba = Derivation(g.production("S", 1)), drawn[0]
    assert once.density(a) == 0.0 and once.density(ba) > 0
    z = Derivation(g.production("S", 0), (Derivation(g.production("D", 1)),))
    assert Drawer.window_own_odds(g, table, 1, 3).density(z) == 0.0  # of probability zero under the table


def test_the_own_odds_window_of_a_weight_table_has_no_density():
    o = Drawer.window_own_odds(binary(), {"S": [0.2, 3.0]}, 1, 5, reading="weights")
    d = o.draws(1, seed=1)[0]
    with pytest.raises(Refused, match="weights"):
        o.density(d)
    # the total weights of the sizes: 3, .2·9, 2·.04·27
    assert [o.law.state_mass()[k] for k in (1, 3, 5)] == pytest.approx([3.0, 1.8, 2.16], rel=1e-9)


def test_the_own_odds_window_derives_no_other_drawer():
    o = Drawer.window_own_odds(binary(), {"S": [0.5, 0.5]}, 1, 5)
    for derive in (lambda: o.window("height", 1, 2), lambda: o.reach("S", 1), lambda: o.quota([0.5, 0.5]),
                   lambda: o.coverage("S"), lambda: o.mixture(NodeCounter(3), {1: 1.0}), lambda: o.machine(None),
                   lambda: o.stratified(3, [0.5, 0.5]), lambda: o.paired(binary().price())):
        with pytest.raises(Refused, match="own odds"):
            derive()
    with pytest.raises(AttributeError):
        o.oracle()
    first, second = o.antithetic().draws(1, seed=1)[0]
    assert first.size in (1, 3, 5) and second.size in (1, 3, 5)


@pytest.mark.parametrize("a, b, cap", [(1.9, 5, None), (1, 5.9, None), (1, 5, 6.5), (True, 5, None)])
def test_the_window_reads_whole_sizes(a, b, cap):
    with pytest.raises(WrongType):
        Drawer.window_own_odds(binary(), {"S": [0.5, 0.5]}, a, b, cap)
    with pytest.raises(WrongType):
        own_odds_window(binary().price(), a, b, cap)
    assert own_odds_window(binary().price(), np.int64(1), np.int64(5)).kind == "mixture"


# ------------------------------------------------------------------ derivations of another grammar


def test_a_derivation_of_another_grammar_is_refused():
    """The two grammars number their productions alike; only the bodies differ."""
    g, h = Grammar.from_text('S -> "a"'), Grammar.from_text('S -> "b"')
    d, e = Derivation(g.production("S", 0)), Derivation(h.production("S", 0))
    assert d != e and len({d, e}) == 2 and Counter([d, e, d])[d] == 2
    assert d == Derivation(Grammar.from_text('S -> "a"').production("S", 0))
    assert log_probability(g.price(), d) == 0.0
    for read in (lambda: Canonical(g).rank(e), lambda: Canonical(g).index(e), lambda: log_probability(g.price(), e),
                 lambda: Drawer(g.price()).density(e)):
        with pytest.raises(InvalidArgument, match="another grammar"):
            read()


def test_the_index_counts_derivations_from_the_start():
    g = Grammar.from_text('S -> T "x" | "y"\nT -> "u" | "v"')
    c = Canonical(g)
    v = Derivation(g.production("T", 1))
    assert c.rank(v) == 1 and c.unrank(1, 1, "T") == v
    with pytest.raises(InvalidArgument, match="start"):
        c.index(v)
    with pytest.raises(InvalidArgument, match="start"):
        Drawer(g.price()).density(v)


# --------------------------------------------------------------------------- counts and positions


def test_sizes_and_positions_are_whole_numbers():
    c = Canonical(Grammar.from_text('S -> "a" S | "b"'))  # one derivation of each size
    assert c.count(0) == 0 and c.count(np.int64(3)) == 1
    for call in (lambda: c.count(-1), lambda: c.unrank(-1, 0), lambda: c.uniform(-1), lambda: c.uniform(2, -1)):
        with pytest.raises(InvalidArgument):
            call()
    for call in (lambda: c.count(1.0), lambda: c.at(1.5), lambda: c.unrank(3.0, 0), lambda: c.unrank(3, 0.0),
                 lambda: c.uniform(2, 1.5), lambda: c.at(True)):
        with pytest.raises(WrongType):
            call()
    for call in (lambda: c.at(-1), lambda: c.unrank(3, -1), lambda: c.unrank(3, 1), lambda: c.unrank(0, 0)):
        with pytest.raises(OutOfRange):
            call()


@pytest.mark.parametrize("order", ["canonical", "probability"])
def test_enumerate_reads_a_numpy_integer(order):
    g = binary()
    assert scfg.enumerate(g, np.int64(1), np.int64(2), order) == scfg.enumerate(g, 1, 2, order)
    with pytest.raises(WrongType):
        scfg.enumerate(g, 0, 1.5, order)
    with pytest.raises(InvalidArgument):
        scfg.enumerate(g, -1, 1, order)


def test_the_probability_order_leaves_the_recursion_limit():
    before = sys.getrecursionlimit()
    order = ProbabilityOrder.of(binary())
    assert len(order.first(3)) == 3 and sys.getrecursionlimit() == before
    with pytest.raises(Refused):
        ProbabilityOrder(binary().price(), max_size=2).first(5)
    assert sys.getrecursionlimit() == before


def test_a_negative_seed_is_refused():
    with pytest.raises(InvalidArgument, match="seed"):
        count_generator(-1, 0)


def test_a_block_table_has_no_negative_sizes():
    tables = counting.blocks.BlockTables(binary(), P=np.array([0.5, 0.5]), horizon=3)
    with pytest.raises(OutOfRange):
        tables.table("S", -1)


# ------------------------------------------------------------------------ the size tables of a law


def test_the_size_tables_read_a_law_that_finishes():
    """At (1/2, 1/2) `P(|τ| ≥ 2) = 1/2`; at (7/10, 3/10) the derivations finish with probability 3/7 and the tables,
    whose tail is one minus what is tabulated, do not apply."""
    g = binary()
    assert counting.SizeTables.of_law(g, np.array([0.5, 0.5]), 200).mass_tail("S", 2) == pytest.approx(0.5, rel=1e-9)
    with pytest.raises(Refused, match="supercritical") as refusal:
        counting.SizeTables.of_law(g, np.array([0.7, 0.3]), 30)
    assert refusal.value.spectral_radius == pytest.approx(1.4)
    for law in ([0.1, 0.3], [NAN, 0.5], [1.0, 0.0], [1.0]):
        with pytest.raises(InvalidArgument):
            counting.SizeTables.of_law(g, np.array(law), 30)


# ---------------------------------------------------------- numbers that are none, and kept arrays


def test_nan_is_never_read_as_not_given():
    g = binary()
    for shares in (np.array([NAN, 1.0]), {"S": [NAN, NAN]}, {("S", 0): NAN, ("S", 1): 1.0}):
        with pytest.raises(InvalidArgument, match="NaN"):
            g.price(shares=shares)
    with pytest.raises(InvalidArgument, match="NaN"):
        g.price().recharge(np.array([NAN, 1.0]))
    with pytest.raises(InvalidArgument, match="NaN"):
        chart.per_rule(g, {"S": NAN}, "targets")
    with pytest.raises(InvalidArgument):
        dial.wall_shares(g, {"S": [0.5, 0.5]}, np.array([NAN]))
    with pytest.raises(InvalidArgument):
        phases.generation_function(g, np.array([0.5, 0.5]), np.array([NAN]), 2)
    with pytest.raises(InvalidArgument):
        phases.yaglom_transform(g, np.array([0.5, 0.5]), 3, 1.0, [NAN])


@pytest.mark.parametrize("bad", [NAN, math.inf])
def test_a_named_law_reads_only_minus_infinity_as_zero_weight(bad):
    g, gamma = binary(), np.ones(2)
    with pytest.raises(InvalidArgument, match="log-weight"):
        named.install_named_law(g, np.array([bad, 0.0]), gamma)
    with pytest.raises(InvalidArgument):
        named.log_tree_total(g, np.array([bad, 0.0]))
    with pytest.raises(InvalidArgument, match="charge"):
        named.install_named_law(g, np.log([0.3, 0.7]), np.array([bad, 1.0]))
    assert named.install_named_law(g, np.array([-math.inf, 0.0]), gamma).kept.tolist() == [1]


def test_an_array_handed_over_is_the_readings_own():
    g = binary()
    values = np.array([2.0])
    kept = chart.per_rule(g, values, "targets")
    law = np.array([0.4, 0.6])
    tables = counting.SizeTables.of_law(g, law, 4)
    quotas, factor = [0.5, 0.5], {1: 1.0}
    quota, mixture = Quota(quotas), Mixture(NodeCounter(3), factor)
    values[0], law[:], quotas[0], factor[1] = 7.0, 0.5, 9.0, 5.0
    assert kept[0] == 2.0 and tables.probabilities.tolist() == [0.4, 0.6]
    assert quota.vector().tolist() == [0.5, 0.5] and mixture.vector().max() == 1.0


# ------------------------------------------------------------------------------------ files

ODD = ["x,y", "a]b", "a[b", "a=b", 'say "x"', "it's", "#", "a\u2028b", "\u2029", "\x85", "\n", "\r\n", "\\", "ε", "", "|",
       "\ud800", "😀", "\x0b", " "]


@pytest.mark.parametrize("odd", ODD, ids=ascii)
def test_odd_tokens_and_labels_read_back(odd, tmp_path):
    g = Grammar({"S": [((odd, Ref("S")), {"label": odd, "cost": 0.5}), (("b",), {"label": odd})]})
    for name in ("g.cfg", "g.json"):
        g.save(str(tmp_path / name))
        back = Grammar.load(str(tmp_path / name))
        assert back == g and back.production("S", 1).label == odd


@pytest.mark.parametrize("name", ["a\u2028b", "a\x85", "`", "a b", "ε", "start", "x>y"])
@pytest.mark.parametrize("start", ["first", "second"])
def test_names_and_the_start_read_back(name, start):
    """The start is not always the first rule, and a rule named `start` is not always the start."""
    g = Grammar({"first": [(Ref("second"), Ref(name)), ("a",)], "second": [(Ref("first"),), ("b",)], name: [("c",)]},
                start=start)
    assert Grammar.from_text(g.to_text()) == g and Grammar.from_json(g.to_json()) == g


def test_the_text_form_names_a_start_that_is_not_first():
    g = Grammar.from_text('%start T\nS -> T | "a"\nT -> S "x" | "b"')
    assert g.start == "T" and g.rules[0] == "S"
    assert Grammar.from_text(g.to_text(), start="S").start == "S"
    for text in ('%start\nS -> "a"', '%start S\n%start S\nS -> "a"', 'S -> %start "a"'):
        with pytest.raises(GrammarError, match="line"):
            Grammar.from_text(text)


@pytest.mark.parametrize("name", ["<a>", "<<a>>"])
def test_a_name_json_cannot_carry_is_refused(name):
    g = Grammar({name: [("x",)]})
    with pytest.raises(GrammarError, match="read back"):
        g.to_json()
    assert Grammar.from_text(g.to_text()) == g


@pytest.mark.parametrize("text, line", [('S -> "a"\nT -> "\\x"', 2), ('S -> "a" [cost=abc]', 1),
                                        ('S -> "a" [label="\\x"]', 1), ('S -> "a" [size=3]', 1)])
def test_a_text_that_cannot_be_read_names_its_line(text, line):
    with pytest.raises(GrammarError, match=f"line {line}"):
        Grammar.from_text(text)


@pytest.mark.parametrize("text", ["[1]", "{", '{"<S>": "ab"}', '{"<S>": [3]}', '{"<S>": [["a"]], "<S>": [["b"]]}',
                                  '{"<S>": [[["a"], {"cost": "x"}]]}'])
def test_a_json_that_is_no_grammar_is_a_grammar_error(text):
    with pytest.raises(GrammarError):
        Grammar.from_json(text)


# -------------------------------------------------------------------------------- what is said


def test_recast_says_what_it_did_to_a_weighted_grammar():
    _, plain = scfg.recast(binary(), {"S": [0.2, 0.5]}, reading="weights")
    assert "weighted grammar" in plain.change and "subcritical law" not in plain.change
    g, law = stuck_on_a_cycle()
    _, dropped = scfg.recast(g, law, reading="weights")
    assert "weighted grammar" in dropped.change and "dropped" in dropped.change


def test_recast_reports_the_target_and_the_size_reached():
    """`S -> S S | "a"` at (1/2, 1/2): the expected size at `x` is `1/√(1 − x²)`, whose step between neighbouring doubles
    near `x = 1` is what keeps a size of a million from being met."""
    _, report = scfg.recast(binary(), {"S": [0.5, 0.5]}, target=1e6)
    x = Fraction(report.x)
    assert report.size_target == 1e6
    assert report.expected_size == pytest.approx(1 / math.sqrt(1 - x * x), rel=1e-3)
    assert report.target_miss == pytest.approx(abs(report.expected_size - 1e6) / 1e6)
    assert 0 < report.target_miss < 1e-2
    _, near = scfg.recast(binary(), {"S": [0.5, 0.5]}, target=5.0)
    assert near.target_miss < 1e-12
    _, exact = scfg.recast(binary(), {"S": [0.4, 0.6]})
    assert exact.size_target is None and exact.target_miss == 0.0


def test_the_reach_law_says_it_has_no_closed_form():
    law = Drawer(binary().price()).reach("S", 1).law
    with pytest.raises(Refused, match="log_density"):
        law.divergence()


def test_perplexity_is_per_sentence():
    """`S -> "a" S | "b"` at (1/2, 1/2): "a a b" has probability 1/8, so the figure per sentence is 8 and per token 2."""
    g = Grammar.from_text('S -> "a" S | "b"')
    p = g.import_probabilities({"S": [0.5, 0.5]})
    sentence = ["a", "a", "b"]
    assert parsing.perplexity(p, [sentence]) == pytest.approx(8.0)
    assert math.exp(parsing.surprisal(p, sentence) / len(sentence)) == pytest.approx(2.0)
    with pytest.raises(InvalidArgument):
        parsing.perplexity(p, [])


def test_a_refusal_speaks_to_its_reader():
    """The item of the book stays in the message, the name of its proof does not."""
    g = binary()
    messages = []
    for table in ([0.5, 0.5], [0.7, 0.7]):
        with pytest.raises(Refused) as refusal:
            named.install_named_law(g, np.log(table), np.ones(2))
        messages.append(str(refusal.value))
    for ask in (Drawer(g.price()).reach("S", 1)._door_share_vector,):
        with pytest.raises(NotFormed) as refusal:
            ask()
        messages.append(str(refusal.value))
    assert all("PricedGrammars." not in m for m in messages) and all("(I.35" in m for m in messages[:2])


def test_json_is_json():
    g = Grammar({"S": [((Ref("S"), "a"), {"label": ""}), ("b",)]})
    assert json.loads(g.to_json()) == {"<S>": [[["<S>", "a"], {"label": ""}], ["b"]]}


def test_a_name_with_a_newline_goes_through_json():
    g = Grammar({"a\nb": [(Ref("a\nb"), "x"), ("y",)]})
    assert Grammar.from_json(g.to_json()) == g
    with pytest.raises(GrammarError):
        g.to_text()


def test_the_other_counts_are_whole_numbers():
    tables = counting.SizeTables.of_law(binary(), np.array([0.4, 0.6]), 4)
    for call in (lambda: tables.heavy_mass(3.0, 0.5), lambda: ProbabilityOrder.of(binary()).first(1.5),
                 lambda: Quota({1.5: 1.0}, 2).vector(), lambda: scfg.draw.Window("height", 1, 2.5)):
        with pytest.raises(WrongType):
            call()
    assert tables.heavy_mass(np.int64(3), 0.5) == pytest.approx(1.0)  # one derivation of size 3


def test_the_piece_charge_reads_a_derivation_of_its_grammar():
    g = Grammar.from_text('S -> "a"')
    other = Derivation(Grammar.from_text('S -> "b"').production("S", 0))
    priced = g.price()
    assert scfg.cut.piece_charge(priced, Derivation(g.production("S", 0))) == pytest.approx(1.0)
    with pytest.raises(InvalidArgument, match="another grammar"):
        scfg.cut.piece_charge(priced, other)


# ------------------------------------------------------------------------ wide windows at the caller's odds


def catalan(k):
    return math.comb(2 * k, k) // (k + 1)


def window_masses(b, up=Fraction(1, 2)):
    """On `S -> S S | "a"` at `(up, 1 - up)` the mass of size `2k + 1` is `C_k up^k (1 - up)^(k + 1)`: exact fractions."""
    return {2 * k + 1: catalan(k) * up**k * (1 - up) ** (k + 1) for k in range((b + 1) // 2)}


@pytest.mark.parametrize("event", [None, ProductionCounter(production=("S", 1), cap=3, lo=1, hi=3)])
def test_a_wide_window_keeps_the_small_sizes_at_every_tilt(event):
    """At the size target 1.01 the tilt is `x ≈ 0.14`: over the sizes 1 to 401 the factor `x^(-k)` spans 340 orders of
    magnitude, and one node still has its share of the window."""
    masses = window_masses(401)
    drawer = Drawer.window_own_odds(binary(), [0.5, 0.5], 1, 401, target=1.01, event=event)
    whole = float(sum(masses.values()))
    assert drawer.density(Canonical(binary()).at(0)) == pytest.approx(1 / whole, rel=1e-9)
    assert Counter(d.size for d in drawer.draws(100, seed=1))[1] == pytest.approx(100 * 0.5 / whole, abs=25)
    if event is None:
        assert drawer.law.start_law()[1] == pytest.approx(0.5 / whole, rel=1e-9)


def test_the_window_masses_of_large_sizes_are_read_in_logarithms():
    """Twenty-six letters: the default tilt puts the tilted mass of the size 599 below the smallest double, while
    its mass under the caller's law is `C_299 / 2^599`, 5.4e-5."""
    letters = " | ".join(f'"{chr(c)}"' for c in range(97, 123))
    g = Grammar.from_text(f"S -> S S | {letters}")
    law = Drawer.window_own_odds(g, [0.5] + [0.5 / 26] * 26, 1, 601).law
    masses, whole = law.state_mass(), window_masses(601)
    for n in (1, 301, 501, 599):
        assert masses[n] == pytest.approx(float(whole[n]), rel=1e-9)
    assert law.start_law()[1] == pytest.approx(0.5 / float(sum(whole.values())), rel=1e-9)


def test_a_mixture_takes_the_logarithms_of_its_factor():
    """`w = (1, e^-800, e^-801)` on the sizes one, two and at least three: given that the size is at least two, the
    weights are `1 : e^-1`, whatever the scale."""
    p = Grammar.from_text('S -> "a" S | "b"').price()
    logs = Drawer(p, Mixture(NodeCounter(3), log_factor=[-math.inf, -800.0, -801.0]))
    plain = Drawer(p, Mixture(NodeCounter(3), [0.0, 1.0, math.exp(-1)]))
    assert logs.law.start_law() == pytest.approx(plain.law.start_law(), rel=1e-12)
    assert min(d.size for d in logs.draws(50, seed=1)) >= 2
    with pytest.raises(InvalidArgument, match="one of them"):
        Mixture(NodeCounter(2), [1, 1], log_factor=[0, 0])
    with pytest.raises(InvalidArgument):
        Mixture(NodeCounter(2), log_factor=[0.0, NAN])


def test_the_reach_ratio_of_a_deep_derivation():
    """The rows of `S` that can reach `T` have the mass 0.002: at the budget 150, a chain of 150 of them followed by
    `S -> "b"` has the ratio `0.002^-150`, past the largest double."""
    g = Grammar.from_text('S -> S "x" | T | "b"\nT -> "t"')
    p = g.import_probabilities({"S": [0.001, 0.001, 0.998], "T": [1.0]})
    chain = Derivation(g.production("S", 2))
    for _ in range(150):
        chain = Derivation(g.production("S", 0), (chain,))
    assert Drawer(p).reach("T", 150).log_density(chain) == pytest.approx(-150 * math.log(0.002), rel=1e-12)
    assert Drawer(p).reach("T", 151).log_density(chain) == -math.inf  # the label is still pending at `S -> "b"`


# ------------------------------------------------------------------------ laws that rarely finish


@pytest.mark.parametrize("eps", [1e-8, 1e-12, 1e-20])
def test_a_rule_that_rarely_finishes_keeps_the_digits_of_its_probability(eps):
    """`q_T = eps + (1 - eps) q_T^2` has the least root `eps / (1 - eps)`, so given finishing `T -> T T` has the
    probability `(1 - eps) q_T = eps` and `T -> "a"` the rest; `q_S = (1 + q_T) / 2`."""
    g, law = Grammar.from_text('S -> T | "s"\nT -> T T | "a"'), [0.5, 0.5, 1 - eps, eps]
    q = eps / (1 - eps)
    assert finishing.finishing_probabilities(g, np.array(law)) == pytest.approx([(1 + q) / 2, q], rel=1e-14)
    assert phases.phase(g, np.array(law)).finishing[1] == pytest.approx(q, rel=1e-14)
    rows, report = g.recast(np.array(law))
    assert rows.array == pytest.approx([q / (1 + q), 1 / (1 + q), eps, 1 - eps], rel=1e-14)
    assert report.row_error < 1e-14 and "supercritical" not in report.change
    assert g.import_probabilities(rows).probabilities.array == pytest.approx(rows.array, rel=1e-12)


def test_the_uniform_rows_of_a_real_grammar_are_recast_to_a_law():
    g = Grammar.load(pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real" / "python.json")
    rows, report = g.recast(1.0 / g.n[g.prod_rule])
    assert report.finishing_probability < 1 and report.row_error < 1e-12
    assert g.import_probabilities(rows).expected_size() == pytest.approx(report.expected_size, rel=1e-9)


def test_a_critical_law_that_may_never_finish_is_not_called_supercritical():
    g = Grammar.from_text('S -> A | "b"\nA -> A "x" | "c"')
    law = {"S": [0.5, 0.5], "A": [1.0, 0.0]}
    assert phases.phase(g, law).phase == "critical"
    assert g.recast(law)[1].change.startswith("the exact reading of a law that may never finish")


# ------------------------------------------------------------------------ weights near the ends of the doubles


@pytest.mark.parametrize("w", [1e-300, 1e-150, 1e-3, 1.0, 1e100, 1e200, 1e300])
def test_the_radius_of_convergence_at_every_scale_of_the_weights(w):
    """`Z = x w (Z^2 + 1)` has a finite solution up to `x = 1 / (2 w)`; at the size target 3 the rows are
    `(1/3, 2/3)` (`n = 1 + 2 P(S S) n`), whatever `w`."""
    rows, report = binary().recast([w, w], reading="weights", target=3)
    assert report.radius == pytest.approx(0.5 / w, rel=1e-8, abs=0)
    assert report.radius_bracket.lo_certified and report.radius_bracket.hi_certified
    assert rows.array == pytest.approx([1 / 3, 2 / 3], rel=1e-9)


def test_a_reading_below_the_smallest_double_is_refused():
    """The law of the weights `(1e-200, 1e-200)` gives `S -> S S` the probability `1e-400`: no row of doubles holds it,
    and a zero there would drop the production."""
    for call in (binary().recast, binary().import_probabilities):
        with pytest.raises(Refused, match="smallest double"):
            call([1e-200, 1e-200], reading="weights")


# ------------------------------------------------------------------------ searches, orders and tables


def test_a_probability_order_continues_after_a_refusal():
    p = Grammar.from_text('S -> S S | "a" | "b"').price()
    best = ProbabilityOrder(p).first(120)
    exact = sorted(-log_probability(p, d) for d in scfg.enumerate(p.grammar, 0, 2000))[:120]
    assert [-log_probability(p, d) for d in best] == pytest.approx(exact, abs=1e-8)
    continued = 0
    for memory in np.linspace(1e4, 4e5, 40):
        order = ProbabilityOrder(p, max_memory=memory)
        try:
            order.first(120)
        except Refused:
            order.max_memory = 2**32
            assert order.first(120) == best
            continued += 1
    assert continued > 5


def test_a_refused_size_leaves_no_entry_in_the_block_tables():
    g = Grammar.from_text('S -> S S | "a" | "b"')
    P = np.array([0.3, 0.3, 0.4])
    tables = counting.blocks.BlockTables(g, P, horizon=0, max_blocks=2)
    with pytest.raises(Refused):
        tables.extend(9)
    tables.max_blocks = 256
    tables.extend(9)
    whole = counting.blocks.BlockTables(g, P, horizon=9)
    assert [tables.table("S", n) for n in range(10)] == [whole.table("S", n) for n in range(10)]


@pytest.mark.parametrize("order", ["canonical", "probability"])
def test_an_enumeration_stops_where_the_derivations_end(order):
    g = Grammar.from_text('S -> A A | "x"\nA -> "a" | "b"')  # 1 + 2 * 2 derivations
    assert len(scfg.enumerate(g, 0, 10, order)) == 5 and len(scfg.enumerate(g, 3, 10, order)) == 2
    assert scfg.enumerate(g, 7, 3, order) == ()
    with pytest.raises(OutOfRange):
        Canonical(g).at(5)


def test_the_search_limits_of_the_probability_order():
    p = Grammar.from_text('S -> "a"').price()
    assert len(ProbabilityOrder(p, max_size=1).first(2)) == 1  # the one derivation has size 1
    halves = Grammar.from_text('S -> "a" S | "b"').import_probabilities([0.5, 0.5])
    with pytest.raises(Refused, match=r"beyond that size is 0\.5"):  # P(size > 1) = 1/2
        ProbabilityOrder(halves, max_size=1).first(5)
    for limit in ({"max_size": 0}, {"max_memory": NAN}, {"max_seconds": NAN}):
        with pytest.raises(InvalidArgument):
            ProbabilityOrder(p, **limit)
    order = ProbabilityOrder(p, max_seconds=1e-9)
    order.max_seconds = None  # no limit is left from the first one
    assert len(order.first(1)) == 1


def test_a_size_tail_starts_at_a_size():
    tables = counting.SizeTables.of(binary().price(), 20)
    assert tables.mass_tail("S", 0) == pytest.approx(1.0) and tables.mass_tail("S", 1) == pytest.approx(1.0)
    for call in (lambda: tables.mass_tail("S", -1), lambda: tables.log_mass_tails(-2), lambda: tables.mass2_tail("S", -1),
                 lambda: tables.masses.log_sum("S", -3, 5), lambda: tables.masses.partial_sum("S", -1)):
        with pytest.raises(OutOfRange):
            call()
    with pytest.raises(scfg.UnknownName):
        tables.log_mass("Z")


def test_the_largest_size_is_exact_past_64_bits():
    """`R_i -> R_(i+1) R_(i+1)`: the one derivation from `R_0` is the full binary tree of `2^81 - 1` nodes."""
    rules = {f"R{i}": [(Ref(f"R{i + 1}"), Ref(f"R{i + 1}"))] for i in range(80)} | {"R80": [("a",)]}
    assert counting.largest_sizes(Grammar(rules))[0] == 2**81 - 1
    assert Canonical(Grammar(rules)).largest_size == 2**81 - 1


# ------------------------------------------------------------------------ derivations and the text form


@pytest.mark.parametrize("n", [400, 20_000])
def test_a_deep_derivation_is_copied_and_pickled(n):
    g = Grammar.from_text('S -> "a" S | "b"')
    d = scfg.derivation.assemble(g.productions, [0] * (n - 1) + [1])
    assert copy.deepcopy(d) == d and pickle.loads(pickle.dumps(d)) == d
    labelled = Drawer(g.price()).window("height", 1, 3).draw(1, labelled=True)
    for back in (copy.deepcopy(labelled), pickle.loads(pickle.dumps(labelled))):
        assert back == labelled and back.labels == labelled.labels


def test_the_picture_of_a_derivation_stops_where_asked():
    g = Grammar.from_text('S -> "a" S | "b"')
    d = scfg.derivation.assemble(g.productions, [0] * 9 + [1])
    assert d.tree(3).splitlines()[:3] == d.tree().splitlines()[:3] and d.tree(3).splitlines()[3] == "… (7 more nodes)"
    assert d.tree(10) == d.tree() and len(d.tree().splitlines()) == 10
    with pytest.raises(InvalidArgument):
        d.tree(0)


def test_an_attribute_is_given_once():
    with pytest.raises(GrammarError, match="line 2: the attribute cost is given twice"):
        Grammar.from_text('S -> A\nA -> "a" [cost=1, cost=2]')


# ------------------------------------------------------------------------ long cycles and long sentences


def test_the_perron_readings_of_a_long_cycle():
    """`R_i -> R_(i+1)` with probability `a_i`, else stop: the radius is the geometric mean `ρ` of the `a_i`, and the
    right vector steps by `v_(i+1) / v_i = ρ / a_i`."""
    n = 1000
    a = np.random.default_rng(0).uniform(0.05, 0.95, n)
    g = Grammar({f"R{i}": [(Ref(f"R{(i + 1) % n}"),), ("x",)] for i in range(n)})
    law = np.ravel(np.column_stack([a, 1 - a]))
    rho = math.exp(math.fsum(np.log(a)) / n)
    log_v = np.concatenate([[0.0], np.cumsum(math.log(rho) - np.log(a[:-1]))])
    v = np.exp(log_v - log_v.max())
    read = dial.perron_vectors(g, law, "R0")
    assert read.radius == pytest.approx(rho, rel=1e-13)
    assert read.right == pytest.approx(v / v.sum(), rel=1e-10, abs=0)
    assert read.left * read.right == pytest.approx(np.full(n, 1 / n), rel=1e-10)  # u_i v_i is constant on a cycle
    assert dial.radius(g, law) == pytest.approx(rho, rel=1e-13)
    assert phases.phase(g, law).spectral_radius == pytest.approx(rho, rel=1e-13)
    assert g.recast(law)[1].spectral_radius == pytest.approx(rho, rel=1e-13)


def test_the_surprisal_of_a_long_ambiguous_sentence():
    """`a^40` has `C_39` parses, each of the probability `P(S S)^39 P(a)^40`."""
    p = binary().import_probabilities([0.4, 0.6])
    exact = -(math.log(catalan(39)) + 39 * math.log(0.4) + 40 * math.log(0.6))
    assert parsing.surprisal(p, ["a"] * 40) == pytest.approx(exact, rel=1e-12)
    assert parsing.recognised(p, ["a"] * 40) and not parsing.recognised(p, ["b"])


def test_the_surprisal_and_the_perplexity_on_a_real_grammar():
    """The mass of a sentence is the sum over its parses, here all of them, each read off the rows."""
    p = Grammar.load(pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real" / "python.json").price()
    words = [w for w in {d.tokens: None for d in p.sample(3000, seed=1)} if 8 <= len(w) <= 14]
    words = [w for w in words if parsing.parse_count(p, w) <= 50][:3]
    exact = [-math.log(math.fsum(math.exp(log_probability(p, d)) for d in parsing.k_best_parses(p, w, 50))) for w in words]
    assert len(words) == 3
    assert [parsing.surprisal(p, w) for w in words] == pytest.approx(exact, rel=1e-9)
    assert parsing.perplexity(p, words) == pytest.approx(math.exp(sum(exact) / 3), rel=1e-8)
    assert all(parsing.recognised(p, w) for w in words)


def test_the_readings_take_a_record_that_carries_a_pricing():
    change = Grammar.from_text('S -> A S | "b"\nA -> "a" | "c"').price().annotate({"A": 2})
    p = change.priced
    d = Drawer(change).draw(5)
    assert d == Drawer(p).draw(np.random.default_rng(5))
    assert log_probability(change, d) == log_probability(p, d)
    assert scfg.sample.sample(change, 3, seed=1) == scfg.sample.sample(p, 3, seed=1)
    assert ProbabilityOrder(change).first(3) == ProbabilityOrder(p).first(3)
    assert Canonical(change).at(2) == Canonical(p.grammar).at(2)
    assert counting.SizeTables.of(change, 4).log_mass("S") == pytest.approx(counting.SizeTables.of(p, 4).log_mass("S"))


def test_a_nan_is_refused_by_every_reading():
    g, p = binary(), binary().price()
    d = Drawer(p).draw(1)
    for call in (lambda: counting.SizeStrata(g, [NAN, 1.0], exact=False, horizon=3),
                 lambda: counting.SizeTables.of(p, 3).cross([NAN, 1.0]),
                 lambda: counting.SizeTables.of(p, 3).heavy_mass(3, 0.5, slack=NAN),
                 lambda: counting.blocks.BlockTables(g, [NAN, 1.0], 3),
                 lambda: finishing.complement_iterate(g, [NAN, 1.0], [1.0]),
                 lambda: finishing.complement_iterate(g, [1.0], [1.0]),
                 lambda: dial.thinned_skeleton(g).lift([NAN, 1.0]),
                 lambda: d.accumulated_charge({("S", 0): NAN, ("S", 1): NAN}),
                 lambda: Drawer(p).importance(lambda tau: NAN, [d])):
        with pytest.raises(InvalidArgument):
            call()


# ------------------------------------------------------------------------------ laws within a rounding of critical


@pytest.mark.parametrize("gap", [1e-12, 1e-13, 1e-14, 2**-53, 0.0, -(2**-52), -1e-15, -1e-13])
def test_the_phase_of_a_law_within_a_rounding_of_critical(gap):
    """`S -> S S | "a"` with `P(S -> S S) = 1/2 − gap` finishes with probability one exactly when that is at most a half,
    and its expected size is finite exactly when it is below: both are read off the doubles as they are stored."""
    g = binary()
    a = 0.5 - gap
    law = [a, 1.0 - a]
    split = Fraction(a) / (Fraction(a) + Fraction(1.0 - a))
    report = phases.phase(g, law)
    assert report.certified
    assert report.finishes_with_probability_one is (split <= Fraction(1, 2))
    assert report.expected_size_finite is (split < Fraction(1, 2))


def test_a_verdict_the_computation_does_not_settle_is_none(monkeypatch):
    """With the exact arithmetic switched off the doubles alone do not tell which side of critical the law is on."""
    monkeypatch.setattr(phases, "EXACT_RULES", 0)
    a = 0.5 + 2**-52
    report = phases.phase(binary(), [a, 1.0 - a])
    assert not report.certified
    assert report.finishes_with_probability_one is None and report.expected_size_finite is None


@pytest.mark.parametrize("gap", [1e-13, 1e-14])
def test_a_law_just_below_critical_is_not_called_critical(gap):
    """Its expected size `1/(2 gap)` is finite, and past what the solve certifies: that is `Undecided`, with the radius
    reached; at and past one half the size is infinite, and the refusal says so."""
    g = binary()
    a = 0.5 - gap
    with pytest.raises(Undecided) as error:
        g.import_probabilities({"S": [a, 1.0 - a]})
    assert error.value.spectral_radius == pytest.approx(1 - 2 * gap, abs=1e-15)
    for b in (0.5, 0.5 + gap):
        with pytest.raises(Refused) as refusal:
            g.import_probabilities({"S": [b, 1.0 - b]})
        assert not isinstance(refusal.value, Undecided)


def test_the_conditioned_law_of_a_law_that_never_finishes():
    """`P(S -> S S) = 1`: there is no finishing derivation to condition on, so no conditioned law either."""
    reading = phases.supercritical_reading(binary(), [1.0, 0.0])
    assert reading.finishing.tolist() == [0.0]
    assert np.all(np.isnan(reading.conditioned_law)) and math.isnan(reading.conditioned_radius)


@pytest.mark.parametrize("gap, size", [(0.1, 5.0), (0.0, math.inf), (-0.1, math.inf)])
def test_the_expected_size_a_recast_starts_from(gap, size):
    """`1/(1 − 2a)` nodes below one half, infinitely many at and past it."""
    _, table = scfg.recast(binary(), {"S": [0.5 - gap, 0.5 + gap]}, target=3.0)
    assert table.expected_size_before == pytest.approx(size, rel=1e-9)


def test_the_ledger_of_a_target_near_the_law():
    """One node from `S -> A | "a"` and `A -> "b"`: moving its mean size by `δ` costs `δ²/(2 Var)` nats to the first
    order, `Var = 1/4` at two equal chances."""
    g = Grammar.from_text('S -> A | "a"\nA -> "b"')
    move = scfg.recast(g, {"S": [0.5, 0.5], "A": [1.0]}, target=1.5 + 1e-9)[1].move_to_target()
    assert move.ledger.sum() == pytest.approx(2e-18, rel=1e-6, abs=0)

