"""What a conditioned drawer answers: one condition at a time, the size window, its law read off its own tables, the
memory its tables may take, what it hands back.

The right values are enumerated (every derivation of a finite window, its probability the product of its rows) or worked
out by hand beside the test.
"""

import copy
import math
import pathlib
import pickle
import time
from collections import Counter

import numpy as np
import pytest
from structure_oracle import height, probability, upto, uses

import scfg
from scfg import Drawer, InvalidArgument, Refused, WrongType
from scfg.draw import ConditionalLaw, own_odds_window
from scfg.structure import (
    Coverage,
    HeightAutomaton,
    HeightWindow,
    Law,
    NodeCounter,
    ProductAutomaton,
    SizeWindow,
    TokenAutomaton,
    Weighting,
    YieldAutomaton,
)
from scfg.sweep import Sweep

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEXT = 'S -> S S | R | "a"\nR -> "b"'
TWO = 'S -> S T | "a"\nT -> "b" | "c" S'


def priced(text=TEXT):
    return scfg.Grammar.from_text(text).price()


def given(p, kept, most):
    """`(ln of the total, {derivation: probability})` of the base's derivations of at most `most` nodes that `kept`
    keeps, normalised: the law given `kept`, where `kept` keeps none larger."""
    mass = {d: probability(p, d) for d in upto(p.grammar, most) if kept(d)}
    total = math.fsum(mass.values())
    return math.log(total), {d: m / total for d, m in mass.items()}


def conditioned(p):
    """A drawer of every kind that carries a condition."""
    d = Drawer(p)
    return {
        "count": d.window("count", 1, 2, production=("S", 1)), "height": d.window("height", 2, 3),
        "size": d.window("size", 2, 5), "size, by rejection": d.window("size", 2, 5, method="rejection"),
        "coverage": d.coverage("R"), "quota": d.quota([0.25, 0.25, 0.5]),
        "mixture": d.mixture(NodeCounter(4), {1: 1.0, 4: 3.0}), "reach": d.reach("R", 2),
        "machine": d.machine(Weighting.of_window(8, 3, 6, x=0.9)), "rejection": Drawer(p, HeightAutomaton(3)),
        "words": Drawer(p, YieldAutomaton(p.grammar, None, TokenAutomaton.token_window(2, 3))),
        "stage": Sweep(p, budget=0.3).stage(5).drawer, "complement": d.coverage("R").complement(),
    }


# -- one condition ----------------------------------------------------------------------------------------------------

def test_a_second_condition_is_refused_and_never_replaces_the_first():
    p = priced()
    for name, drawer in conditioned(p).items():
        for second in (lambda d: d.window("height", 1, 3), lambda d: d.window("size", 1, 3), lambda d: d.quota([1.0, 0.0]),
                       lambda d: d.reach("R", 1), lambda d: d.coverage("S"), lambda d: d.mixture(NodeCounter(3), {1: 1.0}),
                       lambda d: d.stratified(2, [1.0, 0.0])):
            with pytest.raises(Refused, match="already draws under a condition"):
                second(drawer)
        assert drawer.draws(1, seed=1), name  # the first is as it was
    with pytest.raises(Refused, match="already draws under a condition"):
        Drawer(p).coverage("R").machine(Weighting.size_tilt(0.9))


def test_the_ways_a_refused_second_condition_names_draw_given_both():
    """`S → S S | R | "a"` given the height 3 and an `R`: the sizes' law, enumerated (at most 2^3 − 1 nodes)."""
    p = priced()
    first, second = HeightWindow(3, 3), Coverage("R")
    _, law = given(p, lambda d: height(d) == 3 and uses(d, ("R", 0)), 7)
    want = Counter()
    for d, m in law.items():
        want[d.size] += m
    n = 4000
    c = p.constrain(first, shares=Law())
    both = c.priced.constrain(second, shares=Law())
    ways = {"by rejection": Drawer(p, ProductAutomaton(first, second)).draws(n, seed=1),
            "constrained twice": [c.record.product.forget(both.record.product.forget(d))
                                  for d in both.priced.sample(n, seed=2)]}
    for name, draws in ways.items():
        assert set(draws) <= set(law), name
        got = Counter(d.size for d in draws)
        for size, m in want.items():
            assert abs(got[size] / n - m) < 5 * math.sqrt(m * (1 - m) / n) + 1e-12, (name, size)
    # any condition on top of the first: here the size window [6, 8], one node more for the fresh start above
    over = [c.record.product.forget(d) for d in Drawer(c).window("size", 6, 8).draws(50, seed=3)]
    assert all(height(d) == 3 and 5 <= d.size <= 7 for d in over)


# -- the size window --------------------------------------------------------------------------------------------------

@pytest.mark.parametrize("text", [TEXT, TWO])
@pytest.mark.parametrize("method", ["topdown", "rejection"])
def test_a_size_window_draws_the_law_given_the_size(text, method):
    p = priced(text)
    drawer = Drawer(p).window("size", 3, 6, method=method)
    log_mass, law = given(p, lambda d: 3 <= d.size <= 6, 6)
    n = 4000
    got = Counter(drawer.draws(n, seed=5))
    assert set(got) <= set(law)
    for d, m in law.items():
        assert abs(got[d] / n - m) < 5 * math.sqrt(m * (1 - m) / n)
        assert drawer.log_density(d) == pytest.approx(-log_mass, abs=1e-12)
    small = next(d for d in upto(p.grammar, 2))
    assert drawer.log_density(small) == -math.inf
    assert drawer.law.divergence() == pytest.approx(-log_mass, abs=1e-12)
    assert drawer.law.expected_rejection_cost("draws") == pytest.approx(math.exp(-log_mass), rel=1e-12)
    outside = drawer.complement().draws(30, seed=1)
    assert all(not 3 <= d.size <= 6 for d in outside)


def test_a_size_window_says_what_it_does_not_take():
    p = priced(TWO)
    with pytest.raises(Refused, match="nodes, not tokens"):
        Drawer(priced('S -> A S | A\nA -> "a"')).window("size", 3, 3)  # sizes 2, 4, 6, …
    for wrong in (dict(cap=9), dict(production=("S", 0))):
        with pytest.raises(InvalidArgument):
            Drawer(p).window("size", 1, 4, **wrong)
    with pytest.raises(InvalidArgument):
        Drawer(p).window("width", 1, 4)


# -- the cost of a condition --------------------------------------------------------------------------------------------

def test_the_law_of_a_condition_is_read_off_the_drawers_own_tables():
    """The divergence from the caller's law is `−ln P(accepted)`, whichever condition: against the enumeration."""
    p = priced()
    d = Drawer(p)
    finite = {
        "height": (d.window("height", 2, 3), lambda t: 2 <= height(t) <= 3, 8),
        "size": (d.window("size", 2, 5), lambda t: 2 <= t.size <= 5, 5),
        "both": (Drawer(p, ProductAutomaton(SizeWindow(2, 5), Coverage("R"))),
                 lambda t: 2 <= t.size <= 5 and uses(t, ("R", 0)), 5),
    }
    a, r, _ = p.probabilities.array[:3]
    nodes = (1 + r) / (1 - 2 * a)  # E|τ| = 1 + 2 a E|τ| + r
    for name, (drawer, kept, most) in finite.items():
        log_mass, _ = given(p, kept, most)
        law = drawer.law
        assert law.divergence() == pytest.approx(-log_mass, abs=1e-12), name
        assert law.acceptance_probability() == pytest.approx(math.exp(log_mass), rel=1e-12)
        assert law.expected_rejection_cost("draws") == pytest.approx(math.exp(-log_mass), rel=1e-10)
        assert law.expected_rejection_cost() == pytest.approx(nodes * math.exp(-log_mass), rel=1e-10)
    # no "b" at all: s = a s² + (1 − a − r), so P(an R occurs) = 1 − s
    s = (1 - math.sqrt(1 - 4 * a * (1 - a - r))) / (2 * a)
    assert d.coverage("R").law.divergence() == pytest.approx(-math.log(1 - s), abs=1e-12)


def test_the_law_of_a_height_window_on_a_real_grammar_needs_no_product():
    """CONSTRAIN's product of the Java grammar with heights up to 30 is past its memory limit; the state masses are not."""
    java = scfg.Grammar.from_json((ROOT / "grammars" / "real" / "java.json").read_text()).price()
    window = Drawer(java).window("height", 1, 30)
    law = window.law
    assert law.divergence() == pytest.approx(-math.log(law.acceptance_probability()), abs=1e-12)
    assert ConditionalLaw(java, HeightWindow(1, 30)).divergence() == pytest.approx(law.divergence(), abs=1e-12)
    # against depth_limit's own recursion for P(height ≤ K)
    below = np.zeros(len(java.grammar.rules))
    for _ in range(30):
        through = [q * math.prod(below[java.grammar.rule_positions[s]] for s in prod.refs)
                   for q, prod in zip(java.probabilities.array, java.grammar.productions)]
        below = np.bincount(java.grammar.prod_rule, through, len(below))
    assert law.acceptance_probability() == pytest.approx(below[java.grammar.start_index], rel=1e-9)


def test_the_divergence_of_a_mixture_a_quota_and_an_own_odds_window():
    """`Σ_τ Q(τ) ln(Q(τ)/P(τ))`, summed over every derivation the law draws."""
    p = priced()
    d = Drawer(p)
    trees = {n: [t for t in upto(p.grammar, 5) if t.size == n] for n in range(1, 6)}
    mass = {n: math.fsum(probability(p, t) for t in trees[n]) for n in trees}

    def entropy(q):  # q: the law of the size, the base's odds within each
        return math.fsum(q[n] * math.log(q[n] / mass[n]) for n in q if q[n])

    q = {1: 0.25, 2: 0.25, 3: 0.5}
    quota = d.quota([0.25, 0.25, 0.5, 0.0])
    assert quota.law.divergence() == pytest.approx(entropy(q), abs=1e-12)
    weight = {2: 3.0, 4: 1.0}
    total = sum(weight[n] * mass[n] for n in weight)
    mixed = d.mixture(NodeCounter(5), weight)
    assert mixed.law.divergence() == pytest.approx(entropy({n: weight[n] * mass[n] / total for n in weight}), abs=1e-12)
    table = p.probabilities.array
    window = Drawer.window_own_odds(p.grammar, table, 2, 4)
    assert window.law.divergence() == pytest.approx(-math.log(mass[2] + mass[3] + mass[4]), abs=1e-9)
    with pytest.raises(Refused, match="no probability law"):
        Drawer.window_own_odds(p.grammar, table, 2, 4, reading="weights").law.divergence()


# -- the window at the caller's own odds, given an event -----------------------------------------------------------------

LOOP = '''S -> "." S | P S | ε
P -> "(" I ")"
I -> H | B U | B B M
H -> "." "." "." U
B -> "." B | P
U -> "." U | ε
M -> "." M | P M | ε'''


def words(g, lo, hi):
    return YieldAutomaton(g, None, TokenAutomaton.token_window(lo, hi))


def test_the_window_given_an_event_lists_what_a_derivation_can_attain():
    """Every weight one: each derivation of seven tokens in at most 16 nodes, alike, against their enumeration."""
    g = scfg.Grammar.from_text(LOOP)
    drawer = Drawer.window_own_odds(g, {r: [1.0] * len(g.rule(r)) for r in g.rules}, 1, 12, reading="weights",
                                    event=words(g, 7, 7))
    kept = [d for d in upto(g, 12) if len(d.tokens) == 7]
    assert drawer._log_window_mass() == pytest.approx(math.log(len(kept)), abs=1e-9)
    draws = Counter(drawer.draws(60 * len(kept), seed=2))
    assert set(draws) == set(kept)
    assert sum((n - 60) ** 2 / 60 for n in draws.values()) < len(kept) + 6 * math.sqrt(2 * len(kept))
    sizes = 12 * len(tuple(words(g, 7, 7).states))  # the states a table of every pair would run over, three references
    assert len(drawer.machine.e_kids) < sizes**2


def test_the_window_given_an_event_is_refused_past_its_memory_before_it_is_built():
    g = scfg.Grammar.from_text(LOOP)
    table = {r: [1.0] * len(g.rule(r)) for r in g.rules}
    began = time.perf_counter()
    with pytest.raises(Refused, match=r"lists \d+ transitions.* GiB .*max_memory"):
        Drawer.window_own_odds(g, table, 1, 40, reading="weights", event=words(g, 20, 20), max_memory=1e6)
    assert time.perf_counter() - began < 60
    p = priced()
    with pytest.raises(Refused, match="max_memory"):
        own_odds_window(p, 1, 9, event=Coverage("R"), max_memory=1000)
    with pytest.raises(Refused, match="max_memory"):
        Weighting.of_counter(400).product(p, max_memory=1e6)
    with pytest.raises(Refused, match="max_memory"):  # a caller's own weight: counted as it is listed
        Weighting(range(30), {0: 1.0}, lambda q, production, kids: 1.0).product(p, max_memory=1e6)
    assert own_odds_window(p, 1, 9, event=Coverage("R"), max_memory=None).draws(1, seed=1)[0].size <= 9


def test_the_tables_of_every_condition_have_a_limit():
    p = priced()
    for build in (lambda d: d.window("height", 1, 200), lambda d: d.coverage("R"), lambda d: d.quota([0.0] * 500 + [1.0]),
                  lambda d: d.mixture(NodeCounter(200), {5: 1.0}), lambda d: d.window("size", 1, 500)):
        with pytest.raises(Refused):
            build(Drawer(p, max_memory=1000))
    for wrong in (0, -1, math.nan):
        with pytest.raises(InvalidArgument):
            Drawer(p, max_memory=wrong)
    with pytest.raises(WrongType):
        Drawer(p, max_memory="4 GiB")


def test_what_an_own_odds_window_does_not_hand_back_is_a_package_error():
    """Both a `Refused` and an `AttributeError`: `except scfg.ScfgError` catches it, and `hasattr` answers False."""
    p = priced()
    drawer = Drawer.window_own_odds(p.grammar, p.probabilities.array, 1, 5, event=Coverage("R"))
    for name in ("law", "pricing"):
        for error in (Refused, AttributeError, scfg.ScfgError):
            with pytest.raises(error):
                getattr(drawer, name)
        assert not hasattr(drawer, name)
    log_mass, _ = given(p, lambda t: uses(t, ("R", 0)), 5)
    assert drawer.log_density(drawer.draws(1, seed=1)[0]) == pytest.approx(-log_mass, abs=1e-9)


# -- pickling ---------------------------------------------------------------------------------------------------------

def test_every_conditioned_drawer_pickles():
    p = priced()
    table = p.probabilities.array
    drawers = conditioned(p) | {
        "own odds": Drawer.window_own_odds(p.grammar, table, 1, 5),
        "own odds, an event": Drawer.window_own_odds(p.grammar, table, 1, 5, event=Coverage("R")),
        "own odds, part of the table": Drawer.window_own_odds(p.grammar, {"S": [0.4, 0.0, 0.6], "R": [1.0]}, 1, 5,
                                                             event=Coverage("S")),
        "quota machine": Drawer(p).machine(Weighting.of_quota(p, [0.5, 0.0, 0.5])),
        "reach machine": Drawer(p).machine(Weighting.of_reach(p, "R", 2)),
        "annotation": Drawer(p).machine(Weighting.of_annotation(p.grammar, {"S": 2})),
        "automaton": Drawer(p).machine(Weighting.of_automaton(Coverage("R"))),
        "coverage machine": Drawer(p).machine(Weighting.of_coverage("R")),
        "counter": Drawer(p).machine(Weighting.of_counter(4)), "size tilt": Drawer(p).machine(Weighting.size_tilt(0.9)),
        "mixture machine": Drawer(p).machine(Weighting.of_mixture(NodeCounter(3), {1: 1.0, 3: 2.0})),
    }
    drawers.pop("words")  # its token automaton holds a function of its own
    for name, drawer in drawers.items():
        want = drawer.draws(5, seed=4)
        for again in (pickle.loads(pickle.dumps(drawer)), copy.deepcopy(drawer)):
            assert again.draws(5, seed=4) == want, name
            assert again.log_density(want[0]) == pytest.approx(drawer.log_density(want[0]), abs=1e-12), name
