"""What the sweeps, the estimators and the moves do with odd input, and what a stage says of itself.

A value that is not a number is never read as "not given"; a wrong kind of argument says what to pass; a charge beside a
priced grammar is refused, whatever record carries the pricing; a stage that cannot meet its budget says so.
"""

import copy
import gc
import math
import pathlib
import pickle
import re
import warnings
import weakref
from decimal import Decimal, localcontext
from fractions import Fraction

import numpy as np
import pytest
from structure_oracle import height

import scfg
from scfg import InvalidArgument, WrongType
from scfg import estimation as E
from scfg import moves as M
from scfg.counting import SizeTables
from scfg.enumeration import Canonical
from scfg.moves import ceiling
from scfg.structure import Refinement
from scfg.sweep import Clock, EnumerationSweep, Laps, Sweep
from scfg.sweep import laps as L
from scfg.sweep.finite import Total, largest_size, least_size
from scfg.sweep.ramp import solve_ramp
from scfg.sweep.topdown import ClassTables, capped_convolution

ROOT = pathlib.Path(__file__).resolve().parent.parent
BRANCHING = 'S -> S S | "a"'
LIST = 'S -> "a" S | "b"'
MUTUAL = 'S -> "a" T | "b"\nT -> "c" S | "d" T T | "e"'
FINITE = 'S -> A A\nA -> B B | "x"\nB -> "y" | "z" C\nC -> "u" | "v"'


def grammar(text):
    return scfg.Grammar.from_text(text)


def real(name):
    return scfg.Grammar.from_json((ROOT / "grammars" / name).read_text())


# -- counts: not named is zero, not a number is refused ------------------------------------------------------

BAD_COUNTS = [math.nan, math.inf, -1.0]


@pytest.mark.parametrize("bad", BAD_COUNTS)
@pytest.mark.parametrize("read", [
    lambda g, c: E.visit_box(g, c, 0.05),
    lambda g, c: E.decide(g, c),
    lambda g, c: E.em_round(g.price(), c),
    lambda g, c: E.map_round(g.price(), c, 2.0),
    lambda g, c: E.expected_fit(g.price(), c),
    lambda g, c: E.count_system(g, np.ones(2), c),
    lambda g, c: E.offer(g.price(), c, g.price()),
], ids=["visit_box", "decide", "em_round", "map_round", "expected_fit", "count_system", "offer"])
def test_a_count_that_is_no_count_is_refused_by_name(read, bad):
    g = grammar(LIST)
    for counts in ([3, bad], {("S", 1): bad, ("S", 0): 3}, {"S": [3, bad]}):
        with pytest.raises(InvalidArgument, match=r"\('S', 1\)"):
            read(g, counts)


def test_a_production_not_named_was_applied_no_times():
    g = grammar(BRANCHING)
    named, whole = E.visit_box(g, {("S", 1): 40}, 0.05), E.visit_box(g, [0, 40], 0.05)
    for field in ("visits", "frequency", "radius", "low", "high"):
        np.testing.assert_array_equal(getattr(named, field), getattr(whole, field))
    # S -> S S | "a" at counts (0, 7): the shares are the counts' (all on "a"), Γ̄(S) = 1 at the unit charge
    fit = E.em_round(g.price(charge=scfg.UnitCharge()), {("S", 1): 7})
    assert fit.shares.array.tolist() == [0.0, 2.0] and fit.priced.solved_charge["S"] == 1.0


def test_the_box_reads_whole_numbers_of_expansions():
    g = grammar(BRANCHING)
    for counts in ([1e-3, 1e-3], [0.5, 3], [3, 1.25]):
        with pytest.raises(InvalidArgument, match="whole numbers"):
            E.visit_box(g, counts, 0.05)
    # a rounding of a whole number is that number: 0.3 · 4000 is 1200 up to one unit in the last place
    box = E.visit_box(g, np.array([1 - 0.7, 0.7]) * 4000, 0.05)
    assert box.visits.tolist() == [4000.0]
    # r = sqrt(ln(2 n v (v + 1)/δ) / 2v), n = 2 productions, v = 4000 (VI.D12), rounded outward
    r = math.sqrt(math.log(2 * 2 * 4000 * 4001 / 0.05) / 8000)
    assert r <= box.radius[0] <= r * (1 + 1e-9)


# -- a wrong kind of argument says what to pass ---------------------------------------------------------------


def _corners(g):
    return E.corner_operators(g, E.visit_box(g, [5] * len(g.productions), 0.05))


def _merge_at_a_text():
    two = grammar('S -> A A | A\nA -> "a" | "b" A').price().annotate({"A": 2})
    return E.mixture_merge(two.grammar.price(), Refinement.of(two), weights={"A_1": "x"})


def _wrong_kinds():
    g, other = grammar(MUTUAL), grammar(BRANCHING)
    p = g.price()
    D = p.sample(3, seed=1)
    return {
        "Sweep(base=the class)": (WrongType, r"FlatBase\(\)", lambda: Sweep(g, base=scfg.FlatBase)),
        "Sweep(base=a pricing)": (WrongType, "in place of the grammar", lambda: Sweep(g, base=p)),
        "Sweep(base=a name)": (WrongType, r"UnitBase\(\)", lambda: Sweep(g, base="flat")),
        "Laps(base=a pricing)": (WrongType, "in place of the grammar", lambda: Laps(g, base=p)),
        "Sweep(clock=8)": (WrongType, r"Clock\(n0=8\)", lambda: Sweep(g, clock=8)),
        "Laps(clock=8)": (WrongType, r"Clock\(n0=8\)", lambda: Laps(g, clock=8)),
        "Sweep(budget=None)": (WrongType, "budget", lambda: Sweep(g, budget=None)),
        "Sweep(budget=nan)": (InvalidArgument, "budget", lambda: Sweep(g, budget=math.nan)),
        "Laps(budget=nan)": (InvalidArgument, "budget", lambda: Laps(g, budget=math.nan)),
        "Sweep(eta=nan)": (InvalidArgument, "eta", lambda: Sweep(g, eta=math.nan)),
        "Laps(node_cap=nan)": (InvalidArgument, "node_cap", lambda: Laps(g, node_cap=math.nan)),
        "Sweep.draw(seed=-1)": (InvalidArgument, "seed", lambda: Sweep(g, budget=0.3).draw(3, seed=-1)),
        "Laps.draw(seed=-1)": (InvalidArgument, "seed", lambda: Laps(g, budget=0.3).draw(3, seed=-1)),
        "estimate(estimator=a name)": (WrongType, r"PlugIn\(", lambda: scfg.estimate(g, D, "plugin")),
        "estimate(estimator=the class)": (WrongType, r"PlugIn\(", lambda: scfg.estimate(g, D, E.PlugIn)),
        "estimate(corpus=3)": (WrongType, "iterable of derivations", lambda: scfg.estimate(g, 3)),
        "counts(a pricing)": (WrongType, r"p\.grammar", lambda: E.counts(p, D)),
        "em(expected_counts=3)": (WrongType, "count function", lambda: scfg.em(p, 3, 2)),
        "assemble([p])": (WrongType, "mapping", lambda: M.assemble([p])),
        "witness_share(another grammar)": (InvalidArgument, "skeleton", lambda: M.witness_share(g, other.price())),
        "shrink_bound(another grammar)": (InvalidArgument, "skeleton", lambda: M.shrink_bound(g, 0.5, other.price())),
        "charge_ceiling(a pricing)": (WrongType, r"p\.grammar", lambda: M.charge_ceiling(p)),
        "charge_ceiling(span=-1)": (InvalidArgument, "span", lambda: M.charge_ceiling(g, span=-1)),
        "decide(a pricing)": (WrongType, r"p\.grammar", lambda: E.decide(p, [1, 1, 1, 1, 1])),
        "to_logits(a grammar)": (WrongType, r"g\.price\(\)", lambda: M.to_logits(g)),
        "heavy_head(cap=1.5)": (WrongType, "cap", lambda: L.heavy_head(p, 0.1, 1.5)),
        "Ranges(3, 1)": (WrongType, "sequences", lambda: L.Ranges(3, 1)),
        "Laps(node_cap below the base)": (
            InvalidArgument, "expected nodes per draw of the law", lambda: Laps(
                other.import_probabilities({"S": [0.49, 0.51]}), budget=None, node_cap=10)),
        "Sweep(verify_least_frontier='no')": (
            WrongType, "verify_least_frontier", lambda: Sweep(g, verify_least_frontier="no")),
        "Sweep(max_memory=-1)": (InvalidArgument, "max_memory", lambda: Sweep(g, max_memory=-1)),
        "ForcedLaw(switch='no')": (WrongType, "switch", lambda: L.ForcedLaw(p, switch="no")),
        "ForcedLaw.log_mass(a text)": (WrongType, "Derivation", lambda: L.ForcedLaw(p).log_mass("a")),
        "ForcedLaw.powered_sum(a text)": (WrongType, "number", lambda: L.ForcedLaw(p).powered_sum("a")),
        "ForcedLaw.horizon_ceiling(a text)": (WrongType, "number", lambda: L.ForcedLaw(p).horizon_ceiling(0.9, "a")),
        "mix(coefficients of text)": (WrongType, "coefficient", lambda: M.mix(p, p, coefficients=["a", "b"])),
        "mix(charges of text)": (WrongType, "charge", lambda: M.mix(p, p, charges=["x", 1])),
        "tune(a damping of one argument)": (
            WrongType, "two arguments", lambda: M.tune(p, {"S": 3.0, "T": 3.0}, damping=lambda t: 1.0)),
        "tune(search='no')": (WrongType, "search", lambda: M.tune(p, {"S": 3.0, "T": 3.0}, search="no")),
        "tune(a target below zero)": (InvalidArgument, "above zero", lambda: M.tune(p, {"S": -1.0, "T": 3.0})),
        "charge_ceiling(a zero share)": (
            InvalidArgument, r"\('S', 1\)", lambda: M.charge_ceiling(other, [2.0, 0.0])),
        "phi_up(a rule not named)": (InvalidArgument, "'T'", lambda: _corners(g).phi_up({"S": 1.0})),
        "phi_up(three values)": (InvalidArgument, "one per rule", lambda: _corners(g).phi_up([1, 2, 3])),
        "lower_bracket(a text)": (WrongType, "an int", lambda: _corners(g).lower_bracket("a")),
        "mixture_merge(a weight of text)": (WrongType, "number", _merge_at_a_text),
        "corner_operators(another box)": (
            InvalidArgument, "another grammar", lambda: E.corner_operators(g, E.visit_box(other, [3, 4], 0.05))),
    }


@pytest.mark.parametrize("case", _wrong_kinds())
def test_a_wrong_argument_says_what_to_pass(case):
    error, words, call = _wrong_kinds()[case]
    with pytest.raises(error, match=words):
        call()


def test_a_masked_estimate_is_no_base_and_the_message_names_the_shrink():
    g = grammar(BRANCHING)
    p = g.price()
    masked = scfg.estimate(g, [d for d in p.sample(20, seed=1) if d.size == 1])  # S -> S S is never used
    assert masked.masked
    for call in (lambda: scfg.temper(p, 2.0, toward=masked), lambda: E.WithPrior(2.0, base=masked),
                 lambda: E.PseudoShares(1.0, base=masked)):
        with pytest.raises(InvalidArgument, match="shrink"):
            call()


@pytest.mark.parametrize("sweep", [Sweep, Laps])
def test_a_charge_beside_a_pricing_or_a_record_of_one_is_refused(sweep):
    p = grammar(LIST).price()
    for source in (p, p.mask([]), scfg.estimate(p.grammar, p.sample(20, seed=1))):
        with pytest.raises(InvalidArgument, match="carries its own charge"):
            sweep(source, budget=0.3, charge=[1, 50])


def test_coefficients_are_numbers():
    p = grammar(MUTUAL).price()
    for call in (lambda: M.charge_gradient(p, [math.nan, 1]), lambda: M.moment_hessian(p, [1, math.inf]),
                 lambda: M.charge_gradient(p, {"T": math.nan}), lambda: M.null_emphasis(p, [1, math.nan])):
        with pytest.raises(InvalidArgument, match=r"'[ST]'"):
            call()
    with pytest.raises(InvalidArgument):
        M.jacobian_conditioning(p, tolerance=math.nan)


def test_pseudo_shares_read_a_base_pricing_at_its_own_charge_only():
    g = grammar(BRANCHING)
    at_steps, at_units = g.price(shares={"S": [0.5, 1.5]}), g.price(charge=[1, 5], shares={"S": [0.5, 1.5]})
    D = at_steps.sample(10, seed=3)
    with pytest.raises(InvalidArgument, match="charge"):
        scfg.estimate(g, D, E.PseudoShares(5.0, base=at_units))
    # the same row as numbers is a base row at any charge (VI.D6): (n m̂ + N m⁰)/(n + N), n the visits of S
    row = scfg.estimate(g, D, E.PseudoShares(5.0, base=[0.5, 1.5])).shares.array
    n = sum(d.size for d in D)
    mhat = scfg.estimate(g, D).shares.array
    np.testing.assert_allclose(row, (n * mhat + 5 * np.array([0.5, 1.5])) / (n + 5), rtol=1e-12)


def test_what_an_estimator_keeps_is_its_own():
    g = grammar(BRANCHING)
    D = g.price().sample(10, seed=3)
    base, masses = np.array([0.5, 1.5]), np.array([5.0])
    estimator = E.PseudoShares(masses, base=base)
    before = scfg.estimate(g, D, estimator).shares.array
    base[:], masses[:] = [1.5, 0.5], 1e6
    np.testing.assert_array_equal(scfg.estimate(g, D, estimator).shares.array, before)


def test_records_compare_and_hash_by_identity():
    def records():
        g = grammar(MUTUAL)
        p = g.price()
        D = p.sample(5, seed=1)
        sw = Sweep(g, budget=0.3)
        return [scfg.estimate(g, D), E.counts(g, D), E.visit_box(g, [1, 2, 3, 4, 5], 0.05), E.fisher_information(p),
                E.limit_covariance(p, E.Pooled()), E.decide(g, [30, 60, 20, 10, 60]), M.fisher_metric(p), M.shrink_bound(g, 0.5),
                M.escort_certificate(p, 1.1), M.tune(p, p), sw.stage(1), sw.stage(1).member, sw.stage(1).member.classes]

    for one, other in zip(records(), records()):
        assert one == one and one != other and len({one, other}) == 2


# -- one reader of draw counts, and the clock ------------------------------------------------------------------


@pytest.mark.parametrize("sweep", [lambda g: Sweep(g, budget=0.3), lambda g: Laps(g, budget=0.3), EnumerationSweep],
                         ids=["Sweep", "Laps", "EnumerationSweep"])
def test_a_draw_count_is_a_whole_number_in_every_sweep(sweep):
    s = sweep(grammar(MUTUAL))
    assert s.draw(np.int64(3)) and s.draw(3)
    for bad in (1.5, True, "3"):
        with pytest.raises(WrongType):
            s.draw(bad)
    with pytest.raises(InvalidArgument):
        s.draw(-1)


def test_a_forced_law_samples_whole_numbers():
    law = L.ForcedLaw(grammar(MUTUAL).price())
    assert len(law.sample(2, seed=1)) == 2
    with pytest.raises(WrongType):
        law.sample(1.5)
    with pytest.raises(InvalidArgument):
        law.sample(-1)


def test_the_clock_starts_at_a_whole_number_and_holds_its_checkpoints():
    clock = Clock(n0=8)
    # ⌈8e⌉ = 22, ⌈22e⌉ = 60, ⌈60e⌉ = 164 (e = 2.71828…: 21.7…, 59.8…, 163.09…)
    assert [clock.checkpoint(j) for j in range(4)] == [8, 22, 60, 164]
    assert Clock(np.int64(8)) == clock and repr(clock) == "Clock(n0=8)"
    for bad in (1.5, True, "8"):
        with pytest.raises(WrongType):
            Clock(bad)
    with pytest.raises(InvalidArgument):
        Clock(0)
    with pytest.raises(TypeError):
        Clock(1, [5])  # the checkpoints are the clock's own
    with pytest.raises(InvalidArgument, match="largest double"):
        Clock(10**400).checkpoint(1)


# -- the ramp: what a stage says, and how it is solved ----------------------------------------------------------


def test_a_stage_that_misses_its_budget_says_so():
    st = Sweep(grammar(FINITE), budget=0.05).stage(185)
    assert st.fallback and st.repeat.value > 0.05
    assert "budget not attainable" in repr(st)
    assert st.frontier_search.startswith("the cap") and not st.least_frontier_verified
    met = Sweep(grammar(LIST), budget=0.3).stage(3)
    assert not met.fallback and "budget" not in repr(met)


def test_the_strength_search_starts_each_solve_from_the_last():
    """The list grammar's stages to count 9: the staleness is read some thousands of times (42,000 when every solve starts
    afresh), and the strengths found bracket the budget."""
    sw = Sweep(grammar(LIST), budget=0.05)
    reads = 0
    build = sw._staleness

    def counted(*args):
        route = build(*args)
        read = route.staleness

        def staleness(log_q):
            nonlocal reads
            reads += 1
            return read(log_q)

        route.staleness = staleness
        return route

    sw._staleness = counted
    st = sw.stage(9)
    assert reads < 9000
    lo, hi = st.strength_bracket
    history = tuple((s.member, s.draws) for s in sw._stages[:1])
    route = build(st.frontier, st.last, st.draws, history)
    assert solve_ramp(route, lo).repeat.lower > 0.05 >= solve_ramp(route, hi).repeat.value
    assert hi - lo <= 2e-7 * hi


@pytest.mark.parametrize("measure", ["exact", "collision"])
def test_the_ramp_does_not_depend_on_where_its_solve_starts(measure):
    sw = Sweep(grammar(LIST), budget=0.05, measure=measure)
    route = sw._staleness(60, 9, 9, ())
    for near, lam in ((400.0, 500.0), (500.0, 499.9), (1.0, 700.0), (700.0, 3.0)):
        cold, warm = solve_ramp(route, lam), solve_ramp(route, lam, near=solve_ramp(route, near))
        assert warm.member.log_Z == pytest.approx(cold.member.log_Z, rel=1e-12, abs=1e-12)
        np.testing.assert_allclose(warm.member.class_law, cold.member.class_law, rtol=1e-9, atol=1e-13)
        assert warm.residual < 1e-10


def test_the_collision_route_raises_no_warning():
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        Sweep(grammar(LIST), budget=0.05, measure="collision").stage(25)


# -- the closed form of the limit covariance, and the search for the charge ceiling --------------------------------


def test_the_limit_covariance_of_a_grammar_of_seven_hundred_productions():
    """VI.7(c): the plug-in's limit covariance is the inverse Fisher information; VI.7(d): the pooled one exceeds it."""
    p = real("real/python.json").price()
    plug_in, pooled = E.limit_covariance(p), E.limit_covariance(p, E.Pooled())
    inverse = np.linalg.inv(E.fisher_information(p).matrix)
    assert np.max(np.abs(plug_in.local - inverse)) < 1e-10 * np.max(np.abs(inverse))
    gap = np.linalg.eigvalsh(pooled.local - plug_in.local)
    assert gap.min() > -1e-10 * gap.max() and gap.max() > 0


def test_the_slope_of_the_radius_is_its_derivative():
    g = grammar(MUTUAL)
    parts, m = scfg.systems.blocks(g), np.array([0.7, 1.3, 1.2, 0.9, 0.9])
    x = np.array([0.3, -1.0, 0.4, -2.0, 0.1])
    value, slope = ceiling._radius_and_slope(g, np.exp(x), m, parts)

    def radius(y):  # the largest root of the 2 × 2 matrix [[0, P(T|S)], [P(S|T), 2 P(TT|T)]]
        P = g.price(charge=np.exp(y), shares=m).probabilities.array
        b, c, d = P[0], P[2], 2 * P[3]
        return (d + math.sqrt(d * d + 4 * b * c)) / 2

    assert value == pytest.approx(radius(x), rel=1e-12)
    for k in range(5):
        step = 1e-5 * np.eye(5)[k]
        assert slope[k] == pytest.approx((radius(x + step) - radius(x - step)) / 2e-5, rel=1e-6, abs=1e-9)


def test_the_ceiling_search_stops_at_its_limit_with_a_valid_bracket():
    g = real("python_smallfunc.json")
    short, longer = M.charge_ceiling(g, max_solves=1), M.charge_ceiling(g)
    assert short.starts == 1 and longer.starts == 7
    assert 0 < short.lower <= longer.lower <= longer.upper == short.upper < 1
    assert longer.lower > 0.7306


def test_a_failure_of_the_search_that_is_no_refusal_is_not_hidden(monkeypatch):
    def broken(*args):
        raise RuntimeError("not a refusal")

    monkeypatch.setattr(ceiling, "_radius_and_slope", broken)
    with pytest.raises(RuntimeError, match="not a refusal"):
        M.charge_ceiling(grammar(LIST))


# -- names and texts ------------------------------------------------------------------------------------------


# -- a pricing, a law or a derivation of another grammar gives no number ----------------------------------------


def _of_another_grammar():
    p, other = grammar(BRANCHING).price(), grammar('S -> "x" S | "b"').price()
    law = L.ForcedLaw(p)
    return {
        "offer": lambda: E.offer(p, np.array([2.0, 3.0]), other),
        "expected_fit": lambda: E.expected_fit(p, np.array([2.0, 3.0]))(other),
        "local_round": lambda: E.local_round(p, other),
        "decide": lambda: E.decide(p.grammar, E.counts(other.grammar, other.sample(5, seed=1))),
        "Head.log_mass": lambda: L.heavy_head(p, 0.01, 50).log_mass(other),
        "log_mass, a production of another shape": lambda: law.log_mass(other.sample(1, seed=1)[0]),
        "log_mass, a production not there": lambda: law.log_mass(grammar('S -> "a" | "b" | "q"').price(
            shares={"S": [0.1, 0.1, 2.8]}).sample(1, seed=1)[0]),
        "log_mass, a rule not there": lambda: law.log_mass(grammar('S -> X\nX -> "q"').price().sample(1, seed=1)[0]),
    }


@pytest.mark.parametrize("case", _of_another_grammar())
def test_what_belongs_to_another_grammar_is_refused(case):
    """Both grammars have one rule `S` with two productions, so every array of one fits the other's."""
    with pytest.raises(InvalidArgument, match=r"another grammar|not this grammar's"):
        _of_another_grammar()[case]()


# -- one order for the two mixtures, one scale for the prior ---------------------------------------------------


def test_both_mixtures_put_their_number_on_the_first_law():
    """VI.15(a) prices at `t m + (1 − t) m′`, II.39 mixes by `P^α Q^{1−α}`: at 1 the first law, at 0 the second."""
    g = grammar(LIST)
    p, q = (g.import_probabilities({"S": [stay, 1 - stay]}) for stay in (0.9, 0.1))
    for between in (scfg.mix, scfg.geometric_mix):
        assert between(p, q, 1.0).probability("S", 0) == pytest.approx(0.9, rel=1e-12)
        assert between(p, q, 0.0).probability("S", 0) == pytest.approx(0.1, rel=1e-12)
    at = scfg.mix(p, q, 0.25).shares.array
    np.testing.assert_allclose(at, 0.25 * p.shares.array + 0.75 * q.shares.array, rtol=1e-12)


def test_a_prior_strength_counts_derivations_beside_counts_that_are_not_normalised():
    """`S → a S | b` at a prior of (1/2, 1/2), whose derivations apply each production once on average. With 600 trees
    observed and a strength of 10 derivations the stay's row is `(c_0 + 10)/(c_0 + c_1 + 20)`; with the counts divided
    by 600 the same strength is worth 6,000 trees."""
    g = grammar(LIST)
    prior = g.import_probabilities({"S": [0.5, 0.5]})
    trees = g.import_probabilities({"S": [0.9, 0.1]}).sample(600, seed=1)
    stays = sum(tree.size - 1 for tree in trees)
    same = Refinement.by_rules(g, g, {"S": "S"})

    def stay(count, strength):
        return E.map_em(prior, count, rounds=1, strength=strength, prior=prior).priced.probability("S", 0)

    by_hand = (stays + 10) / (stays + 600 + 20)
    assert stay(E.complete_counts(trees), 10) == pytest.approx(by_hand, rel=1e-9)
    assert stay(E.fibre_counts(trees, None, same, normalise=False), 10) == pytest.approx(by_hand, rel=1e-9)
    assert stay(E.fibre_counts(trees, None, same), 10 / 600) == pytest.approx(by_hand, rel=1e-9)
    of_the_mean = (stays / 600 + 10) / (stays / 600 + 1 + 20)
    assert stay(E.fibre_counts(trees, None, same), 10) == pytest.approx(of_the_mean, rel=1e-9)


# -- finitely many derivations: no size is listed before it is asked for ---------------------------------------


def _doublings(k, words=2):
    """`A_0 → A_1 A_1, …, A_k → w_1 | …`: every derivation has `2^{k+1} − 1` nodes, and there are `words^{2^k}`."""
    leaf = " | ".join(f'"w{i}"' for i in range(words))
    return grammar("\n".join([f"A{i} -> A{i + 1} A{i + 1}" for i in range(k)] + [f"A{k} -> {leaf}"]))


def test_the_count_and_the_sizes_are_read_rule_by_rule():
    for text in (FINITE, 'S -> A "c" | "d"\nA -> "a" | "b"'):
        g = grammar(text)
        every = scfg.enumerate(g, 0, EnumerationSweep(g).total())
        assert len(set(every)) == len(every) == scfg.flat.derivation_count(g)
        assert (min(d.size for d in every), max(d.size for d in every)) == (least_size(g), largest_size(g))
    for k in (3, 40):
        assert largest_size(_doublings(k)) == least_size(_doublings(k)) == 2 ** (k + 1) - 1
    assert Total(_doublings(9, 3)).exact() == 3**512
    assert least_size(grammar('S -> S S | A A\nA -> A S | "a" B\nB -> "b"')) == 5  # S(A(B), A(B))
    total = Total(_doublings(9, 3))
    assert total.reaches(3**512) and not total.reaches(3**512 + 1) and total.reaches(1) and not total.reaches(10**300)


def test_a_grammar_of_large_derivations_answers_at_once():
    """`2^{2^14}` derivations of 32,767 nodes: a number of 4,933 digits, which Python does not print by itself."""
    g = _doublings(14)
    sweep = EnumerationSweep(g)
    assert "about 10^4932 derivations" in repr(sweep) and sweep.total() == 2**2**14
    with pytest.raises(InvalidArgument, match=r"past the end: the grammar has about 10\^4932"):
        sweep.draw(1, offset=2**2**14)
    with pytest.raises(scfg.Refused, match="32767 nodes, more than max_size=16384"):
        sweep.draw(1)
    with pytest.raises(scfg.Refused, match=r"32767 nodes.*max_frontier=4096"):
        Sweep(g)
    stage = Laps(g, budget=0.3).stage(2)
    assert "about 10^4932 derivations" in stage.note
    assert stage.draw(np.random.default_rng(1)).size == 32767
    with pytest.raises(scfg.Refused, match="not written out"):
        EnumerationSweep(_doublings(40)).total()


def test_the_canonical_order_stops_at_its_largest_size():
    g = grammar(LIST)  # one derivation of each size
    sweep = EnumerationSweep(g, max_size=5)
    assert [d.size for d in sweep.draw(5)] == [1, 2, 3, 4, 5]
    with pytest.raises(scfg.Refused, match="max_size=5"):
        sweep.draw(1)
    assert sweep.position == 5
    with pytest.raises(InvalidArgument, match="probability"):
        EnumerationSweep(g, max_seconds=1.0)


# -- what is heavy, and what a reading beyond the tables says --------------------------------------------------


def test_a_derivation_whose_mass_is_the_threshold_is_heavy():
    """`S → S S | a | b` at (1/4, 1/2, 1/4), threshold 1/16: `a`, `b` and `S(a, a) = 1/4 · 1/2 · 1/2 = 1/16`; `S(a, b)`
    is 1/32. With one forced stay the root is `S → S S` and both children are free: `S(b, b) = 1/4 · 1/4` is the
    threshold itself, and `S(S(a, a), a) = 1/16 · 1/2` lies below it."""
    p = grammar('S -> S S | "a" | "b"').import_probabilities({"S": [0.25, 0.5, 0.25]})
    head = L.heavy_head(p, 1 / 16, 1000)
    assert sorted(d.text for d in head.derivations) == ["a", "aa", "b"] and head.complete
    forced = L.heavy_head_forced(L.ForcedLaw(p, L.Ranges((1,), (1,))), 1 / 16, 1000)
    assert sorted(d.text for d in forced.derivations) == ["aa", "ab", "ba", "bb"] and forced.complete


def test_no_warning_reaches_the_caller():
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        for stay, budget, count in ((0.3, 1e-6, 9), (1e-6, 0.05, 50)):
            stage = Sweep(grammar(BRANCHING).import_probabilities({"S": [stay, 1 - stay]}), budget=budget).stage(count)
            assert 0 <= stage.repeat.lower <= stage.repeat.value <= budget
        box = E.visit_box(grammar(LIST), [3, 4], 1e-300)
    # ln(2 · 2 · 7 · 8 / 10^{−300}) = ln 224 + 300 ln 10, over 2 · 7 visits
    r = math.sqrt((math.log(224) + 300 * math.log(10)) / 14)
    assert r <= box.radius[0] <= r * (1 + 1e-13)


def test_an_exact_reading_with_no_bound_beyond_its_tables_is_still_a_bracket():
    """The base's first 9 draws at `S → S S | a` repeat a fraction `1 − Σ_n d_n (1 − (1 − p_n/d_n)^9)/9` of the time. With
    the bound on the mass or on the collisions beyond the tables made infinite, the ends still enclose it."""
    sweep = Sweep(grammar(BRANCHING).import_probabilities({"S": [0.3, 0.7]}), budget=0.05)
    route = sweep._staleness(6, 9, 9, ())
    base = route.ctx.classes.log_mass
    distinct, catalan = 0.0, 1  # the trees with k inner nodes: Catalan's numbers, each of mass 0.3^k 0.7^{k + 1}
    for k in range(400):
        mass = 0.3**k * 0.7 ** (k + 1)
        distinct += catalan * -math.expm1(9 * math.log1p(-mass)) if mass * catalan > 1e-18 else 0.0
        catalan = catalan * 2 * (2 * k + 1) // (k + 2)
    repeats = 1 - distinct / 9
    plain = route.repeat(base)
    assert plain.lower <= repeats + 1e-12 and repeats - 1e-12 <= plain.value
    route.collisions.log_S2_beyond = 1e4
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        wide = route.repeat(base)
        assert wide.lower <= repeats + 1e-12 and repeats - 1e-12 <= wide.value <= 1
        assert route.staleness_bracket(base) == 1.0


def test_the_lower_ends_of_a_repeat_fraction_are_not_negative():
    stage = Sweep(grammar('S -> A "c" | "d"\nA -> "a" | "b"'), budget=0.05).stage(3)
    assert stage.repeat.occupancy_lower >= 0 and stage.repeat.lower >= 0
    light = grammar(BRANCHING).import_probabilities({"S": [1e-6, 1 - 1e-6]})
    assert Sweep(light, budget=0.05, measure="collision").stage(50).repeat.occupancy_lower == 0


@pytest.mark.parametrize("count", [1, 2, 10**6, 2**46 + 1, 2**49 + 1, 2**53 + 1, 3**60, 10**200 + 7])
def test_the_clock_is_exact_at_every_count(count):
    with localcontext() as context:
        context.prec = 260
        e = Decimal(1).exp()
        ceiling_of = int((e * count).to_integral_value(rounding="ROUND_CEILING"))
    assert Clock(count).end(0) == ceiling_of


def test_the_upper_end_of_the_ceiling_allows_for_the_productions_of_a_rule():
    """`S → S w_i (i < n) | a` at equal shares: every selection takes `S`, so `ρ_sel = n/(n + 1)` exactly,
    which the floats' sum of `n` shares can fall short of by many roundings."""
    for n in (2, 408, 1101):
        g = grammar("S -> " + " | ".join(f'S "w{i}"' for i in range(n)) + ' | "a"')
        assert Fraction(ceiling.charge_ceiling(g, starts=0, max_solves=2).upper) >= Fraction(n, n + 1)


def test_the_names_the_tables_list_are_exported():
    assert M.selection_bound is ceiling.selection_bound and M.ceiling_bound is ceiling.ceiling_bound
    assert scfg.sweep.Laps is L.Laps
    for module in (M, E, scfg.sweep):
        assert len(set(module.__all__)) == len(module.__all__) and all(hasattr(module, name) for name in module.__all__)


def test_a_refused_counter_copy_names_remedies_only():
    stage = Sweep(grammar(MUTUAL), budget=0.05, max_productions=10).stage(5)
    with pytest.raises(scfg.Refused) as err:
        _ = stage.priced
    assert "max_productions" in str(err.value) and "Laps" in str(err.value)


def test_texts_cite_the_book():
    """Comments, docstrings and messages of the three folders point only at what a reader can look up."""
    private = re.compile(r"is retired|[Cc]harter|past 500 lines|passes 400 lines|\(C2\)|\(DM\)|by \(C\)|c′_𝒥"
                         r"|TEST ORACLE|§4a|\(L4\)|M_Q\*")
    folder = pathlib.Path(scfg.__file__).resolve().parent
    found = [f"{path.relative_to(folder)}: {m.group()}" for part in ("moves", "estimation", "sweep")
             for path in sorted((folder / part).rglob("*.py")) for m in private.finditer(path.read_text(encoding="utf8"))]
    assert found == []


# -- the class tables, far below the smallest double ----------------------------------------------------------------

FAR = {  # a grammar, and a class whose mass is below e^-745 of the first ones'
    "list": ('S -> S "c" | "a" | "b"', 900),
    "nested": ('S -> "a" S "b" | "x" | "y"', 900),
    "two loops": ('S -> "x" S | U S | "a" | "b"\nU -> "u"', 1100),
    "branching": ('S -> T U V\nT -> T "c" | ' + " | ".join(f'"t{i}"' for i in range(20))
                  + '\nU -> U "d" | "b"\nV -> V V | "v" | "w" | "z"', 260),
}
BITS = 80  # the doubles of these pricings are multiples of 2^-80


def exact_series(priced, top):
    """`(kids, weight, series)`: per tuple of rules, the integers `2^(BITS n) P(the rules' derivations have n nodes
    together)` for `n < top`, by the definition, size by size; `weight` the productions' probabilities `2^BITS P`."""
    g = priced.grammar
    kids = [p.refs for p in g.productions]
    weight = [int(math.ldexp(x, BITS)) for x in priced.probabilities.array.tolist()]
    assert all(Fraction(w, 2**BITS) == Fraction(x) for w, x in zip(weight, priced.probabilities.array.tolist()))
    tails = {refs[i:] for refs in kids for i in range(len(refs) + 1)} | {(rule,) for rule in g.rules}
    series = {t: np.array([0] * top, dtype=object) for t in tails}
    series[()][0] = 1
    pairs = [t for t in tails if len(t) > 1]
    for n in range(1, top):
        for t in pairs:  # n - 1 nodes together: every rule's series is known that far
            series[t][n - 1] = int(np.dot(series[t[:1]][1:n], series[t[1:]][n - 2::-1])) if n > 1 else 0
        for w, p, refs in zip(weight, g.productions, kids):
            series[(p.rule,)][n] += w * int(series[refs][n - 1])
    return kids, weight, series


def log_of(n):
    shift = max(n.bit_length() - 60, 0)
    return math.log(n >> shift) + shift * math.log(2)


@pytest.mark.parametrize("name", FAR)
def test_every_class_has_its_exact_law_however_small_its_mass(name):
    """The mass of a class, and the odds of the productions and of the children's classes in it, against integers."""
    text, top = FAR[name]
    priced = grammar(text).price()
    kids, weight, series = exact_series(priced, top)
    g, tables = priced.grammar, ClassTables(priced, SizeTables.of(priced, horizon=2), top)
    assert any(log_of(int(series[(rule,)][top - 1])) - (top - 1) * BITS * math.log(2) < -745 for rule in g.rules
               if series[(rule,)][top - 1])
    rows = tables.log_P[:, None] + np.array([tables.total_law(p) for p in range(len(kids))])
    for R, rule in enumerate(g.rules):
        for n in (1, 2, 3, top // 2, top - 3, top - 2, top - 1):
            mass = int(series[(rule,)][n])
            if not mass:
                assert tables.log_mass[R, n] == -np.inf
                continue
            assert tables.log_mass[R, n] == pytest.approx(log_of(mass) - n * BITS * math.log(2), abs=1e-9)
            here = np.flatnonzero(g.prod_rule == R)
            drawn = np.exp(rows[here, n - 1] - np.logaddexp.reduce(rows[here, n - 1]))
            exact = [float(Fraction(weight[p] * int(series[kids[p]][n - 1]), mass)) for p in here]
            assert drawn == pytest.approx(exact, abs=1e-9)
    for p, refs in enumerate(kids):
        if len(refs) > 1:  # the first child's class, the children carrying as many nodes as they can
            m = int(np.flatnonzero(series[refs][:top - 1])[-1])
            a = np.arange(1, m)
            w = tables.log_mass[g.rule_positions[refs[0]], a] + tables.suffix[p][1][m - a]
            exact = [float(Fraction(int(series[refs[:1]][k]) * int(series[refs[1:]][m - k]), int(series[refs][m]))) for k in a]
            assert np.exp(w - np.logaddexp.reduce(w)) == pytest.approx(exact, abs=1e-9)


@pytest.mark.parametrize("name", FAR)
def test_a_quota_far_out_is_drawn_at_its_exact_density(name):
    text, top = FAR[name]
    priced = grammar(text).price()
    _, _, series = exact_series(priced, top)
    sizes = np.flatnonzero(series[(priced.grammar.start,)])
    far = int(sizes[-1])
    quota = [0.0] * top
    quota[far - 1] = quota[int(sizes[0]) - 1] = 0.5
    drawer = scfg.Drawer(priced).quota(quota)
    draws = scfg.Drawer(priced).stratified(6, quota, seed=3)
    assert {d.size for d in draws} == {far, int(sizes[0])}
    for d in draws:  # the density of a draw beside the base: q_k / P(|τ| = k)
        log_mass = log_of(series[(priced.grammar.start,)][d.size]) - d.size * BITS * math.log(2)
        assert drawer.log_density(d) == pytest.approx(math.log(0.5) - log_mass, abs=1e-8)


def test_the_convolution_of_class_laws_keeps_the_entries_below_the_doubles():
    """Two geometric laws `e^{-3k}`: entry `m` of the convolution is `(m + 1) e^{-3m}`, whatever `m`."""
    law = -3.0 * np.arange(601)
    law[-1] = -np.inf  # nothing in the bucket
    assert capped_convolution(law, law)[:600] == pytest.approx(np.log(np.arange(1, 601)) - 3.0 * np.arange(600), abs=1e-9)


def test_a_sweep_goes_on_past_the_class_a_double_cannot_hold():
    """At the draw 10 the frontier of this list is past the class 470, where the masses fall under e^-745."""
    stage = Sweep(grammar(FAR["list"][0]), budget=0.01).stage(10)
    assert stage.frontier > 470
    assert np.isfinite(stage.tables.log_mass[0, 1:]).all()
    for seed in range(20):
        stage.draw(np.random.default_rng(seed))


# -- what is handed back ----------------------------------------------------------------------------------------------

def test_the_sweeps_and_their_stages_pickle_after_a_draw():
    g = grammar(MUTUAL)
    sweep = Sweep(g, budget=0.3)
    sweep.draw(9, seed=1)
    laps = Laps(g, budget=0.3)
    laps.draw(9, seed=1)
    searches = [EnumerationSweep(g, order=order) for order in ("canonical", "probability")]
    for search in searches:
        search.draw(5)
    for again in (lambda x: pickle.loads(pickle.dumps(x)), copy.deepcopy):
        assert again(sweep).draw(10, seed=1) == sweep.draw(10, seed=1)
        assert again(laps).draw(10, seed=1) == laps.draw(10, seed=1)
        stage = sweep.stage(9)
        assert again(stage).draw(np.random.default_rng(2)) == stage.draw(np.random.default_rng(2))
        assert again(stage).priced.grammar == stage.priced.grammar
        for search in searches:
            assert again(search).draw(40, offset=3) == search.draw(40, offset=3)
        assert again(Canonical(g)).unrank(4, 1) == Canonical(g).unrank(4, 1)


def test_em_hands_back_the_fit_of_every_round():
    """`S → "a" S | "b"`, one observation `aab`: the fit is `ln P(aab) = 2 ln P(a S) + ln P(b)`."""
    priced = grammar(LIST).price()
    counts = E.complete_counts([Canonical(priced.grammar).unrank(3, 0)])  # the one derivation of three nodes

    def by_hand(pricing):
        a, b = pricing.probabilities.array
        return 2 * math.log(a) + math.log(b)

    run = E.em(priced, counts, 2)
    assert run.fits == pytest.approx([by_hand(priced), *(by_hand(r.priced) for r in run.rounds)], abs=1e-12)
    assert run.fits[1] == pytest.approx(2 * math.log(2 / 3) + math.log(1 / 3), abs=1e-12)  # the observed odds
    general = E.generalised_em(priced, counts, 2, lambda current, counted, step: None)
    assert general.fits == pytest.approx(run.fits, abs=1e-12)
    assert E.em(priced, lambda current: counts(current), 2).fits is None  # a function that reads no fit


def test_a_finite_grammar_is_sent_where_it_can_go():
    """The largest derivation of 13 levels of `S → S S | "a"` has 2^13 − 1 nodes: past the frontier of the ramp."""
    finite = grammar(BRANCHING).price().depth_limit(13).priced
    with pytest.raises(scfg.Refused) as err:
        Sweep(finite, budget=0.05)
    assert "EnumerationSweep" in str(err.value) and "window('height'" in str(err.value) and "Laps" not in str(err.value)
    assert len(set(EnumerationSweep(finite).draw(20))) == 20
    limited = scfg.Drawer(grammar(BRANCHING).price()).window("height", 1, 13)
    assert all(height(d) <= 13 for d in limited.draws(20, seed=1))


def test_a_size_law_of_another_pricing_is_refused():
    """The quota puts half its draws on one node; the least derivation of the other grammar has two."""
    law = scfg.Drawer(grammar(BRANCHING).price()).quota([0.5, 0.0, 0.5]).law
    other = grammar('S -> A S | A\nA -> "a"').price()
    with pytest.raises(scfg.Refused, match="another pricing"):
        ClassTables(other, SizeTables.of(other, horizon=2), 3).draw(law, np.random.default_rng(1))


@pytest.mark.parametrize("text, finite", [('S -> A A A | "z" A A A\nA -> "a" | "b"', True),
                                          ('S -> A A A | S A\nA -> "a"', False)])
def test_what_the_enumeration_and_a_counter_copy_advise_depends_on_whether_the_grammar_is_finite(text, finite):
    """Laps draws the caller's own law, repeats and all, where no rule can be repeated."""
    g = grammar(text)
    with pytest.raises(scfg.Refused) as err:
        EnumerationSweep(g, max_size=3).draw(1)  # the least derivation has four nodes
    assert ("Laps" not in str(err.value)) == finite and ("sample" in str(err.value)) == finite
    with pytest.raises(scfg.Refused) as err:
        _ = Sweep(g, budget=0.5, max_productions=1).stage(1).priced
    assert ("Laps" not in str(err.value)) == finite and "Stage.draw" in str(err.value)


def test_the_tables_of_a_laps_base_go_with_it():
    base = grammar(MUTUAL).price()
    Laps(base, budget=0.3).draw(5, seed=1)
    alive = weakref.ref(base)
    del base
    gc.collect()
    assert alive() is None
