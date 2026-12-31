"""One rule in every area: the logarithm of a probability is read before the probability can underflow, a
caller's numbers are read by one reader that refuses a NaN and copies what it keeps, an object of the wrong
kind is refused by name, and a record that holds arrays compares by identity.

Every expected value is computed here without the package: a closed form, or an enumeration by hand.
"""

import copy
import dataclasses
import importlib
import inspect
import math
import pathlib
import pickle
import pkgutil
import warnings

import numpy as np
import pytest

import scfg
from scfg import Grammar, InvalidArgument, Refused, UnknownName, WrongType, certify, measure, size_tilted, target
from scfg.errors import Undecided
from scfg.structure import Restrict

GRAMMARS = pathlib.Path(__file__).resolve().parents[1] / "grammars"
NAN = float("nan")


@pytest.fixture
def line():
    """`S -> "a" S | "b"` at equal shares and the step charge: `Γ̄ = 2/(1/(1 + Γ̄) + 1)`, so `Γ̄ = √2`, and the
    output is `(1 − 1/√2, 1/√2)`."""
    return Grammar.from_text('S -> "a" S | "b"').price()


# -- logarithms of small probabilities ------------------------------------------------------------------


def test_a_sentence_too_improbable_for_a_double_keeps_its_surprisal():
    """At shares `(m, 2 − m)` the price of `S -> "a" S | "b"` is `Γ̄ = √(2/(2 − m))`, and `P(b) = √(1 − m/2)`."""
    m = 2e-8
    pricing = Grammar.from_text('S -> "a" S | "b"').price(shares={"S": [m, 2 - m]})
    log_b = 0.5 * math.log1p(-m / 2)
    a = -math.expm1(log_b)
    word = ["a"] * 50 + ["b"]
    assert a**50 == 0.0  # the probability itself is below every double
    exact = -50 * math.log(a) - log_b
    assert scfg.surprisal(pricing, word) == pytest.approx(exact, rel=1e-12)
    assert scfg.sentence_counts([word], route="yield").log_fit(pricing) == pytest.approx(-exact, rel=1e-12)
    odds = scfg.next_token_odds(pricing, ["a"] * 50)  # one rule: the odds after any prefix of a's are its row
    assert odds["a"] == pytest.approx(a, rel=1e-6) and odds["b"] == pytest.approx(1.0, rel=1e-6)


def test_a_word_the_second_law_gives_a_probability_below_every_double_counts_in_full():
    """Two independent letters: the divergence is twice that of one letter, and four words exhaust both laws."""
    g = Grammar.from_text('S -> A A\nA -> "x" | "y"')
    p, q = g.price(), g.price(shares={"A": [2e-200, 2.0]})
    exact = 2 * (0.5 * math.log(0.5 / 1e-200) + 0.5 * math.log(0.5))
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        found = measure.string_divergence(p, q, n=5, seed=1, size=3)
    assert found.words == 4
    assert found.lower == pytest.approx(exact, rel=1e-11) and found.upper == pytest.approx(exact, rel=1e-11)
    assert found.lower <= exact <= found.upper


@pytest.mark.slow
def test_a_real_grammar_is_read_without_a_floating_point_warning():
    g = Grammar.load(GRAMMARS / "real" / "python.json")
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        assert 0 < g.price().discovery_exponent() < 1


# -- a caller's numbers ---------------------------------------------------------------------------------


def test_a_nan_is_refused_at_every_kind_of_door(line):
    from scfg.counting import BlockTables, counting_sequence
    from scfg.draw import Mixture, Reach
    from scfg.enumeration import Canonical
    from scfg.estimation.em_extended import prior_fit
    from scfg.solve_bracket import lower_bracket, upper_bracket
    from scfg.structure import NodeCounter, share_policy

    g = line.grammar
    system = scfg.solve.global_system(g, line.charge.array, line.shares.array)
    doors = [
        lambda: Mixture(NodeCounter(4), [1.0, 1.0, 1.0, NAN]),
        lambda: Mixture(NodeCounter(4), {1: NAN}),
        lambda: Reach("S", NAN),
        lambda: prior_fit(line, [1.0, NAN]),
        lambda: lower_bracket(system, np.array([NAN])),
        lambda: upper_bracket(system, np.array([NAN])),
        lambda: share_policy(np.array([1.0, NAN])),
        lambda: share_policy({"S": [1.0, NAN]}),
        lambda: counting_sequence(g, NAN),
        lambda: BlockTables(g, line.probabilities.array, horizon=NAN),
        lambda: Canonical(g, NAN),
        lambda: scfg.families.tightening_iterations(g, NAN),
        lambda: measure.WideningGrid.fixed(NAN, 0.5, 2.0),
        lambda: measure.WideningGrid.fixed(2, 0.5, NAN),
        lambda: measure.same_string_law(line, line, 5, tol=NAN),
        lambda: scfg.dial.share_scale(g, [1.0, NAN]),
        lambda: scfg.draw.Quota([0.5, "a"]),
        lambda: scfg.draw.own_odds_window(line, 1, 3, x=NAN),
        lambda: scfg.draw.own_odds_window(line, 1, 3, x=[0.5, 0.5]),
        lambda: scfg.enumeration.ProbabilityOrder(line).mass_tail(NAN),
        lambda: measure.WideningGrid(K=2),
        lambda: measure.image_pressure(line, len, 1.0, 4, size=NAN),
        lambda: g.price(shares={"S": [1.0, NAN]}),
        lambda: g.price(charge=[1.0, NAN]),
    ]
    for k, door in enumerate(doors):
        with pytest.raises((InvalidArgument, WrongType, scfg.GrammarError)):
            pytest.fail(f"door {k} returned {door()!r}")


def test_what_is_not_a_number_is_refused_as_such(line):
    g = line.grammar
    for wrong in ([1.0, "a"], 10**400):
        with pytest.raises(WrongType):
            g.price(shares=wrong)


def test_the_readings_at_a_share_scale_take_every_form_of_shares():
    g = Grammar.from_text('S -> "a" S | "b"')
    expected = [(0.5 + 0.7) / 2]
    for form in ([0.5, 0.7], np.array([0.5, 0.7]), {"S": [0.5, 0.7]}, {("S", 0): 0.5, ("S", 1): 0.7}):
        np.testing.assert_allclose(scfg.dial.share_scale(g, form), expected, rtol=1e-15)


def test_a_row_of_a_law_may_miss_one_by_a_rounding_in_the_chain_of_calls():
    g = Grammar.from_text('S -> "a" S | "b"')
    at = [measure.law_chain(g, {"S": row}, 0.0, vector={"S": 1.0}) for row in ([0.3, 0.7], [0.3, 0.7 + 1e-10])]
    assert at[0].floor == pytest.approx(at[1].floor, rel=1e-9)
    with pytest.raises(InvalidArgument):
        measure.law_chain(g, {"S": [0.3, 0.7 + 1e-6]}, 0.0, vector={"S": 1.0})


# -- the wrong kind, by name ----------------------------------------------------------------------------


def test_target_refuses_what_is_no_grammar_or_pricing(line):
    condition = scfg.Expect.total_size() >= 3
    doors = [
        lambda x: target.count_conditions(x, condition),
        lambda x: target.from_expected_counts(x, [1, 2]),
        lambda x: target.linear_objective(x, [1, 2]),
        lambda x: target.solved_charge_targets(x, [3.0]),
        lambda x: target.duality_gap(x, line, condition, [1.0]),
    ]
    for wrong in ("abc", None, 3, line.solution):
        for door in doors:
            with pytest.raises(WrongType):
                door(wrong)


def test_a_base_and_a_charge_are_named_where_they_are_read(line):
    with pytest.raises(InvalidArgument):  # a pricing has its charge
        scfg.bases.as_priced(line, charge=[1.0, 2.0])
    with pytest.raises(WrongType):
        scfg.bases.as_priced(line.grammar, base="flat")
    with pytest.raises(UnknownName, match="S"):
        line.grammar.rule("X")
    with pytest.raises(WrongType):
        line.grammar.rule_index(["S"])


def test_the_charge_behind_a_pricing_names_a_missing_production(line):
    g = line.grammar
    back = scfg.priced.implied_charge(g, line.solved_charge, line.solved_charge_through, line.shares)
    np.testing.assert_allclose(back.array, 1.0, rtol=1e-12)
    for part in ({}, {("S", 0): 1.0}):
        with pytest.raises((InvalidArgument, scfg.GrammarError), match="S"):
            scfg.priced.implied_charge(g, line.solved_charge, part, line.shares)


# -- records --------------------------------------------------------------------------------------------


def _records():
    for module in pkgutil.walk_packages(scfg.__path__, "scfg."):
        for _, cls in inspect.getmembers(importlib.import_module(module.name), inspect.isclass):
            if cls.__module__ == module.name and dataclasses.is_dataclass(cls):
                yield cls


def test_a_record_that_holds_arrays_compares_by_identity():
    """The `==` a dataclass writes compares its fields, and that of two arrays has no truth value."""
    arrays = ("ndarray", "NamedArray", "ProductionMap")
    held = [cls for cls in _records() if any(name in str(f.type) and "Callable" not in str(f.type)
                                             for f in dataclasses.fields(cls) for name in arrays)]
    assert len(held) > 30
    assert [cls.__qualname__ for cls in held if cls.__eq__ is not object.__eq__] == []


def test_the_report_of_a_recast_is_pickled_and_copied():
    g = Grammar.from_text('S -> S S | "a" | "b"')
    _, report = scfg.recast(g, [0.7, 0.2, 0.1])
    # the tree of a law with branching 0.7: z = 1/(2√(0.7·0.3)) is where its generating function ends
    end = 1 / (2 * math.sqrt(0.7 * 0.3))
    for same in (report, pickle.loads(pickle.dumps(report)), copy.deepcopy(report)):
        assert same.radius == pytest.approx(end, rel=1e-8)


# -- a production that is no sequence --------------------------------------------------------------------


@pytest.mark.parametrize("body", [{"body": ["a"], "cost": 1}, {"a", "b"}, frozenset({"a"}), "ab"],
                         ids=["mapping", "set", "frozenset", "string"])
def test_a_production_is_a_sequence_and_never_a_mapping_or_a_set(body):
    with pytest.raises(scfg.GrammarError, match="a sequence of symbols"):
        Grammar({"S": [body]})
    with pytest.raises(scfg.GrammarError, match="its productions are a list"):
        Grammar({"S": {("a",), ("b",)}})


# -- a search with undecided probes ---------------------------------------------------------------------


def test_a_probe_that_could_not_be_decided_is_solved_once():
    seen = []

    def beyond(t):
        seen.append(t)
        if abs(t - 0.5) < 1e-3:
            raise Undecided("too close")
        return t > 0.5

    found = certify.bisect_convergence(beyond, 0.0, 1.0, lambda a, b: b - a <= 1e-12)
    assert len(seen) == len(set(seen))
    assert found.lo < 0.5 < found.hi
    assert len(found.undecided) == len(set(found.undecided)) > 0


def test_a_wide_undecided_bracket_gives_no_number():
    def beyond(t):
        if 0.2 < t < 0.8:
            raise Undecided("not settled")
        return t >= 0.8

    found = certify.bisect_convergence(beyond, 0.0, 1.0, lambda a, b: b - a <= 1e-12)
    assert found.lo <= 0.2 and found.hi >= 0.8 and found.undecided
    with pytest.raises(Undecided, match="read the bracket"):
        print(found.value)


def test_the_radius_of_a_cycle_whose_weights_lie_far_apart():
    """`S -> a A | c`, `A -> b S` with weights `e^d`, 1, `e^-d`: the cycle's weight is 1, so the radius is 1."""
    g = Grammar.from_text('S -> "a" A | "c"\nA -> "b" S')
    support = size_tilted.live_support(g, np.array([0.5, 0.5, 1.0]))
    for d in (400.0, 800.0, 1600.0):
        far = dataclasses.replace(support, log_weights=np.array([d, 0.0, -d]))
        assert size_tilted.radius_bracket(far).value == pytest.approx(1.0, abs=1e-9)


def test_a_law_without_a_closed_form_says_so_in_measure(line):
    with pytest.raises((Refused, WrongType)):
        measure.divergence(scfg.Drawer(line, on=scfg.draw.Reach("S", 1)).law, line)


# -- a charge below the smallest double, wherever a law is carried or a charge read ---------------------


@pytest.fixture(scope="module")
def tiny_charges():
    """`R0 -> R1 R1 | "a"`, …, `R9 -> R10 R10 | "a"`, `R10 -> "a" | "b"` at the Diversity charge, which halves its
    exponent at each rule: the charge of `R0` is e^-834, below every double."""
    rules = {f"R{i}": [[scfg.Ref(f"R{i + 1}")] * 2, ["a"]] for i in range(10)}
    pricing = Grammar({**rules, "R10": [["a"], ["b"]]}).price(charge=scfg.DiversityCharge())
    assert pricing.charge[("R0", 0)] == 0.0 and pricing.resolved_charge.absolute_logs[0] < -800
    return pricing


def test_a_change_of_the_structure_carries_the_law_at_charges_below_every_double(tiny_charges):
    """LAW carries the law itself, so undoing a change gives the first law back, and a copy has its original's row."""
    p, law = tiny_charges, scfg.structure.Law()
    log_p = dict(zip((q.key for q in p.grammar.productions), p.probabilities.log))
    copies = p.duplicate("R10", "ref", shares=law)
    changes = [copies, p.group("R3", [0, 1], shares=law), p.annotate({"R9": 2}, shares=law)]
    for change in changes:
        back = change.undo(shares=law).priced
        got = dict(zip((q.key for q in back.grammar.productions), back.probabilities.log))
        assert got == pytest.approx(log_p, rel=1e-9)
    pair = scfg.union(p, p, shares=law)
    assert pair.priced.probabilities.log[:2] == pytest.approx([math.log(0.5)] * 2, rel=1e-12)
    np.testing.assert_allclose(pair.priced.probabilities.log[2:], np.tile(p.probabilities.log, 2), rtol=1e-9, atol=1e-300)
    carried = copies.priced
    for key, old in copies.correspondence.items():
        k = [q.key for q in carried.grammar.productions].index(key)
        assert carried.probabilities.log[k] == pytest.approx(log_p[old[0]], rel=1e-9)


def test_a_charge_below_every_double_is_refused_where_it_must_be_a_number(tiny_charges):
    p = tiny_charges
    tree = next(d for d in p.sample(20, seed=1) if d.size > 1)
    for read in (lambda: scfg.cut.piece_charge(p, tree), lambda: scfg.cut.rechart(p),
                 lambda: scfg.moves.shrink_bound(p, 0.1)):
        with pytest.raises(Refused, match="smallest double"):
            read()


# -- numbers a shortcut loses -----------------------------------------------------------------------------


def test_the_radius_of_a_wide_cycle_is_the_geometric_mean_of_its_weights():
    weights = np.random.default_rng(0).uniform(0.05, 0.95, 2000)
    n = len(weights)
    cycle = scfg.linear.sp.csr_matrix((weights, (np.arange(n), (np.arange(n) + 1) % n)), shape=(n, n))
    exact = math.exp(math.fsum(map(math.log, weights)) / n)
    assert scfg.linear.spectral_radius(cycle, [np.arange(n)]) == pytest.approx(exact, rel=1e-12)
    rho, vector = certify.perron(cycle)
    assert rho == pytest.approx(exact, rel=1e-12) and np.allclose(cycle @ vector, exact * vector, rtol=1e-9, atol=0)


@pytest.mark.parametrize("p", [1e-3, 1e-12, 1e-20])
def test_the_visits_of_a_law_that_rarely_finishes(p):
    """`T -> T T | "a"` with `P(a) = p < 1/2` finishes with probability `q = p/(1 − p)`; the law given that it does has
    `P(T T) = p`, so `1/(1 − 2p)` nodes, and the visits are `q/(1 − 2p)`."""
    g = Grammar.from_text('T -> T T | "a"')
    visits = measure.law_visits(g, {"T": [1.0 - p, p]})
    assert visits.visits["T"] == pytest.approx(p / (1 - p) / (1 - 2 * p), rel=1e-9)


def test_the_row_bounds_of_a_probability_below_every_double_are_logarithms():
    """At charges 1e200, 1e-200 and 1, `S -> A | "b"`, `A -> "x"`: `1/Γ̄ = (1/1e200 + 1/1e-200)/2` at equal shares."""
    g = Grammar.from_text('S -> A | "b"\nA -> "x"')
    p = g.price(charge={("S", 0): 1e200, ("S", 1): 1e-200, ("A", 0): 1.0})
    bounds = scfg.bracket.row_bounds(p)
    exact = -400 * math.log(10)
    assert bounds.log_lo[0] <= exact <= bounds.log_hi[0]
    assert bounds.log_hi[0] - bounds.log_lo[0] < 1e-9


def test_the_number_of_derivations_of_a_chain_of_doublings():
    """`A0 -> A1 A1`, …, `A13 -> "x" | "y"`: `2^(2^13)` derivations, of `2^14 − 1` nodes each."""
    rules = {f"A{i}": [[scfg.Ref(f"A{i + 1}")] * 2] for i in range(13)}
    g = Grammar({**rules, "A13": [["x"], ["y"]]})
    assert scfg.flat.derivation_count(g) == 2 ** 2**13
    assert scfg.flat.largest_size(g) == 2**14 - 1


# -- refusals that say what to do -------------------------------------------------------------------------


def test_a_position_past_a_limit_on_the_size_is_refused():
    g = Grammar.from_text('S -> S S | "a"')  # 1, 0, 1, 0, 2, 0, 5 derivations of size 1, 2, 3, …
    assert [d.size for d in scfg.enumerate(g, 0, 4, max_size=5)] == [1, 3, 5, 5]
    with pytest.raises(Refused, match="max_size=5"):
        scfg.enumerate(g, 4, 1, max_size=5)
    with pytest.raises(scfg.OutOfRange, match=r"about 10\^4990"):
        scfg.Canonical(Grammar.from_text('S -> "a" | "b"')).at(10**4990)


def test_a_drawer_that_writes_no_skeleton_says_so(line):
    with pytest.raises(scfg.NotFormed) as refusal:
        scfg.Drawer(line).reach("S", 2).oracle()
    assert isinstance(refusal.value, NotImplementedError) and isinstance(refusal.value, Refused)


def test_a_share_of_zero_names_the_operation_that_forbids_a_production(line):
    with pytest.raises(scfg.GrammarError, match="mask"):
        line.with_shares({"S": [0.0, 2.0]})


def test_a_weighting_checks_the_names_of_its_automaton(line):
    from scfg.structure import ProductionCounter, Weighting

    for weighting in (Weighting.of_automaton(ProductionCounter(("nosuch", 0), 1, 0, 0)), Weighting.of_coverage(["nosuch"])):
        with pytest.raises(UnknownName, match="nosuch"):
            weighting.product(line)


# -- weights and grids as given ---------------------------------------------------------------------------


def test_the_counts_of_sentences_can_be_kept_per_sentence(line):
    words = [["b"], ["a", "b"], ["a", "a", "b"]]
    mean, total = scfg.sentence_counts(words)(line), scfg.sentence_counts(words, normalise=False)(line)
    np.testing.assert_allclose(total, [3.0, 3.0], rtol=1e-12)  # 0 + 1 + 2 uses of `S -> "a" S`, one of `"b"` each
    np.testing.assert_allclose(mean, [1.0, 1.0], rtol=1e-12)
    np.testing.assert_allclose(scfg.sentence_counts(words, omega=[1e308] * 3)(line), mean, rtol=1e-12)


def test_a_widening_grid_is_pickled():
    from scfg.measure.stage_certificate import WideningGrid

    for grid in (WideningGrid(), WideningGrid.fixed(4, 0.25, 4.0)):
        assert pickle.loads(pickle.dumps(grid)).at(1e6) == grid.at(1e6)


def test_a_fixed_charge_below_every_double_is_carried_and_restored(tiny_charges):
    """Re-charged, the Diversity charge is a fixed one on the cut: each change keeps the charges it was given, each undo
    gives back those it took away. The logarithms are compared, by the name of the production they belong to."""
    q = tiny_charges.recharge({("R3", 0): 0.5})
    charge = dict(zip((k.key for k in q.grammar.productions), q.resolved_charge.absolute_logs))
    assert q.family is None and q.charge[("R0", 0)] == 0.0

    def logs(p):
        return dict(zip((k.key for k in p.grammar.productions), p.resolved_charge.absolute_logs))

    def one(production):
        return 1.0

    both = scfg.union(q, q, new_charge=one)
    for change in (q.mask(("R9", 0)), q.mask(("R0", 0)), q.annotate({"R9": 2}), q.duplicate("R10", "ref"),
                   q.group("R0", [0, 1], new_charge=one), q.factor(("R0", 0), [0], new_charge=one),
                   q.inline(("R0", 0), 0, new_charge=one), both):
        origins = change.correspondence
        for key, value in logs(change.priced).items():
            if origins[key]:
                assert value == pytest.approx(charge[origins[key][0]], rel=1e-12) or change is both
        assert logs(change.undo().priced) == pytest.approx(charge, rel=1e-12)
    np.testing.assert_allclose(both.priced.resolved_charge.absolute_logs[2:], np.tile(list(charge.values()), 2), rtol=1e-12)


def test_a_restriction_at_the_charge_of_the_grammar_keeps_a_charge_below_every_double(tiny_charges):
    """`Restrict(keep_charge=True)` prices the kept productions at the charge they had, a fixed one from then on."""
    result = Restrict([("R9", 0)], keep_charge=True).apply(tiny_charges).priced
    # R10 is reached through ("R9", 0) alone, so its two productions go with it
    kept = [k for k, p in enumerate(tiny_charges.grammar.productions) if p.key != ("R9", 0) and p.rule != "R10"]
    assert result.family is None and result.cut
    np.testing.assert_allclose(result.resolved_charge.absolute_logs, tiny_charges.resolved_charge.absolute_logs[kept],
                               rtol=1e-12)
