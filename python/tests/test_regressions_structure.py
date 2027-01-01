"""Cases of the structure changes at the edges of the floats, of the call stack and of the arguments a caller hands in.

Every expected value is computed beside the test: by exact fractions, by a closed form of the grammar, by enumerating
derivations, or from the numbers handed in.
"""

import itertools
import math
import sys
import warnings
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

import scfg
from scfg import Automaton, Drawer, Grammar, Ref
from scfg import structure as st
from scfg.derivation import Derivation, assemble
from scfg.draw import Cover, log_probability
from scfg.errors import InvalidArgument, Refused, WrongType
from scfg.structure import Equal, Law
from scfg.structure.automaton import attained_states
from scfg.structure.automaton_draw import FoldTables
from scfg.structure.constrain import expected_rejection_cost, rejection_sampler
from scfg.structure.factor import binarize
from scfg.structure.lift import budget_ceiling
from scfg.structure.span_form import span_form
from scfg.structure.weighting_machine import Weighting
from scfg.structure.yield_automaton import TokenAutomaton, YieldAutomaton, YieldTables


def chain(length):
    """`S -> "a" S | "b"` and its derivation of `length` nodes."""
    g = Grammar.from_text('S -> "a" S | "b"')
    return g, assemble(g.productions, [0] * (length - 1) + [1])


# -- the shares handed on -------------------------------------------------------------------------------


@pytest.mark.parametrize("bare", ["first", "second"])
@pytest.mark.parametrize("kind", ["equal shares", "flat base", "unit base"])
def test_a_union_keeps_the_shares_of_a_summand_that_carries_no_base(kind, bare):
    g = Grammar.from_text('S -> A A | "s"\nA -> "a" A | "b"')
    based = {"equal shares": g.price, "flat base": g.flat_base, "unit base": g.unit_base}[kind]()
    own = Grammar.from_text('X -> "p" | "q" X').price(charge=based.family, shares={"X": [1.9, 0.1]})
    union = scfg.union(*((own, based) if bare == "first" else (based, own))).priced
    assert union.shares.row("X") == pytest.approx([1.9, 0.1], rel=1e-14)
    # at the step charge, v = 2 / (1.9/1 + 0.1/(1 + v)); P("p") = 1.9 v / 2
    v = own.solved_charge["X"]
    assert union.solved_charge["X"] == pytest.approx(v, rel=1e-13)
    if kind != "unit base":
        assert v == pytest.approx(2 / (1.9 + 0.1 / (1 + v)), rel=1e-13)
        assert union.probabilities[("X", 0)] == pytest.approx(1.9 * v / 2, rel=1e-13)


def test_a_composition_keeps_the_shares_of_both_grammars():
    outer = Grammar.from_text('S -> A A | "s"\nA -> "a" A | "b"').flat_base()
    inner = Grammar.from_text('X -> "p" | "q" X').price(charge=outer.family, shares={"X": [1.9, 0.1]})
    composed = scfg.compose(outer, inner, "A").priced
    assert composed.shares.row("X") == pytest.approx([1.9, 0.1], rel=1e-14)
    assert composed.shares.row("S") == pytest.approx(outer.shares.row("S"), rel=1e-14)


def test_a_union_of_summands_at_one_base_is_at_that_base():
    p = Grammar.from_text('S -> A A | "s"\nA -> "a" A | "b"').flat_base()
    q = Grammar.from_text('X -> "p" | "q" X').flat_base()
    union = scfg.union(p, q).priced
    assert union.base == p.base
    np.testing.assert_allclose(union.shares.array, union.grammar.flat_base().shares.array)


# -- masses far below one ---------------------------------------------------------------------------------


def two_routes():
    """A grammar reaching X by a short route of rare steps and by a long route of less rare ones."""
    def others(n, tag):
        return " | ".join(f'"{tag}{k}"' for k in range(n))
    lines = ["S -> A0 | B0"]
    lines += [f"A{i} -> {'X' if i == 8 else f'A{i + 1}'} | " + others(99, "a") for i in range(9)]
    lines += [f"B{i} -> {'X' if i == 15 else f'B{i + 1}'} | " + others(9, "b") for i in range(16)]
    return Grammar.from_text("\n".join([*lines, 'X -> "x"'])).price()


def test_a_rare_event_is_read_and_drawn_through_all_its_routes():
    p = two_routes()
    P = p.probabilities
    short = P[("S", 0)] * math.prod(P[(f"A{i}", 0)] for i in range(9))
    deep = P[("S", 1)] * math.prod(P[(f"B{i}", 0)] for i in range(16))
    assert short + deep < 1e-19
    tables = FoldTables(p, st.Coverage("X"))
    assert tables.acceptance() == pytest.approx(short + deep, rel=1e-12)
    drawer = Drawer(p, Cover("X"))
    assert drawer.law.divergence() == pytest.approx(-math.log(short + deep), rel=1e-12)
    share = deep / (short + deep)
    drawn = np.mean([d.children[0].rule == "B0" for d in drawer.draws(400, seed=1)])
    assert abs(drawn - share) < 5 * math.sqrt(share * (1 - share) / 400)


def test_the_yield_tables_read_a_long_word():
    p = Grammar.from_text('S -> "a" S | "b" S | "c" S | "d"').price()
    word = ["a", "b", "c"] * 20 + ["d"]
    # solved charge v with 4/v = 3/(1 + v) + 1: v = 1 + sqrt(5); each letter has P = v/(4(1 + v)), the end v/4
    v = p.solved_charge["S"]
    exact = -(60 * math.log(v / (4 * (1 + v))) + math.log(v / 4))
    tables = YieldTables(p, YieldAutomaton(p.grammar, TokenAutomaton.sentence(word)))
    assert tables.log_acceptance() == pytest.approx(-exact, rel=1e-12)
    assert span_form(p, word).surprisal() == pytest.approx(exact, rel=1e-12)


def test_the_surprisal_of_a_sentence_below_the_smallest_double():
    p = Grammar.from_text('S -> "a" S | "b"').price(shares={"S": [0.01, 1.99]})
    # v = 2/(0.01/(1 + v) + 1.99), so 1.99 v^2 = 2; P(a S) = 0.01 v/(2(1 + v)), P(b) = 1.99 v/2
    v = math.sqrt(2 / 1.99)

    def exact(letters):
        return -(letters * math.log(0.01 * v / (2 * (1 + v))) + math.log(1.99 * v / 2))

    short, long = (span_form(p, ["a"] * n + ["b"]) for n in (30, 130))
    assert short.surprisal() == pytest.approx(exact(30), rel=1e-12)
    assert short.acceptance() == pytest.approx(math.exp(-exact(30)), rel=1e-11)
    assert exact(130) > 745  # its probability is zero as a double
    assert long.surprisal() == pytest.approx(exact(130), rel=1e-12)
    with pytest.raises(Refused, match=r"probability e\^-77"):
        expected_rejection_cost(p, st.SizeWindow(131, 131))


def test_a_run_weight_past_the_largest_double_is_refused_with_its_logarithm():
    _, derivation = chain(2001)
    tilt = Weighting.size_tilt(2.0)
    assert tilt.log_run_weight(derivation) == pytest.approx(2001 * math.log(2), rel=1e-13)
    with pytest.raises(Refused, match="log_run_weight"):
        tilt.run_weight(derivation)


def test_a_finite_total_past_the_largest_double_names_a_law():
    p = Grammar.from_text('S -> "a" | "b"').price()
    machine = Weighting((0,), (1e308,), table=lambda q: [(0, (), 1e5)])
    product = machine.product(p)
    assert product.log_total == pytest.approx(313 * math.log(10), rel=1e-13)
    assert product.size_finite() is True
    product.require_image()
    with pytest.raises(Refused, match="log_total"):
        _ = product.total


def test_a_quota_on_a_class_of_tiny_mass():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    q = np.zeros(400)
    q[-2] = 1.0  # the size 399 exactly: its mass e^-487 is a double
    image = Weighting.of_quota(p, q).product(p)
    assert image.log_total == pytest.approx(0.0, abs=1e-9)
    q = np.zeros(1000)
    q[-2] = 1.0  # the size 999: the factor 1/P is past the largest double
    with pytest.raises(Refused, match="past the largest double"):
        Weighting.of_quota(p, q)


# -- a constraint of many states ------------------------------------------------------------------------


class Counter(Automaton):
    """The number of nodes modulo `n`, every state accepting."""

    def __init__(self, n, label=str):
        self.n, self._label = n, label

    @property
    def states(self):
        return tuple(range(self.n))

    def step(self, production, child_states):
        return (1 + sum(child_states)) % self.n

    def accepts(self, state):
        return True

    def label(self, state):
        return self._label(state)


@pytest.mark.parametrize("references, states", [(7, 1024), (20, 20), (100, 2000)])
def test_a_constraint_whose_replicas_pass_the_integers_and_the_floats(references, states):
    p = Grammar({"S": [[Ref("A")] * references, ["s"]], "A": [["a"]]}).price(shares={"S": [1.5, 0.5]})
    change = p.constrain(Counter(states))
    if (references, states) == (20, 20):  # 21 nodes and one node are one state: the replica stands beside "s"
        replica = Fraction(3, 2) / 20**20
        expected = float(2 * replica / (replica + Fraction(1, 2)))
        assert change.priced.shares[("S#1", 0)] == pytest.approx(expected, rel=1e-12)
    np.testing.assert_allclose(change.undo().priced.shares.array, p.shares.array, rtol=1e-12)


def test_two_states_of_one_label_stay_two_states():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    P = [Fraction(p.probabilities[("S", i)]) for i in range(2)]
    odd = float(P[1] / (1 - P[0] ** 2))  # the sizes 1, 3, 5, ...

    class Odd(Counter):
        def accepts(self, state):
            return state == 1

    for automaton in (Odd(2), Odd(2, lambda q: "parity"), Odd(2, lambda q: "*")):
        assert st.acceptance_probability(p, automaton) == pytest.approx(odd, rel=1e-13)
        change = p.constrain(automaton, shares=Law())
        _, five = chain(5)
        assert change.back(change.forward(five)) == five
        with pytest.raises(Refused, match="rejects"):
            change.forward(chain(4)[1])


def test_the_divergence_of_a_constraint_that_drops_little():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    # P(size > 60) = P(a S)^60 < 1e-31: no double tells the kept mass from one, and yet a derivation is lost
    change = p.exact_depth_limit(60)
    assert change.divergence("back") == math.inf
    assert p.constrain(Counter(2)).divergence("back", Law()) == pytest.approx(0.0, abs=1e-12)


# -- fixed charges ------------------------------------------------------------------------------------------


def test_an_undone_factoring_and_grouping_give_back_the_fixed_charge():
    p = Grammar.from_text('S -> "a" T | "s"\nT -> "t" S | "u"').price().recharge({("S", 0): 0.2})
    assert p.family is None
    for change in (p.factor(("S", 0), [0], new_charge=lambda q: 1.0),
                   p.group("S", [0, 1], new_charge=lambda q: 1.0)):
        back = change.undo().priced
        assert back.grammar == p.grammar
        np.testing.assert_allclose(back.charge.array, p.charge.array, rtol=1e-15)
        np.testing.assert_allclose(back.probabilities.array, p.probabilities.array, rtol=1e-12)
        given = change.undo(new_charge=lambda q: 7.0).priced  # a function does not replace what the record holds
        np.testing.assert_allclose(given.charge.array, p.charge.array, rtol=1e-15)
    change = p.factor(("S", 0), [0], new_charge=lambda q: 1.0)
    key = change.inverse().skeleton(change.grammar).grammar.productions[0].key
    assert change.undo(new_charge={key: 7.0}).priced.charge[key] == 7.0


def test_new_charge_reaches_the_changes_of_several_steps():
    p = Grammar.from_text('S -> A | "s"\nA -> "a" A | "b"').price().recharge({("A", 0): 0.1})
    limited = p.exact_depth_limit(3, new_charge=lambda q: 0.5).priced
    assert {limited.charge[q.key] for q in limited.grammar.rule(limited.grammar.start)} == {0.5}
    ramp = p.ramped(2, 3, new_charge={("union*", 0): 0.25, ("union*", 1): 0.75}).priced
    assert ramp.charge.row("union*") == pytest.approx([0.25, 0.75])
    flat = p.eliminate_units([("S", 0)], new_charge=lambda q: 2.0).priced
    assert flat.charge.row("S").tolist() == [2.0, 2.0, 1.0]
    q = Grammar.from_text('S -> S S S | "s"').price(np.array([1.0, 2.0]))
    assert sorted(binarize(q, new_charge=lambda q: 3.0).priced.charge.array.tolist()) == [2.0, 3.0, 3.0]


def test_new_charge_is_read_whole_or_refused():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    block = st.Block(("S", 0), {0: st.Block(("S", 1))})
    with pytest.raises(InvalidArgument, match="family"):
        p.lift(block, new_charge={("S", 2): 2.0})
    fixed = p.recharge({("S", 0): 0.1})
    with pytest.raises(InvalidArgument, match="not a new production"):
        fixed.lift(block, new_charge={("S", 2): 2.0, ("Z", 9): 1.0})
    for bad in (math.nan, math.inf):
        with pytest.raises(InvalidArgument, match="not a finite number"):
            fixed.lift(block, new_charge={("S", 2): bad})
    with pytest.raises(WrongType):
        fixed.lift(block, new_charge=2.0)


# -- derivations of any height --------------------------------------------------------------------------


def test_the_maps_carry_a_derivation_of_five_thousand_levels():
    g = Grammar.from_text('S -> T "x" | "s"\nT -> "t" S | "u"')
    p = g.price()
    deep = assemble(g.productions, [g.production_positions[("S", 0)], g.production_positions[("T", 0)]] * 2500
                    + [g.production_positions[("S", 1)]])
    changes = [
        p.factor(("S", 0), [0]), p.group("S", [0, 1]), p.inline(("S", 0), 0), p.duplicate("T"),
        p.annotate({"T": 2}), p.constrain(st.NodeCounter(3)), scfg.union(p, p), p.merge(),
        p.lift(st.Block(("S", 0), {0: st.Block(("T", 1))})),
    ]
    for change in changes:
        options = {"label": lambda node: 1} if isinstance(change.change, st.Annotate) else {}
        image = change.forward(deep, **options)
        assert change.back(image) == deep, change
    twice = scfg.product(p, p)
    assert twice.back(twice.forward((deep, deep))) == (deep, deep)


def test_a_block_of_five_thousand_levels():
    g, derivation = chain(5000)
    block = st.Block.from_derivation(derivation)
    assert block.order == 5000
    assert block == st.Block.from_derivation(derivation) and hash(block) == hash(st.Block.from_derivation(derivation))
    body, cost = block.frontier(g)
    assert len(body) == 5000 and cost == 0.0
    # the 4999 nodes S -> "a" S split into runs of one and two nodes, the last node is alone: Fibonacci
    lifted = g.price().lift(st.Block(("S", 0), {0: st.Block(("S", 0))}))
    shorter, ways = 1, 1
    for _ in range(4998):
        shorter, ways = ways, shorter + ways
    assert st.segmentation_count(lifted, derivation) == ways


# -- what a merge fuses --------------------------------------------------------------------------------------


def test_a_merge_keeps_the_words():
    p = Grammar.from_text('S -> A | C "c" S | "e"\nA -> "a" B\nC -> B "a"\nB -> "b"').price()

    def words(priced):
        return {d.tokens for d in scfg.enumerate(priced, count=6)}

    assert words(p.merge().priced) == words(p)
    assert set(p.merge().priced.grammar.rules) == {"S", "A", "C", "B"}  # A and C spell "a b" and "b a"
    with pytest.raises(Refused, match="ordered=False"):
        p.merge([["A", "C"]])
    loose = p.merge(ordered=False)
    assert set(loose.priced.grammar.rules) == {"S", "A", "B"}
    assert loose.undo().priced.grammar == p.grammar
    assert loose.undo().change.inverse(None).ordered is False


def test_a_merge_of_equal_bodies_keeps_every_probability():
    p = Grammar.from_text('S -> A C\nA -> "a" A | "b"\nC -> "a" C | "b"').price()
    merged = p.merge().priced
    assert set(merged.grammar.rules) == {"S", "A"}

    def law(priced):
        return {d.tokens: math.exp(log_probability(priced, d)) for d in scfg.enumerate(priced, count=10)}

    assert law(merged) == pytest.approx(law(p))


# -- shared subtrees, foreign derivations, options of the maps ---------------------------------------------


def test_a_parse_whose_two_halves_are_one_object():
    g = Grammar.from_text('S -> A A\nA -> "a" | A "a"')
    p = g.price()
    form = span_form(p, ["a", "a", "a"])
    half = Derivation(g.rule("A")[0], ())
    two = Derivation(g.rule("A")[1], (half,))
    parses = [Derivation(g.rule("S")[0], (half, two)), Derivation(g.rule("S")[0], (two, half))]
    for parse in parses:  # each uses A -> "a" twice and A -> A "a" once: equally likely
        assert form.forget(form.lift(parse)) == parse
        assert form.posterior(parse) == pytest.approx(0.5, rel=1e-12)


def test_the_maps_refuse_what_is_not_their_grammars():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    q = Grammar.from_text('S -> "x" S | "y"').price()
    foreign = Derivation(q.grammar.rule("S")[1], ())
    union = scfg.union(p, q)
    with pytest.raises(InvalidArgument, match="another grammar"):
        union.forward(foreign)
    image = union.forward(foreign, summand=1)
    assert image.tokens == ("y",) and image.production.index == 1 and union.back(image) == foreign
    with pytest.raises(InvalidArgument, match="summand"):
        union.forward(foreign, summand=2)
    with pytest.raises(InvalidArgument, match="takes summand="):
        union.forward(foreign, index=1)
    for change in (p.group("S", [0, 1]), p.factor(("S", 0), [0]), p.mask([]), p.annotate({}), p.merge(),
                   p.constrain(st.NodeCounter(2))):
        with pytest.raises(InvalidArgument, match="another grammar"):
            change.forward(foreign)
        with pytest.raises(WrongType):
            change.forward("b")
        with pytest.raises(InvalidArgument, match=r"no option|label="):
            change.forward(Derivation(p.grammar.rule("S")[1], ()), summand=0)


# -- arguments ------------------------------------------------------------------------------------------------


@pytest.mark.parametrize("bad", [math.nan, math.inf, 0.0, -1.0])
@pytest.mark.parametrize("name", ["mixture", "start_shares"])
def test_a_start_row_is_finite_and_positive(name, bad):
    p = Grammar.from_text('S -> "a" S | "b"').price()
    with pytest.raises(InvalidArgument, match="summand 1"):
        scfg.union(p, p, **{name: [0.3, bad]})


def test_a_synchronisation_pairs_two_productions_once():
    p = Grammar.from_text('S -> "a" | "b"').price()
    pair = (("S", 0), ("S", 0))
    assert st.synchronisation_probability(p, p, [pair]) == pytest.approx(0.25)
    with pytest.raises(InvalidArgument, match="twice"):
        st.Synchronisation([pair, pair])
    with pytest.raises(WrongType, match="synchronisation"):
        st.Synchronisation([3])


def test_a_block_holds_one_child_at_a_reference():
    leaf = st.Block(("S", 1))
    for children in ({-1: leaf}, {0.5: leaf}, [(0, leaf), (0, leaf)]):
        with pytest.raises(InvalidArgument):
            st.Block(("S", 0), children)
    with pytest.raises(WrongType):
        st.Block(("S", 0), {0: ("S", 1)})


def test_the_values_of_an_annotation():
    p = Grammar.from_text('S -> A A | "s"\nA -> "a" A | "b"').price()
    assert p.annotate({"A": np.int64(2)}).priced.grammar == p.annotate({"A": 2}).priced.grammar
    for bad in ({"A": ["u", "u"]}, {"A": 0}, {"A": []}):
        with pytest.raises(InvalidArgument):
            p.annotate(bad)
        with pytest.raises(InvalidArgument):
            Weighting.of_annotation(p.grammar, bad)
    for bad in ({"A": True}, {"A": "uv"}, {"A": 2.0}):
        with pytest.raises(WrongType):
            p.annotate(bad)
    values = [1, 2]
    change = st.Annotate({"A": values})
    values.append(3)
    assert change.values["A"] == (1, 2)
    wide = Grammar({"S": [[Ref("A")] * 7], "A": [["a"], ["b"]]}).price()
    with pytest.raises(Refused, match="10000020 productions"):
        wide.annotate({"A": 10})


def test_arguments_of_the_wrong_kind_name_the_right_ones():
    p = Grammar.from_text('S -> A B C D\nA -> "a"\nB -> "a"\nC -> "a"\nD -> "a"').price()
    r = Grammar.from_text('S -> A A | "s"\nA -> "a" A | "b"').price()
    for names in (["X"], ["X", "Y", "Z"], ["X", "X"]):
        with pytest.raises(InvalidArgument, match="name"):
            p.merge([["A", "B"], ["C", "D"]], names=names)
    with pytest.raises(WrongType, match="list of rule names"):
        p.merge(["AB"])
    with pytest.raises(InvalidArgument, match="'parent', 'ref'"):
        r.duplicate("A", "bogus")
    with pytest.raises(WrongType, match="Law\\(\\)"):
        r.mask(("S", 0), shares="law")
    with pytest.raises(WrongType, match="price\\(\\)"):
        scfg.product(r, r.grammar)
    with pytest.raises(InvalidArgument, match="whole number"):
        r.depth_limit(2.5)
    for automaton in (st.HeightAutomaton, st.NodeCounter):
        with pytest.raises(WrongType):
            automaton(math.nan)
    with pytest.raises(WrongType):
        st.SizeWindow(1, 2.5)
    with pytest.raises(InvalidArgument):
        expected_rejection_cost(r, st.NodeCounter(2), {("S", 0): math.inf})


def test_shares_none_is_keep_beside_a_mixture():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    union = scfg.union(p, p, mixture=[0.3, 0.7], shares=None)
    assert union.priced.probabilities.row("union*") == pytest.approx([0.3, 0.7], rel=1e-13)


def test_every_reader_of_a_pricing_takes_a_record():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    record = p.mask([])  # the same grammar at the same shares, as a Change
    window, identity = st.SizeWindow(1, 2), st.Synchronisation.identity(p.grammar)
    P = p.probabilities.array
    assert st.acceptance_probability(record, window) == pytest.approx(P[1] + P[0] * P[1], rel=1e-13)
    assert st.synchronisation_probability(record, record, identity) == pytest.approx(P[1] ** 2 / (1 - P[0] ** 2), rel=1e-13)
    assert rejection_sampler(record, window, seed=0)().derivation.size <= 2
    assert expected_rejection_cost(record, window, "draws") == pytest.approx(1 / (P[1] + P[0] * P[1]), rel=1e-13)
    assert st.equal_share_radius(record) == st.equal_share_radius(p) == pytest.approx(P[0], rel=1e-12)
    assert st.selection_radius(record) == pytest.approx(st.selection_radius(p), rel=1e-15)
    assert st.annotation_measure(record, {}).divergence == pytest.approx(0.0, abs=1e-14)
    assert Weighting.size_tilt(1.0).product(record).total == pytest.approx(1.0, rel=1e-12)
    assert scfg.product(record, record).priced.grammar == scfg.product(p, p).priced.grammar
    assert span_form(record, ["b"]).acceptance() == pytest.approx(P[1], rel=1e-13)


def test_arrays_a_caller_hands_in_are_copied():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    row = np.array([0.5, 1.5])
    policy = st.Given(row)
    alpha = np.array([1.0])
    machine = Weighting((0,), alpha, table=lambda q: [(0, (0,) * len(q.refs), 1.0)])
    row[:] = [1.9, 0.1]
    alpha[0] = 5.0
    assert p.mask([], shares=policy).priced.shares.array.tolist() == [0.5, 1.5]
    assert machine.start_weight.tolist() == [1.0]


def test_the_budget_ceiling_is_the_radius_its_blocks_attain():
    p = Grammar.from_text('S -> S | "e"').price()
    ceiling = budget_ceiling(p, 4, 5)
    attained = st.selection_radius(p.lift(ceiling.blocks, shares=Equal()).priced)
    # four lifted productions of one reference beside S -> S and S -> "e": five of six at equal shares
    assert attained == pytest.approx(5 / 6, abs=1e-15)
    assert ceiling.ceiling >= attained and ceiling.ceiling == max(ceiling.values)


# -- the divergence of a change, read from another rule than the start -------------------------------------


CHAINED = Grammar.from_text('S -> A S | A\nA -> B | "a" | "b"\nB -> "c" | "d" A | "e"')


def visits_from(grammar, P, start):
    """The expected visits to each rule in a derivation from `start`, by the linear system of the mean references."""
    n = len(grammar.rules)
    M = np.zeros((n, n))
    for p in grammar.productions:
        for S in p.refs:
            M[grammar.rule_index(p.rule), grammar.rule_index(S)] += P[p.key]
    return np.linalg.solve(np.eye(n) - M.T, np.eye(n)[grammar.rule_index(start)])


def divergence_by_hand(change, start):
    """`Σ_τ P′(τ) ln(P′(τ)/P(back τ))` over the derivations from `start`: the log-ratio is a sum over the nodes, so it is
    the visit-weighted sum of the log-ratios of the rows."""
    new, old = change.priced.probabilities, change.source.probabilities
    v = visits_from(change.priced.grammar, new, start)
    return sum(v[change.priced.grammar.rule_index(p.rule)] * new[p.key]
               * math.log(new[p.key] / old[change.correspondence[p.key][0]])
               for p in change.priced.grammar.productions if change.correspondence[p.key])


@pytest.mark.parametrize("policy", [st.Keep(), Law(), Equal()], ids=["keep", "law", "equal"])
@pytest.mark.parametrize("change", [st.Mask([("B", 0)]), st.Restrict([("B", 0)]), st.Constrain(st.HeightWindow(1, 4)),
                                    st.DepthLimit(3)], ids=lambda c: type(c).__name__)
def test_the_divergence_of_a_part_of_the_derivations_is_read_from_the_rule_asked_for(change, policy):
    made = change.apply(CHAINED.price(shares={"A": [1.5, 0.9, 0.6]}), policy)
    read = 0
    for R in made.priced.grammar.rules:
        if made.rule_map[R]:  # a rule that copies one of G
            assert made.divergence(start=R) == pytest.approx(divergence_by_hand(made, R), abs=1e-9)
            read += 1
    assert read >= 3


def test_the_divergence_of_a_masked_row_from_its_own_rule():
    made = Grammar.from_text('S -> A | A S\nA -> "a" | "b" | "c"').price().mask(("A", 2))
    assert made.divergence(start="A") == pytest.approx(math.log(3 / 2), abs=1e-12)  # two equal rows of three
    assert made.divergence("back", start="A") == math.inf


def test_the_back_divergence_is_finite_from_a_rule_the_mask_does_not_reach():
    p = Grammar.from_text('S -> A B | A\nA -> "a" | "b"\nB -> "c" | "d"').price(shares={"A": [0.5, 1.5]})
    made = p.mask(("B", 1), shares=Equal())
    # from A: rows 1/2, 1/2 against P = (1/4, 3/4)
    P = p.probabilities.row("A")
    assert np.allclose(P, [1 / 4, 3 / 4], rtol=1e-13)
    assert made.divergence("back", start="A") == pytest.approx(sum(P * np.log(P / 0.5)), abs=1e-12)
    assert made.divergence("back") == math.inf


def test_a_union_is_read_from_a_rule_of_its_first_summand():
    p = Grammar.from_text('S -> A S | A\nA -> "a" | "b"').price(shares={"A": [0.5, 1.5]})
    q = Grammar.from_text('T -> "c" | "d" T').price()
    made = scfg.union(p, q, mixture=[0.3, 0.7])
    assert made.divergence("back") == pytest.approx(-math.log(0.3), rel=1e-12)
    for direction in ("forward", "back"):
        assert made.divergence(direction, start="A") == pytest.approx(0.0, abs=1e-12)
    with pytest.raises(Refused, match="first summand"):
        made.divergence(start="T")


# -- a cut pricing above a rule --------------------------------------------------------------------------


@pytest.mark.parametrize("charge", ["family", "fixed"])
def test_the_law_above_a_rule_is_the_pricings_own_on_a_cut(charge):
    g = Grammar.from_text('S -> X X | X | S Y "s"\nX -> "a" | "b" X "c"\nY -> "y" | X | Y Y')
    inner = Grammar.from_text('t -> "c" | "d" t t')
    p = g.price(charge=scfg.DiversityCharge(), shares={"X": [0.4, 1.6]})
    q = inner.price(charge=scfg.DiversityCharge())
    if charge == "fixed":  # a pricing charged by hand on the same cut
        p, q = p.recharge(p.charge.array * [1, 2, 1, 3, 1, 1, 0.5, 1]), q.recharge(q.charge.array * [2, 1])
    assert p.cut and q.cut
    above = st.context_law(p, "X", p.solved_charge["X"])
    composed = scfg.compose(p, q, "X")
    read = st.context_divergence(composed)
    for R in ("S", "Y"):
        assert above.probabilities.row(R) == pytest.approx(p.probabilities.row(R), rel=1e-10)
        assert read.base.probabilities.row(R) == pytest.approx(p.probabilities.row(R), rel=1e-10)
        assert read.composed.probabilities.row(R) == pytest.approx(composed.priced.probabilities.row(R), rel=1e-10)
    # the rows of S and Y differ by the held value alone: the divergence is the visit-weighted sum of theirs
    P, Q = composed.priced.probabilities, p.probabilities
    v = visits_from(read.composed.grammar, read.composed.probabilities, "S")
    by_hand = sum(v[i] * P[R, k] * math.log(P[R, k] / Q[R, k])
                  for i, R in enumerate(read.composed.grammar.rules) for k in range(len(g.rule(R))))
    assert read.value == pytest.approx(by_hand, abs=1e-10)


def test_a_union_refuses_fixed_charges_on_a_cut_beside_fixed_charges_without_one():
    g = Grammar.from_text('S -> S S | "a"')
    cut = g.price(charge=scfg.DiversityCharge())
    cut, plain = cut.recharge(cut.charge.array), g.price(charge=np.array([1.0, 2.0]))
    assert cut.cut and not plain.cut
    with pytest.raises(Refused, match="cut"):
        scfg.union(cut, plain)


# -- a product too large to search is refused before the search ----------------------------------------------


def size_law(P, bodies, limit):
    """`P(|τ| = n)`, `n = 0..limit`, of a one-rule grammar whose productions have `r` references, by convolution."""
    law = np.zeros(limit + 1)
    for n in range(1, limit + 1):
        for prob, r in zip(P, bodies):
            power = np.eye(1, limit + 1)[0]
            for _ in range(r):
                power = np.convolve(power, law)[:limit + 1]
            law[n] += prob * power[n - 1]
    return law


SEVEN = Grammar.from_text('S -> S S S S S S S | "a" S | "a"')


def test_a_product_past_the_limits_is_refused_with_its_numbers_and_not_searched():
    p = SEVEN.price()
    with pytest.raises(Refused, match="21870000031"):  # 30^7 + 30 + 1
        st.Constrain(st.NodeCounter(30)).skeleton(SEVEN)
    assert st.acceptance_probability(p, st.NodeCounter(30)) == pytest.approx(1.0, abs=1e-12)  # read off the state masses
    with pytest.raises(Refused, match="productions"):
        st.acceptance_probability(p, st.NodeCounter(30), max_productions=1000)


def test_a_size_window_reads_the_size_law():
    p = Grammar.from_text('S -> S S S S | "a" S | "a"').price()
    law = size_law(p.probabilities.array, [4, 1, 0], 9)
    assert st.acceptance_probability(p, st.SizeWindow(1, 9)) == pytest.approx(law[1:].sum(), rel=1e-12)
    with pytest.raises(Refused, match="62748531"):  # 13^7 + 13 + 1, the window's thirteen classes
        st.Constrain(st.SizeWindow(1, 12)).skeleton(SEVEN)
    p = SEVEN.price()  # no product formed
    law = size_law(p.probabilities.array, [7, 1, 0], 12)
    assert st.acceptance_probability(p, st.SizeWindow(1, 12)) == pytest.approx(law[1:].sum(), rel=1e-12)


def test_the_yield_tables_read_a_long_body_one_reference_at_a_time():
    p = SEVEN.price()
    P, limit = p.probabilities.array, 11
    law = np.zeros(limit + 1)  # P(the string has n tokens): S -> S^7, "a" S, "a"
    for n in range(1, limit + 1):
        power = np.eye(1, limit + 1)[0]
        for _ in range(7):
            power = np.convolve(power, law)[:limit + 1]
        law[n] = P[0] * power[n] + P[1] * law[n - 1] + P[2] * (n == 1)
    tables = YieldTables(p, YieldAutomaton(SEVEN, TokenAutomaton.sentence(["a"] * limit)))
    assert tables.log_acceptance() == pytest.approx(math.log(law[limit]), abs=1e-12)


def reached_states(grammar, automaton, rounds=40):
    """The states attained at each rule, every tuple of child states tried in turn until nothing is new."""
    states = {R: set() for R in grammar.rules}
    for _ in range(rounds):
        new = {R: set(s) for R, s in states.items()}
        for p in grammar.productions:
            for children in itertools.product(*(states[S] for S in p.refs)):
                state = automaton.step(p, children)
                if state is not None:
                    new[p.rule].add(state)
        if new == states:
            return states
        states = new
    raise AssertionError("not closed")


BRANCHING = Grammar.from_text('S -> A B A | A | "s"\nA -> "a" | B A | "b"\nB -> "c" | S "d" S')


@pytest.mark.parametrize("automaton", [
    st.NodeCounter(4), st.HeightAutomaton(3), st.SizeWindow(2, 5), st.HeightWindow(2, 3),
    st.ProductionCounter(("A", 0), 2, 1, 2), st.Coverage(["A", "B"]), st.Complement(st.SizeWindow(2, 5)),
    st.ProductAutomaton(st.SizeWindow(1, 4), st.Coverage(["B"])), st.ForbiddenChildren(BRANCHING, [(("S", 0), 1, ("B", 0))]),
], ids=lambda a: type(a).__name__)
def test_the_attained_states_are_those_of_every_tuple(automaton):
    found = attained_states(BRANCHING, automaton)
    assert {R: set(s) for R, s in found.items()} == reached_states(BRANCHING, automaton)


def test_the_product_has_a_production_for_every_ordered_tuple_of_states():
    counted = {2: st.product_skeleton(Grammar.from_text('S -> S S | "a" S | "a"'), st.NodeCounter(20)),
               3: st.product_skeleton(Grammar.from_text('S -> S S S | "a" S | "a"'), st.NodeCounter(8))}
    assert sum(len(p.refs) == 2 for p in counted[2].grammar.productions) == 20**2
    assert sum(len(p.refs) == 3 for p in counted[3].grammar.productions) == 8**3


# -- a vector for the final skeleton of a composite -----------------------------------------------------------


EXPRESSIONS = Grammar.from_text(
    'expr -> expr "+" term | term\nterm -> term "*" factor | factor\nfactor -> "x" | "1" | "(" expr ")"')


def test_a_composite_applies_a_given_vector_to_its_final_skeleton():
    p = EXPRESSIONS.price()
    units = [("expr", 1), ("term", 1)]
    final = p.eliminate_units(units).priced.grammar
    m = np.array([(i + 1.0) / sum(range(1, len(final.rule(R)) + 1)) * len(final.rule(R))
                  for R in final.rules for i in range(len(final.rule(R)))])
    given = p.eliminate_units(units, shares=m)
    assert given.priced.shares.array == pytest.approx(m, rel=1e-14)
    assert given.priced.probabilities.array == pytest.approx(final.price(shares=m).probabilities.array, rel=1e-12)
    assert p.eliminate_units(units, shares=Equal()).priced.shares.array.tolist() == [1.0] * len(m)
    assert p.eliminate_units([], shares={"factor": [0.5, 1.0, 1.5]}).priced.shares.row("factor").tolist() == [0.5, 1.0, 1.5]


def test_binarize_applies_a_given_vector_to_its_final_skeleton():
    p = Grammar.from_text('S -> A A A A | "s"\nA -> "a" | "b"').price()
    final = binarize(p).priced.grammar
    assert max(len(q.refs) for q in final.productions) == 2 and len(final.productions) == 6
    m = np.array([{"S": (0.4, 1.6), "A": (1.7, 0.3)}[q.rule][q.index] if len(final.rule(q.rule)) == 2 else 1.0
                  for q in final.productions])
    assert binarize(p, shares=m).priced.shares.array.tolist() == m.tolist()


# -- names, positions and other arguments ------------------------------------------------------------------


@pytest.mark.parametrize("automaton", [
    st.ProductionCounter(("nosuch", 0), 1, 0, 0), st.ProductionCounter(("S", 7), 1, 0, 0), st.Coverage(["nosuch"]),
    st.Complement(st.Coverage(["nosuch"])), st.ProductAutomaton(st.SizeWindow(1, 3), st.Coverage(["T"])),
], ids=["rule", "index", "covered", "complement", "product"])
def test_a_constraint_that_names_what_the_grammar_lacks_is_refused(automaton):
    p = Grammar.from_text('S -> "a" S | "b"').price()
    calls = [lambda: st.acceptance_probability(p, automaton), lambda: st.Constrain(automaton).apply(p),
             lambda: rejection_sampler(p, automaton)]
    if isinstance(automaton, st.FoldAutomaton):
        calls.append(lambda: FoldTables(p, automaton))
    for call in calls:
        with pytest.raises(scfg.errors.UnknownName):
            call()


def test_unknown_start_states_are_refused():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    window = st.SizeWindow(1, 3)
    P = p.probabilities.array
    assert st.acceptance_probability(p, window, start_states=[2]) == pytest.approx(P[0] * P[1], rel=1e-13)
    with pytest.raises(InvalidArgument, match="99"):
        st.acceptance_probability(p, window, start_states=[99])


def test_an_inverse_applies_only_to_the_grammar_its_change_made():
    p = Grammar.from_text('S -> "a" | "b" S | "c" | "d"').price(shares={"S": [0.5, 1.5, 0.8, 1.2]})
    first = p.mask(("S", 0))
    second = first.priced.mask(("S", 1))
    with pytest.raises(Refused, match="Unmask"):
        first.inverse().apply(second.priced)
    back = first.inverse().apply(second.undo().priced).priced
    assert back.grammar == p.grammar
    assert back.probabilities.array == pytest.approx(p.probabilities.array, rel=1e-12)


@pytest.mark.parametrize("make", [
    lambda p: p.merge([["A", "B"]]), lambda p: p.inline(("S", 1), 0), lambda p: p.annotate({"A": 2}),
    lambda p: scfg.compose(p, p, "A"),
    lambda p: scfg.product(p, p), lambda p: st.DepthLimit(4).apply(p), lambda p: st.Constrain(st.SizeWindow(1, 4)).apply(p),
    lambda p: st.Word([st.Mask([("A", 0)])]).apply(p),
], ids=["merge", "inline", "annotate", "compose", "product", "depth", "constrain", "word"])
def test_an_inverse_read_from_a_record_refuses_another_grammar(make):
    p = Grammar.from_text('S -> A B | A\nA -> "a" | "b" | "c"\nB -> "a" | "b" | "c"').price()
    made = make(p)
    assert made.undo().priced.grammar == p.grammar
    other = Grammar.from_text('S -> A B | A\nA -> "a" | "b" | "c"\nB -> "a" | "b" | "z"').price()
    with pytest.raises(scfg.ScfgError):
        made.inverse().apply(other)


ARGUMENTS = {
    "a label None": lambda p: p.duplicate("factor", lambda o: None),
    "a label that is a list": lambda p: p.duplicate("factor", lambda o: [1]),
    "factor, a rule": lambda p: p.factor("expr", [0]),
    "factor, one position": lambda p: p.factor(("expr", 0), 0),
    "factor, half a production": lambda p: p.factor(("expr", 0.9), [0]),
    "factor, half a reference": lambda p: p.factor(("expr", 0), [0.9]),
    "group, one position": lambda p: p.group("factor", 1),
    "group, half positions": lambda p: p.group("factor", [0.2, 1.9]),
    "inline, a rule": lambda p: p.inline("expr", 0),
    "inline, half a reference": lambda p: p.inline(("expr", 0), 0.9),
    "a block of a rule": lambda p: st.Block("expr"),
    "a lift of a rule": lambda p: p.lift("expr"),
    "a lift of a list of names": lambda p: p.lift(["expr"]),
    "ramped at a fraction": lambda p: st.ramped(p, 4.0, 6),
    "a budget in fractions": lambda p: budget_ceiling(p, 1.5, 2),
    "a mixture in letters": lambda p: scfg.union(p, p, mixture="ab"),
    "a sampler on a word": lambda p: rejection_sampler(p, "x"),
    "a summand at a float": lambda p: st.summand_divergence(scfg.union(p, p), 1.0),
    "a window in fractions": lambda p: TokenAutomaton.token_window(1.9, 2.9),
    "a bijection in fractions": lambda p: st.Synchronisation([(("expr", 0), ("expr", 0), (0.9, 1))]),
    "a body in one string": lambda p: st.Add("expr", "abc"),
    "a sentence's body in one string": lambda p: YieldAutomaton(p.grammar, {("factor", 0): "xy"},
                                                               TokenAutomaton.sentence(["x"])),
}


@pytest.mark.parametrize("call", ARGUMENTS.values(), ids=ARGUMENTS)
def test_an_argument_of_another_kind_is_refused_by_name(call):
    with pytest.raises(WrongType):
        call(EXPRESSIONS.price())


def test_a_body_for_a_production_the_grammar_lacks_is_refused():
    with pytest.raises(scfg.errors.UnknownName):
        YieldAutomaton(EXPRESSIONS, {("nosuch", 0): ["x"]}, TokenAutomaton.sentence(["x"]))


def test_a_summand_that_is_not_there_is_refused():
    p = EXPRESSIONS.price()
    made = scfg.union(p, p)
    with pytest.raises(InvalidArgument, match="2"):
        st.summand_divergence(made, 2)
    with pytest.raises(InvalidArgument, match="2"):
        st.Select(made.record, 2).apply(made.priced)


def test_a_refinement_refuses_nan():
    refinement = st.Refinement.of(EXPRESSIONS.price().duplicate("factor", "ref"))
    coarse, fine = np.ones(len(refinement.coarse.productions)), np.ones(len(refinement.fine.productions))
    assert refinement.fibre_totals(refinement.spread_rows(coarse)).shape == coarse.shape
    coarse[1] = fine[1] = np.nan
    for call in (lambda: refinement.spread_rows(coarse), lambda: refinement.fibre_totals(fine),
                 lambda: refinement.copy_rows(fine), lambda: refinement.agreement(fine)):
        with pytest.raises(InvalidArgument, match="NaN"):
            call()


def test_a_mixture_is_read_by_its_proportions_at_any_scale():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        for mixture in ([1e308, 1e308], [5e-324, 5e-324]):
            assert scfg.union(p, p, mixture=mixture).priced.probabilities.row("union*") == pytest.approx([0.5, 0.5], rel=1e-13)


# -- the way back ------------------------------------------------------------------------------------------


@pytest.mark.parametrize("policy", [st.Keep(), Law(), Equal()], ids=["keep", "law", "equal"])
def test_the_original_pricing_is_at_hand_whatever_the_policy(policy):
    p = Grammar.from_text('S -> S A | A | "s"\nA -> "a" | "b" A | "c"').price(shares={"S": [0.5, 1, 1.5], "A": [0.6, 0.9, 1.5]})
    made = p.mask(("A", 2), shares=policy)
    back = made.undo().priced
    assert back.grammar == p.grammar and made.applied_to() is p
    same = np.allclose(back.probabilities.array, p.probabilities.array, rtol=1e-12)
    assert same == isinstance(policy, st.Keep)


# -- the selection bound of a lift and of a budget -----------------------------------------------------------


def largest_selection(grammar, shares):
    """The largest spectral radius over the matrices that pick one referenced rule per production, one by one: the row
    of a rule spreads its shares, over its production count, on the rules picked."""
    best = 0.0
    for picks in itertools.product(*(sorted(set(p.refs)) or [None] for p in grammar.productions)):
        M = np.zeros((len(grammar.rules),) * 2)
        for p, m, S in zip(grammar.productions, shares, picks):
            if S is not None:
                M[grammar.rule_index(p.rule), grammar.rule_index(S)] += m / len(grammar.rule(p.rule))
        best = max(best, float(np.abs(np.linalg.eigvals(M)).max()))
    return best


def test_the_selection_radius_is_the_largest_over_the_selections():
    g = Grammar.from_text('S -> A B | B S | "s"\nA -> S B | "a" | A A B\nB -> "b" | S A')
    p = g.price(shares={"S": [0.7, 1.4, 0.9], "A": [1.8, 0.3, 0.9], "B": [0.6, 1.4]})
    assert st.selection_radius(p) == pytest.approx(largest_selection(g, p.shares.array), rel=1e-9)
    ones = np.ones(len(g.productions))
    assert st.selection_radius(p, ones) == pytest.approx(largest_selection(g, ones), rel=1e-9)


def test_the_budget_ceiling_is_the_largest_over_its_lifts():
    g = Grammar.from_text('S -> A S | "s"\nA -> S | "a"')
    p = g.price()
    # the fragments of two nodes: one reference of a production replaced by a production of its rule
    blocks = [st.Block(q.key, {i: st.Block(r.key)}) for q in g.productions for i, S in enumerate(q.refs) for r in g.rule(S)]
    assert len(blocks) == 6
    best = 0.0
    for size in range(3):
        for chosen in itertools.combinations(blocks, size):
            new = st.Lift(chosen).skeleton(g).grammar if chosen else g
            best = max(best, largest_selection(new, np.ones(len(new.productions))))
    ceiling = budget_ceiling(p, 2, 2)
    assert ceiling.ceiling == pytest.approx(best, rel=1e-9)


REAL = Path(scfg.__file__).resolve().parent.parent / "grammars" / "real"


@pytest.mark.parametrize("name", ["c", "java", "python"])
def test_the_selection_radius_of_a_real_grammar(name):
    p = Grammar.load(REAL / f"{name}.json").price()
    radius = st.selection_radius(p)
    assert p.spectral_radius() < radius < 1
    with pytest.raises(Refused, match=r"\d+ lifts to examine, past max_lifts = 10;"):
        budget_ceiling(p, 1, 2, max_lifts=10)


def test_a_budget_over_many_rules_is_counted_and_refused():
    """`R_i -> R_{i+1} | "a"`: one fragment of two nodes at `R_i -> R_{i+1}` for each production of `R_{i+1}`."""
    n = 1500
    g = Grammar({f"R{i}": [[Ref(f"R{i + 1}")], ["a"]] if i < n - 1 else [["a"]] for i in range(n)})
    # signatures: at every rule but the last two, the referenced sets {R_{i+2}} and {}; at the last but one, {}
    kinds = 2 * (n - 2) + 1
    with pytest.raises(Refused, match=f" {1 + kinds} lifts"):
        budget_ceiling(g.price(), 1, 2, max_lifts=1000)


# -- a word takes no restriction ---------------------------------------------------------------------------


def test_a_word_names_the_steps_it_takes():
    g = Grammar.from_text('S -> B | "s"\nB -> "b"')
    assert st.Restrict([("B", 0)]).apply(g.price()).priced.grammar.rules == ("S",)
    with pytest.raises(InvalidArgument, match="Add, Graft, Reroot or Mask, got Restrict"):
        st.Word([st.Restrict([("B", 0)])])


# -- readings that stay within their bounds ------------------------------------------------------------------


def test_no_probability_of_acceptance_passes_one():
    """`S -> S S | "a"` just below critical: every derivation is accepted, so the probability is one."""
    g = Grammar.from_text('S -> S S | "a"')
    for eps in (1e-5, 1e-6, 1e-7):
        p = g.import_probabilities([0.5 - eps, 0.5 + eps])
        everything = st.NodeCounter(6)
        assert 1 - 1e-6 < st.acceptance_probability(p, everything) <= 1
        assert FoldTables(p, everything).log_acceptance() <= 0
        assert st.synchronisation_probability(p, p, st.Synchronisation.identity(g)) <= 1


def test_the_bracket_of_a_weightings_total_holds_the_total():
    """One terminal production and `n` start states that weigh it one: the total is the sum of the start weights."""
    p = Grammar.from_text('S -> "a"').price()
    rng = np.random.default_rng(0)
    for n in (3, 7, 20, 50):
        alpha = rng.uniform(0.01, 5.0, n)
        machine = Weighting(tuple(range(n)), alpha, table=lambda q, n=n: [(k, (), 1.0) for k in range(n)])
        lower, upper = machine.product(p).log_total_bracket
        exact = sum(map(Fraction, alpha.tolist()))
        with localcontext() as context:
            context.prec = 40
            log = (Decimal(exact.numerator) / Decimal(exact.denominator)).ln()
            assert Decimal(lower) <= log <= Decimal(upper)
        assert upper - lower < 1e-12


def test_the_policies_reach_every_change_of_a_cut_pricing():
    """At Law() a derivation of the new grammar has the old law's probability of its image, over the image's."""
    p = Grammar.from_text('S -> S A | A B | "s"\nA -> "a" | "b" A | B\nB -> "c" | A "d" A').price(
        charge=scfg.DiversityCharge(), shares={"S": [0.6, 1.5, 0.9]})
    for change in (st.Mask([("A", 1)]), st.Constrain(st.SizeWindow(1, 6)), st.DepthLimit(4), st.Factor(("S", 0), [1]),
                   st.Group("A", [0, 1]), st.Inline(("A", 2), 0)):
        made = change.apply(p, Law())
        assert made.priced.cut
        drawer, rng = Drawer(made.priced), np.random.default_rng(1)
        ratios = [log_probability(made.priced, d) - log_probability(p, made.back(d)) for d in (drawer.draw(rng) for _ in range(10))]
        assert np.ptp(ratios) < 1e-9
        assert made.divergence() == pytest.approx(ratios[0], abs=1e-9)


# -- the depth limits of a ramp as one change -------------------------------------------------------------------


@pytest.mark.parametrize("mode", ["grow", "full"])
@pytest.mark.parametrize("charge", [None, scfg.DiversityCharge(), np.array([1.0, 3.0])], ids=["step", "Diversity", "fixed"])
def test_a_ramp_returns_to_the_pricing_it_was_made_from(mode, charge):
    p = Grammar.from_text('S -> "(" S ")" S | "a"').price(charge=charge, shares=np.array([0.7, 1.3]))
    given = {} if p.family is not None else {"new_charge": lambda production: 1.0}
    change = p.ramped(2, 4, mode, **given)
    assert change.applied_to() is p
    back = change.undo().priced
    assert back.grammar == p.grammar
    np.testing.assert_allclose(back.charge.array, p.charge.array, rtol=1e-12)
    np.testing.assert_allclose(back.shares.array, p.shares.array, rtol=1e-12)
    for new, old in change.correspondence.items():
        if old:
            texts = [[s if isinstance(s, str) else None for s in g.production(*k).body]
                     for g, k in ((change.priced.grammar, new), (p.grammar, old[0]))]
            assert texts[0] == texts[1]
        else:
            assert new[0] == change.priced.grammar.start
    for d in change.priced.sample(40, seed=5):
        k = d.production.index  # the start chooses the limit
        original = change.back(d)
        assert original.tokens == d.tokens and original.production.rule == "S"
        assert original.height <= 2 + k if mode == "grow" else original.height == 2 + k
        assert change.forward(original, summand=k) == d
        assert change.forward(original).production.index == max(original.height - 2, 0)  # the lowest limit it meets
    tall = next(d for d in p.sample(500, seed=3) if d.height > 4)
    with pytest.raises(Refused, match="height"):
        change.forward(tall)
    for wrong in (3, -1):
        with pytest.raises(InvalidArgument, match="summand"):
            change.forward(original, summand=wrong)


# -- an undo undone ---------------------------------------------------------------------------------------------


def test_undoing_an_undo_applies_the_change_again():
    p = Grammar.from_text('E -> E "+" T | T\nT -> "x" | "y" | "(" E ")"').price(shares=np.array([0.5, 1.5, 0.6, 1.5, 0.9]))
    q = Grammar.from_text('Z -> "z" Z | "w"').price()
    for change in (p.depth_limit(4), p.depth_limit(4, "full"), p.constrain(st.SizeWindow(3, 9)), scfg.product(p, p),
                   scfg.union(p, q), scfg.compose(p, q, "T"), p.ramped(3, 4), p.exact_depth_limit(4)):
        again = change.undo().undo()
        assert again.priced.grammar == change.priced.grammar, change
        assert again.applied_to().grammar == p.grammar


# -- what a refusal says to do ----------------------------------------------------------------------------------


def test_masking_a_rules_only_production_names_the_restriction_that_does_it():
    p = Grammar.from_text('S -> "if" C | "if" C E\nC -> "c"\nE -> "else" C').price()
    with pytest.raises(Refused, match=r"structure\.Restrict\(\[\('E', 0\)\]\)"):
        p.mask([("E", 0)])
    assert st.Restrict([("E", 0)]).apply(p).priced.grammar == Grammar.from_text('S -> "if" C\nC -> "c"')
    with pytest.raises(Refused) as nothing_left:  # the start has no derivation left: a restriction is refused too
        p.mask([("C", 0)])
    assert "Restrict" not in str(nothing_left.value)


def test_the_start_is_named_where_the_other_rule_must_not_be_it():
    p = Grammar.from_text('S -> "a" S | "b"').price()
    for refused in (lambda: scfg.compose(p, p, "S"), lambda: st.context_law(p, "S", 1.0)):
        with pytest.raises(scfg.ScfgError, match="must not be the start, and 'S' is the start"):
            refused()


# -- sentences and their marks ------------------------------------------------------------------------------------

ENGLISH = '''
s -> np vp
np -> "she" | "stars" | np pp
vp -> "saw" np | "saw" np pp | vp pp
pp -> "with" np
'''


def test_a_word_that_is_no_token_of_the_grammar_is_named():
    from scfg import parse_by_theorem as parsing
    p = Grammar.from_text(ENGLISH).price()
    words = ["she", "saw", "wombats"]
    for read in (lambda: parsing.surprisal(p, words), lambda: parsing.next_token_odds(p, words),
                 lambda: scfg.estimation.em(p, parsing.sentence_counts([words]), 1),
                 lambda: p.constrain(YieldAutomaton(p.grammar, TokenAutomaton.sentence(words)))):
        with pytest.raises(scfg.ScfgError, match="'wombats'"):
            read()
    with pytest.raises(scfg.ScfgError) as known:  # every word is a token: none is named as unknown
        parsing.surprisal(p, ["she", "saw", "saw"])
    assert "no token" not in str(known.value)


def test_a_mark_drops_what_crosses_it_and_forces_no_constituent():
    from scfg import parse_by_theorem as parsing
    p = Grammar.from_text(ENGLISH).price()
    words = ["she", "saw", "stars", "with", "stars"]

    def spans(tree, at=0):
        found, here = [], at
        children = iter(tree.children)
        for symbol in tree.production.body:
            if isinstance(symbol, Ref):
                below, here = spans(next(children), here)
                found += below
            else:
                here += 1
        return [*found, (at, here)], here

    parses = parsing.k_best_parses(p, words, 10)
    marked = parsing.k_best_parses(p, words, 10, marks=[(1, 3)])
    crossing = [d for d in parses if any(i < 1 < j < 3 or 1 < i < 3 < j for i, j in spans(d)[0])]
    assert len(parses) == 3 and len(crossing) == 1
    assert set(marked) == set(parses) - set(crossing)
    assert sum((1, 3) in spans(d)[0] for d in marked) == 1  # the other parse has no node over the marked words


def test_the_rules_of_a_yield_constraint_have_short_names():
    g = Grammar.from_text(ENGLISH)
    words = ["she", "saw", "stars", "with", "stars"] + ["with", "stars"] * 6
    law = g.price().constrain(YieldAutomaton(g, TokenAutomaton.sentence(words)), shares=Law())
    names = law.priced.grammar.rules
    assert len(set(names)) == len(names) and max(map(len, names)) <= len("np#17-17.99")
    assert f"s#0-{len(words)}" in names  # the whole sentence, from word 0 to its end
    states = law.record.product.rule_state
    assert len({states[R] for R in names if R in states}) == len(names) - 1  # the full state of each, but the fresh start


def test_the_span_form_lists_only_the_splits_whose_parts_the_grammar_spells(monkeypatch):
    """On `S -> S S | "a"` and `a^12` the items are the 78 nonempty spans, and the splits are the 12 single tokens and
    one per pair of neighbouring spans, `C(13, 3) = 286`; a rule that spells no part of the sentence has no item."""
    listed = {}
    module = sys.modules["scfg.structure.span_form"]
    build = module.synchronised_skeleton

    def counted(grammar, labels, next, kept, start, *, copies, **rest):
        listed["copies"] = len(copies)
        listed["labels"] = sum(1 for c in copies for _ in labels(c))
        return build(grammar, labels, next, kept, start, copies=copies, **rest)

    monkeypatch.setattr(module, "synchronised_skeleton", counted)
    p = Grammar.from_text('S -> S S | "a" | B B B\nB -> "b" | B B').price()
    form = span_form(p, ["a"] * 12)
    assert listed == {"copies": 78, "labels": 12 + 286}
    assert len(form.items) == 78 and len(form.grammar.productions) == 298


def test_a_statement_of_java_parses():
    """`return this + … + this ;`, 41 tokens: whatever the grouping, a parse writes each of the 20 `this` once."""
    java = Path(__file__).resolve().parents[1] / "grammars" / "real" / "java.json"
    p = Grammar.load(java, start="statement").price()
    form = span_form(p, ["return", "this"] + ["+", "this"] * 19 + [";"])
    assert form.expected_counts() @ [q.content.tokens.count("this") for q in p.grammar.productions] == pytest.approx(20)


# -- the acceptance probability off the state masses; the fold tables' own memory check; digits of near laws ------------
def test_the_acceptance_probability_of_a_fold_automaton_needs_no_product():
    from scfg.structure import constrain

    g = scfg.Grammar.from_text('E -> E "+" T | T\nT -> T "*" F | F\nF -> "(" E ")" | "x"')
    p = g.price()
    for automaton in (st.HeightWindow(1, 8), st.Coverage("F"), st.NodeCounter(6)):
        by_product = constrain.log_acceptance_probability(p, automaton, max_productions=10**6)  # a keyword: the product
        assert constrain.log_acceptance_probability(p, automaton) == pytest.approx(by_product, abs=1e-12)
    with pytest.raises(scfg.Refused):  # past the product's own limit, and read all the same
        constrain.log_acceptance_probability(p, st.HeightWindow(1, 60), max_productions=50)
    assert -1 < constrain.log_acceptance_probability(p, st.HeightWindow(1, 60)) < 0


def test_a_law_too_near_critical_for_the_tables_is_read_off_the_product():
    from scfg.structure.constrain import log_acceptance_probability

    g = scfg.Grammar.from_text('S -> S S | "b"')
    near = [log_acceptance_probability(g.import_probabilities({"S": [0.5 - e, 0.5 + e]}), st.HeightWindow(1, 6))
            for e in (1e-6, 1e-9, 1e-11)]
    q = 0.0
    for _ in range(6):  # the chance of height at most h at the critical law
        q = 0.5 + 0.5 * q * q
    assert near[1:] == pytest.approx([math.log(q)] * 2, abs=1e-8) and near[0] == pytest.approx(math.log(q), abs=1e-5)


def test_fold_tables_refuse_before_they_tabulate():
    p = scfg.Grammar.from_text('S -> S S S | "b"').price()
    with pytest.raises(scfg.Refused, match="GiB"):
        FoldTables(p, st.NodeCounter(5000))
    with pytest.raises(scfg.Refused, match="GiB"):
        FoldTables(p, st.NodeCounter(50), max_memory=1000)
    assert FoldTables(p, st.NodeCounter(5), max_memory=None).log_acceptance() == pytest.approx(0.0, abs=1e-12)


def test_the_divergence_of_nearly_equal_laws_keeps_its_digits():
    from scfg.estimation import merge_back

    p = scfg.Grammar.from_text('s -> A A\nA -> "a" | "b"').price()
    change = p.annotate({"A": 2})
    every = list(scfg.enumerate(p, 0, 4))
    for x in (1e-2, 1e-4, 1e-5):  # the forgotten law is 1/4 (1 +- 2.4 x^2): the divergence is 2.88 x^4 to first order
        fine = change.grammar.import_probabilities({"s": [0.4, 0.1, 0.1, 0.4], "A_1": [0.5 + x, 0.5 - x],
                                                    "A_2": [0.5 - x, 0.5 + x]})
        kl, mass = merge_back(fine, change, base_shares=p).divergence_on(every)
        assert mass == pytest.approx(1.0, abs=1e-14) and kl == pytest.approx(2.88 * x**4, rel=1e-3)


def test_the_record_of_a_word_prints_on_one_line():
    from scfg.structure.primitives import Add, Graft, Word

    p = scfg.Grammar.from_text('S -> "a" S | "b"').price()
    change = Word([Graft({"u": [[scfg.Ref("S")], ["t"]]}), Add("S", [scfg.Ref("u")])]).apply(p)
    assert repr(change.record) == "<WordRecord of 2 steps: a grammar of 1 rules and 2 productions changed, 0 rules pruned>"
