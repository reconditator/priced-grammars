"""The tolerances a caller relies on, each held at its value: an input or a result just inside is taken, one just outside
is refused. The numbers are written out here, so a change of a constant in the package shows."""

import itertools
import math

import numpy as np
import pytest

import scfg
from scfg import Drawer, dial, domain, measure, phases, solve
from scfg.errors import InvalidArgument, Refused, ScfgError, SolveFailed
from scfg.estimation import em
from scfg.estimation.em import CompleteCounts
from scfg.moves import tune
from scfg.operator import is_supersolution
from scfg.priced import implied_charge, price
from scfg.recursive import OUTLET, RecursiveChain
from scfg.structure.automaton import SizeWindow
from scfg.sweep import Sweep, ramp


def test_a_law_row_is_read_within_1e_9_of_one():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    for miss in (1e-10, -1e-10):
        g.import_probabilities({"S": [0.3, 0.7 + miss]})
    for miss in (1e-8, -1e-8, 5e-4):
        with pytest.raises(ScfgError, match="sum to 1"):
            g.import_probabilities({"S": [0.3, 0.7 + miss]})


def test_a_share_row_is_read_within_1e_9_of_its_count():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    for miss in (1e-10, -1e-10):
        g.price(shares={"S": [0.6, 1.4 + miss]})
    for miss in (1e-8, -1e-8, 1e-3):
        with pytest.raises(ScfgError, match="n_R = 2"):
            g.price(shares={"S": [0.6, 1.4 + miss]})


def test_a_float_row_of_a_recursive_program_is_read_within_1e_9_of_one():
    def program(miss):
        return RecursiveChain({"A": {"e": {"x": 0.5, "y": 0.5 + miss}, "x": OUTLET, "y": OUTLET}})

    program(1e-10), program(-1e-10)
    for miss in (1e-8, -1e-8, -5e-3):
        with pytest.raises(InvalidArgument, match="not one"):
            program(miss)


def test_a_solve_stopped_early_is_returned_only_within_a_residual_of_1e_10():
    """`solve_system` asked to stop Newton loosely, from a far start: what comes back solves `x = Φ(x)` to `1e-10`
    relatively, by `Φ` written out here, or the solve raises. Both happen among the four requests."""
    g = scfg.Grammar.from_text('S -> S S | "a" | "b" S')
    shares, charge = np.array([1.8, 0.6, 0.6]), np.ones(3)
    system = solve.global_system(g, charge, shares)
    refused = returned = 0
    for rtol in (1e-13, 1e-1, 0.5, 1.0):
        try:
            x = float(solve.solve_system(system, x0=np.array([30.0]), rtol=rtol)[0][0])
        except SolveFailed:
            refused += 1
            continue
        returned += 1
        phi = 3 / (1.8 / (1 + 2 * x) + 0.6 / 1 + 0.6 / (1 + x))
        assert abs(phi - x) <= 1.001e-10 * x
    assert refused and returned


def test_a_state_a_little_below_the_solved_charge_is_not_a_supersolution():
    """`S → S S | a` at equal shares and charge one: `x = 2 / (1/(1 + 2x) + 1)`, that is `x² = x + 1`: `Γ̄` is the
    golden ratio. A state below it by a relative `1e-9` is no supersolution (at `Γ̄` itself the rounding of one evaluation is allowed for)."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    system = solve.global_system(g, np.ones(2), np.ones(2))
    x = (1 + np.sqrt(5)) / 2
    assert is_supersolution(system, np.array([x]))
    assert is_supersolution(system, np.array([x * 1.01]))
    for below in (1e-9, 5e-5):
        assert not is_supersolution(system, np.array([x * (1 - below)]))


def test_em_raises_when_the_fit_falls_by_a_millionth():
    """The fit a count function reports may fall by its rounding (`1e-9` relatively), not by `1e-6` of itself."""
    p = scfg.Grammar.from_text('S -> S S | "a" | "b"').price()
    corpus = p.sample(40, seed=3)

    class Reported(CompleteCounts):
        """Counts the corpus; reports the fits it is given."""

        def __init__(self, fits):
            super().__init__(corpus)
            self.fits = itertools.chain(fits, itertools.repeat(fits[-1]))

        def log_fit(self, pricing, original, kept):
            return next(self.fits)

    em(p, Reported([-100.0, -100.0 * (1 + 1e-11), -100.0]), 2)
    with pytest.raises(SolveFailed, match="fit fell"):
        em(p, Reported([-100.0, -100.0 * (1 + 1e-6)]), 1)


@pytest.mark.parametrize("method", ["lm", "gauss_newton", "newton"])
def test_every_searched_step_of_the_tuner_passes_armijos_test(method):
    """`Obj(η + tΔ) ≤ Obj(η) + c t (∇Obj · Δ)` at every round, with the objective and its gradient recomputed here
    (central differences of `½‖Γ̄(σ(η)) − target‖²`); `c = 0.9` asks for much more than a decrease, so steps are cut."""
    g = scfg.Grammar.from_text('S -> S T | "a" | T\nT -> T T | "b" | "c" S')
    target = g.price(shares={"S": [1.7, 0.4, 0.9], "T": [1.2, 0.5, 1.3]}).solved_charge.array
    c, cut = 0.9, 0

    def objective(eta):
        weight = np.exp(eta)
        shares = weight * g.n[g.prod_rule] / np.bincount(g.prod_rule, weight)[g.prod_rule]
        return 0.5 * float(np.sum((g.price(shares=shares).solved_charge.array - target) ** 2))

    run = tune(g.price(), dict(zip(g.rules, target)), method=method, armijo=c, search=True)
    assert len(run.rounds) >= 3
    for k, r in enumerate(run.rounds[:5]):
        eta, after = run.logits[k], run.logits[k + 1]
        gradient = np.array([(objective(eta + h) - objective(eta - h)) / 2e-5 for h in 1e-5 * np.eye(len(eta))])
        room = 1e-9 * objective(eta) + 1e-13
        assert objective(after) <= objective(eta) + c * float(gradient @ (after - eta)) + room
        cut += r.armijo_exponent > 0
    assert cut  # the test refused at least one longer step


def test_avoiding_a_production_the_law_never_reaches_has_mass_exactly_one():
    """`S` reaches `T` only through a production whose probability is below the smallest double: a derivation avoids
    `T`'s productions with mass exactly one, not one up to the rounding of a solve."""
    g = scfg.Grammar.from_text('S -> S S | "a" S | "c" | "b" S S S | T\nT -> "x" T | "y"')
    for seed in range(8):
        weight = np.random.default_rng(seed).normal(0, 1, len(g.productions))
        weight[4] = -900.0  # S → T
        total = np.array([np.logaddexp.reduce(weight[g.prod_rule == R]) for R in range(2)])
        p = price(g, log_shares=weight + (np.log(g.n) - total)[g.prod_rule])
        assert p.probabilities.array[4] == 0.0
        assert measure.avoidance_mass(p, ("T", 0)) == 1.0


@pytest.mark.parametrize("seed", [0, 1, 1348, 2699])  # at the last two a solve that is not cut off leaves 1e-33
def test_a_production_the_law_never_reaches_has_a_chance_of_use_of_exactly_zero(seed):
    """`B` reaches `D` only through a production whose probability is below the smallest double, and nothing else of `B`
    leaves `B`: the chance of a use of `D -> A` from `B` is zero, not the rounding of the solve that finds the others."""
    g = scfg.Grammar.from_text('C -> A B B | A D | B D D\nA -> B D\nB -> "b" | B B B | D\nD -> A | A C D | "d"')
    weight = np.random.default_rng(seed).normal(0, 1, len(g.productions))
    weight[g.production_positions["B", 2]] = -900.0
    total = np.array([np.logaddexp.reduce(weight[g.prod_rule == R]) for R in range(len(g.rules))])
    p = price(g, log_shares=weight + (np.log(g.n) - total)[g.prod_rule])
    assert p.probabilities["B", 2] == 0.0
    assert measure.use_probability(p, ("D", 0), start="B") == 0.0
    assert measure.use_probability(p, ("D", 0), start="A") > 0.0


def test_two_radii_are_one_within_1e_9():
    """`A → A | B | a`, `B → B | b`, stays `1/2` and `1/2 − miss`: a double pole at `A` where the two radii are read as
    one, a simple one where they are two."""
    g = scfg.Grammar.from_text('A -> A | B | "a"\nB -> B | "b"')
    for miss, order in ((0.0, [2, 1]), (1e-10, [2, 1]), (1e-8, [1, 0]), (1e-3, [1, 0])):
        assert dial.pole_order(g, np.array([0.5, 0.25, 0.25, 0.5 - miss, 0.5 + miss])).tolist() == order


@pytest.mark.parametrize("miss, returned", [(1e-10, True), (1e-7, False), (1e-3, False)])
def test_a_ramp_is_returned_only_within_a_residual_of_1e_9(monkeypatch, miss, returned):
    """The ramp's identity `ln q = ln p − λς − ln Z`, relative to the size of its terms, at a solve whose `ln Z` is moved
    by `miss` times that size."""
    sweep = Sweep(scfg.Grammar.from_text('S -> S S | "a"').price(), budget=0.05)
    staleness, solved = sweep._staleness(12, 25, 16, ()), ramp._bracketed_solve
    size = 1 + abs(solved(staleness, 4.0)[0])  # at most the size of the terms

    def moved(route, lam):
        z, u = solved(route, lam)
        return z + miss * size, u

    monkeypatch.setattr(ramp, "_bracketed_solve", moved)
    if returned:
        assert ramp.solve_ramp(staleness, 4.0).residual >= 0.9 * miss * size
    else:
        with pytest.raises(SolveFailed, match="stationarity identity"):
            ramp.solve_ramp(staleness, 4.0)


def test_a_use_of_at_most_1e_8_is_not_counted_as_positive():
    """`S → a | b` with the uses of `b` held to at most `t`, the objective: the vertex is `(1 − t, t)`, and `positive`
    counts the entries above `1e-8` of the largest."""
    g = scfg.Grammar.from_text('S -> "a" | "b"')
    b = scfg.target.Expect({("S", 1): 1.0})
    for t, positive in ((1e-9, 1), (1e-8, 1), (1.1e-8, 2)):
        got = scfg.target.linear_objective(g, b, [b <= t])
        assert got.vertex["S", 1] == pytest.approx(t, rel=1e-6) and got.positive == positive


# -- one limit, 1e-9, for every table a caller hands over -------------------------------------------------------------
G = scfg.Grammar.from_text('S -> S S | "a"')


def _image_target(miss):
    window = SizeWindow(1, 2)
    states = [state for state, mass in measure.image_law(G.price(), window).items() if mass > 0]
    target = dict.fromkeys(states, 0.0)
    target[states[0]], target[states[1]] = 0.3, 0.7 + miss
    return measure.closest_image_law(G.price(), window, target)


def _share_accounted(miss):
    p = scfg.Grammar.from_text('S -> "a" | "b"').price(charge=np.array([1.0, 3.0]))
    return implied_charge(p.grammar, p.solved_charge.array * (1 + miss), p.solved_charge_through.array, p.shares.array)


READS_A_TABLE = {
    "a law at a share scale": lambda miss: dial.read_off_at_scale(G, np.array([0.3, 0.7 + miss]), 2.0),
    "a law's phase": lambda miss: phases.phase(G, np.array([0.3, 0.7 + miss])),
    "a law's visits": lambda miss: measure.law_visits(G, np.array([0.3, 0.7 + miss])),
    "a law's pressure": lambda miss: measure.law_pressure(G, np.array([0.3, 0.7 + miss]), 0.5),
    "an image law": _image_target,
    "the quotas of a stratified draw": lambda miss: Drawer(G.price()).stratified(3, [0.3, 0.7 + miss], seed=0),
    "the coefficients of a share mixture": lambda miss: scfg.mix(G.price(), G.price(), coefficients=[0.3, 0.7 + miss]),
    "the flow of expected uses": lambda miss: scfg.from_expected_counts(G, np.array([1.0, 2.0 * (1 + miss)])),
    "the harmonic identity of share-accounted data": _share_accounted,
}


@pytest.mark.parametrize("reads", READS_A_TABLE.values(), ids=READS_A_TABLE)
def test_a_table_is_read_within_1e_9(reads):
    for miss in (0.0, 1e-10, -1e-10):
        reads(miss)
    for miss in (1e-8, -1e-8, 5e-4):
        with pytest.raises((InvalidArgument, Refused)):
            reads(miss)


def test_a_log_weight_table_is_a_law_within_1e_12():
    def proper(miss):
        return domain.classify(G, np.log([0.3, 0.7 * (1 + miss)])).proper

    assert proper(0.0) and proper(2e-13) and not proper(1e-10) and not proper(-1e-10)


def test_a_dearest_chain_is_read_at_its_own_rate_and_not_a_thousandth_past_it():
    """`S → S S | a` at the law `(0.3, 0.7)` and unit charge: the discounted mean is `0.6 e^t`, at most one up to
    `t = ln(5/3)`; every vector is then its Perron vector. The rows of the law and of a pricing are held as closely."""
    law, unit, edge = np.array([0.3, 0.7]), np.ones(2), math.log(5 / 3)
    for vector in (None, np.ones(1)):
        assert measure.law_chain(G, law, edge, unit, vector=vector).row.array[0] == pytest.approx(1.0, rel=1e-12)
        with pytest.raises(InvalidArgument):
            measure.law_chain(G, law, edge + 5e-4, unit, vector=vector)
    for miss in (5e-4, -5e-4):
        with pytest.raises(InvalidArgument):
            measure.law_chain(G, law + [0.0, miss], 0.1, unit)
    p = G.price()
    rate = measure.chain_rate(p)
    assert measure.dearest_chain(p, rate).row.array[0] <= 1 + 1e-12
    with pytest.raises(InvalidArgument):
        measure.dearest_chain(p, rate + 2e-4)
