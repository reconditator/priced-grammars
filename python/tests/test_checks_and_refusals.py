"""Checks that guard an answer, and refusals, each held at a case where it decides.

A check that repeats what the code before it already ensures is never seen to fail, and a refusal behind a rare
condition is never met: here the solve before the check is made to miss, or the rare condition is built by hand. Every
expected value is computed here, by hand, in decimals or in exact fractions.
"""

import dataclasses
import decimal
import math
import warnings
from collections import Counter

import numpy as np
import pytest
import scipy.sparse as sp

import scfg
from grammars import branching
from scfg import chart, domain, domain_line, estimation, finishing
from scfg._frozen import read_only
from scfg.certify import ConvergenceBracket, certify_radius, verify
from scfg.counting import SizeTables
from scfg.errors import InvalidArgument, Refused, WrongType
from scfg.solve import global_system
from scfg.solve_bracket import upper_bracket
from scfg.structure import automaton_product, recharge_emphasis
from scfg.structure.automaton import SizeWindow
from scfg.sweep import Laps, Sweep, ramp
from scfg.sweep.laps import ForcedLaw, Ranges
from scfg.sweep.laps.forced_skeleton import _geom
from scfg.target import uses
from scfg.target.problem import CountProblem

G = scfg.Grammar.from_text


# -- certificates and solves -------------------------------------------------------------------------------------------


def test_a_block_certificate_with_a_row_in_two_blocks_is_rejected():
    """A partition covers every row once. Both blocks here have radius 1/2, below the certificate's bound, so the row
    given twice is the only fault."""
    half = np.array([[0.5, 0.0], [0.0, 0.5]])
    single = certify_radius(np.array([[0.5]]))
    once = dataclasses.replace(single, vector=np.ones(2), bound=0.6, blocks=(np.array([0]), np.array([1])))
    assert verify(half, once)
    assert verify(half, dataclasses.replace(once, blocks=(np.array([0, 1]),)))
    assert not verify(half, dataclasses.replace(once, blocks=(np.array([0]), np.array([0, 1]))))


def test_the_expected_charge_of_a_law_is_solved_once_more_on_what_the_first_solve_missed(monkeypatch):
    """`Γ̄ = d + MΓ̄`: here `Γ̄(S) = 1 + 3/4 Γ̄(S) + 1/4 Γ̄(T)`, `Γ̄(T) = 1 + 1/4 Γ̄(S) + 1/4 Γ̄(T)`, so `(8, 4)`. With a
    linear solve wrong by a relative `1e-6` the second solve, on the residual, leaves its square."""
    g = G('S -> T S | "a" | S S\nT -> S T | "b"')
    solve = chart.resolvent_solve
    monkeypatch.setattr(chart, "resolvent_solve", lambda *a, **k: solve(*a, **k) * (1 + 1e-6 * np.array([1, -1])))
    got = chart._law_expected_charge(g, np.array([0.25, 0.5, 0.25, 0.25, 0.75]), np.ones(5), False)
    assert np.all(np.abs(got / [8.0, 4.0] - 1) <= 1e-11)


def test_no_upper_bracket_is_sought_from_a_state_that_is_not_finite():
    """A state with an infinite entry gives None at once: no arithmetic is done on it, so no warning of numpy's is seen."""
    system = global_system(G('S -> A | "a"\nA -> "b" | S'), np.ones(4), np.ones(4))
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        assert upper_bracket(system, np.array([1.5, np.inf])) is None
        assert upper_bracket(system, np.array([1.5, 0.0])) is None


def test_the_complement_iteration_takes_a_rule_that_surely_finishes():
    """`H(e) = 𝟙 − T_Q(𝟙 − e)` at `S → S S | a`, `(1/4, 3/4)`: `H(0) = 0`, and `H(e) = (1 − (1 − e)²)/4`."""
    g, Q = G('S -> S S | "a"'), np.array([0.25, 0.75])
    assert finishing.complement_iterate(g, Q, np.array([0.0]), 3).tolist() == [0.0]
    assert finishing.complement_iterate(g, Q, np.array([0.5]))[0] == pytest.approx(3 / 16, rel=1e-15)


def test_a_read_only_view_of_a_writable_array_is_copied():
    """The view cannot be written, its base can: the value kept must not follow the base."""
    base = np.arange(3.0)
    view = base[:]
    view.flags.writeable = False
    kept = read_only(view)
    base[0] = 7.0
    assert kept.tolist() == [0.0, 1.0, 2.0] and not kept.flags.writeable
    assert read_only(kept) is kept  # an array that owns its memory read-only is kept as it is


# -- counting and lines --------------------------------------------------------------------------------------------------


def test_the_tilt_bound_of_the_tail_is_the_tilted_total_over_the_tilt():
    """`S → a S | b` at `(1/2, 1/2)`: `Z(y) = Σ_n (y/2)^n = (y/2)/(1 − y/2)`, and the bound beyond `H` is `Z(y) y^{−H}`,
    not below the tail `2^{−H}`."""
    p = G('S -> "a" S | "b"').import_probabilities({"S": [0.5, 0.5]}, charge=scfg.UnitCharge())
    H = 40
    tail = SizeTables.of(p, horizon=H).mass_remainder
    H = tail.size_strata.horizon
    assert 1 < tail.y < 2
    bound = math.log(tail.y / 2 / (1 - tail.y / 2)) - H * math.log(tail.y)
    assert tail.log_tilt()[0] == pytest.approx(bound, rel=1e-12) and bound >= -H * math.log(2)


def test_the_two_probes_of_an_end_lie_between_the_base_and_the_end(monkeypatch):
    """The kind of an end is read at the last interior probe and at one further inside, never on the other side of the
    base: with a bracket as wide as the distance to the end the second probe is half way."""
    g, base = G('S -> S S | "a"'), np.log([0.3, 0.7])
    end = domain.line_exit(g, base, [1.0, 0.0]).upper
    assert end.kind == "critical"  # there 4 P(S→SS) e^t P(S→a) = 1
    assert end.t == pytest.approx(-math.log(4 * 0.3 * 0.7), rel=1e-9)
    near, probes, solve = end.inner / 2, [], domain_line._solve
    monkeypatch.setattr(domain_line, "_solve", lambda g, table, s: (probes.append((table - base)[0]), solve(g, table, s))[1])
    reached = np.array([True])
    kind, *_ = domain_line._end_reading(g, base, np.array([1.0, 0.0]), 0, reached, ConvergenceBracket(near, 2 * near, True, True),
                                        domain_line._components(g, reached))
    assert probes == pytest.approx([near, near / 2]) and kind == "undecided"


# -- the sweeps ------------------------------------------------------------------------------------------------------------


def test_the_error_bound_of_a_ramp_is_twice_what_its_identity_misses():
    """`2ε`, `ε = max_c |ln q_c − (ln p_c − λς_c − ln Z)| + |ln Σ q|`, read here off the law the ramp carries; and the same
    number at the stage that installs it."""
    sweep = Sweep(branching(), budget=0.05)
    stage = sweep.stage(1)
    route = sweep._staleness(stage.frontier, stage.last, stage.draws, ())
    solved = ramp.solve_ramp(route, stage.strength)
    u, log_p = solved.member.log_class_law, solved.member.classes.log_mass
    live = np.isfinite(u)
    exact = np.max(np.abs(u - (log_p - solved.strength * solved.staleness - solved.member.log_Z))[live]) + abs(np.logaddexp.reduce(u))
    assert solved.law_error_bound == 2 * solved.residual and solved.law_error_bound >= 2 * exact - 1e-13
    assert dataclasses.replace(solved, residual=0.25).law_error_bound == 0.5
    assert stage.law_error_bound == pytest.approx(solved.law_error_bound, abs=1e-11) and stage.law_error_bound < 1e-10


def test_a_ramp_is_followed_down_as_well_as_up_from_a_nearby_strength():
    """Where one step from the nearby strength does not lead to the root, shorter ones toward the wanted strength do, and
    their end is the law of the bracketed solve."""
    from test_sweep import _skewed_chain

    route = Sweep(_skewed_chain(), budget=0.05)._staleness(40, 1000, 1000, ())
    for start, wanted in ((50.0, 1.0), (1.0, 50.0)):
        near = ramp.solve_ramp(route, start)
        lowest = np.maximum(near.member.log_class_law, ramp.LOG_FLOOR)
        assert ramp._joint_newton(route, wanted, near.member.log_Z, lowest) is None  # one step does not
        found = ramp._continued(route, wanted, near)
        assert found is not None
        log_Z, u = ramp._bracketed_solve(route, wanted)
        assert found[0] == pytest.approx(log_Z, abs=1e-9)
        np.testing.assert_allclose(np.exp(found[1]), np.exp(u), atol=1e-9)


def test_a_reading_equal_to_the_budget_meets_it():
    """V.D24: a stage stops at a reading at most the budget; at the reading itself, no step is taken, and one double below
    it one is."""
    reading = Laps(branching(), budget=0.5).stage(1).readings[0].upper
    at = Laps(branching(), budget=reading).stage(1)
    assert at.met and at.steps == 0 and at.reading.upper == reading
    below = Laps(branching(), budget=float(np.nextafter(reading, 0.0))).stage(1)
    assert below.met and below.steps > 0


@pytest.mark.parametrize("x", [0.5, -0.5, 1e-9, -1e-9, 0.0, 3.0])
def test_a_geometric_sum_in_logarithms(x):
    """`ln Σ_{q=a}^{b} e^{qx}` against the sum itself, `-inf` where it is empty."""
    a, b = np.array([0, 2, 5, 3]), np.array([3, 9, 5, 2])
    got = _geom(x, a, b)
    for k in range(3):
        assert got[k] == pytest.approx(math.log(math.fsum(math.exp(q * x) for q in range(a[k], b[k] + 1))), abs=1e-14)
    assert got[3] == -np.inf


@pytest.mark.parametrize("beta", [0.98, 0.95])
def test_the_powered_sum_of_a_rule_with_many_stays_holds_the_exact_value(beta):
    """`S → a₁ S | … | a₆₀ S | x` at `1/128` each and `68/128`, sixty forced stays, each uniform on the sixty: the powered sum
    of order `β` is `60^{(1−β)·60} Y`, `Y = 60·128^{−β} Y + (17/32)^β`, in 50 digits; it lies strictly inside the bracket."""
    g = G("S -> " + " | ".join(f'"a{i}" S' for i in range(60)) + ' | "x"')
    base = g.import_probabilities({"S": [1 / 128] * 60 + [68 / 128]}, charge=scfg.UnitCharge())
    got = ForcedLaw(base, Ranges((60,), (1,))).powered_sum(beta)
    with decimal.localcontext(prec=50):
        D = decimal.Decimal
        b = D(beta)
        plain = (D(17) / 32) ** b / (1 - 60 * D(128) ** -b)
        exact = D(60) ** ((1 - b) * 60) * plain
        assert D(got.lower) < exact < D(got.upper) and got.upper <= got.lower * (1 + 1e-6)


# -- the estimators and the targets --------------------------------------------------------------------------------------


def test_pseudo_shares_on_a_grammar_of_ten_rules():
    """VI.D6, rule by rule: `(cnt(R) m̂ + N m⁰)/(cnt(R) + N)`, the counts taken off the derivations here, `m̂` the plug-in's
    shares, `m⁰` equal shares; masses that differ from rule to rule."""
    g = G("\n".join(f'R{i} -> R{i + 1} | "a{i}" R{i + 1} | "b{i}"' for i in range(9)) + '\nR9 -> "u" | "v"')
    law = {f"R{i}": [0.45, 0.45, 0.1] for i in range(9)} | {"R9": [0.3, 0.7]}
    corpus = g.import_probabilities(law).sample(100, seed=0)
    seen = Counter(node.production.rule for d in corpus for node in d.nodes())
    masses = {R: 1.0 + k for k, R in enumerate(g.rules)}
    got = scfg.estimate(g, corpus, estimation.PseudoShares(masses)).shares
    plain = scfg.estimate(g, corpus).shares
    assert len(seen) == 10
    for q in g.productions:
        n, N = seen[q.rule], masses[q.rule]
        assert got[q.key] == pytest.approx((n * plain[q.key] + N) / (n + N), rel=1e-13)


def test_a_generalised_round_asks_for_a_function_that_proposes():
    """Refused before a round is run, and also when none is asked for."""
    p = G('S -> S S | "a"').price()
    for rounds in (0, 2):
        with pytest.raises(WrongType, match="propose is a function"):
            estimation.generalised_em(p, estimation.complete_counts(p.sample(5, seed=0)), rounds, None)


def test_a_share_vector_without_one_of_its_rules_says_so():
    """`{rule: row}` for one of two rules: the message says a value is missing, not that a row has a wrong sum."""
    g = G('S -> S T | "a"\nT -> "b" | "c"')
    with pytest.raises(InvalidArgument, match="given for every production"):
        scfg.moves.ceiling_bound(g, {"S": [1.5, 0.5]})


def test_the_crossover_is_kept_only_when_every_condition_it_dropped_holds():
    """`S → S S | a | b` at `(0.3, 0.3, 0.4)`: the expected uses are `2.5 (0.3, 0.3, 0.4)`. Conditions left open are
    dropped, and the answer without them is the base's uses: kept when both hold there, not when only one does."""
    g = G('S -> S S | "a" | "b"')
    at_most = sp.csr_matrix(np.array([[0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]))
    for bounds, kept in (((1.0, 2.0), True), ((0.5, 2.0), False), ((1.0, 0.5), False)):
        problem = CountProblem.of(g, np.log([0.3, 0.3, 0.4]), at_most, np.array(bounds), ["<=", "<="])
        found = uses._crossover(problem, problem.inequalities, np.array([0.75, 0.75, 1.0, 0.5, 0.5]))
        assert (found is not None) is kept
        if kept:
            assert found[0] == pytest.approx([0.75, 0.75, 1.0], rel=1e-12) and not found[2].any()


# -- structure -------------------------------------------------------------------------------------------------------------


def test_the_emphasis_of_a_re_charge_is_read_on_one_skeleton():
    """VII.D16: two grammars with the same production keys and other bodies have no re-charge between them."""
    p, q = G('S -> S "x" | "a"').price(), G('S -> S S | "a"').price()
    with pytest.raises(InvalidArgument, match="not on one skeleton"):
        recharge_emphasis(p, q)


def test_a_product_that_runs_out_of_memory_is_refused_with_its_size(monkeypatch):
    """The refusal gives the source's two productions and the widest one's two references."""
    def out_of_memory(*_):
        raise MemoryError

    monkeypatch.setattr(automaton_product, "_build", out_of_memory)
    with pytest.raises(Refused, match=r"out of memory while building\): 2 source productions, up to 2 references each"):
        automaton_product.product_skeleton(G('S -> S S | "a"'), SizeWindow(1, 4))
