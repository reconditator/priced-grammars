"""The pricing core on the inputs that are easy to get wrong: a caller's own arrays, numbers at the ends of the
double range, not-a-number entries, misspelt names, copies and pickles, and what a certificate claims.

Every expected value is computed here without the package: a closed form, exact fractions, an enumeration.
"""

import copy
import dataclasses
import importlib
import inspect
import itertools
import math
import pathlib
import pickle
import re
import subprocess
import sys
import warnings
from fractions import Fraction

import numpy as np
import pytest
import scipy.sparse as sp

import scfg
from scfg import (
    ComponentCharge,
    DataCharge,
    Derivation,
    DiversityCharge,
    Grammar,
    GrammarError,
    InvalidArgument,
    Ref,
    ScfgError,
    SolveFailed,
    UnknownName,
    WrongType,
    bracket,
    certificate,
    certify,
    charge,
    domain,
    families,
    flat,
    graph,
    linear,
    logsolve,
    maps,
    operator,
    positivity_condition,
    priced,
    solve,
    solve_calculus,
)
from scfg.structure import HeightAutomaton

NAN = float("nan")
GRAMMARS = pathlib.Path(__file__).resolve().parents[1] / "grammars"


def tail_recursion():
    """`S → a | b⟨S⟩`: at unit charge and equal shares `x = 2/(1 + 1/(1 + x))`, that is `x² = 2`."""
    return Grammar({"S": [["a"], ["b", Ref("S")]]})


def expression():
    """Seven productions on two nested recursions."""
    return Grammar.from_text('expr -> expr "+" term | term\nterm -> term "*" factor | factor\n'
                             'factor -> "x" | "1" | "(" expr ")"')


def exact_solved_charge(costs):
    """The solved charge of one rule of terminal productions at `1 + cost` and equal shares: their harmonic mean."""
    return len(costs) / sum(1 / (1 + Fraction(c)) for c in costs)


# -- a caller's arrays are copied ----------------------------------------------------------------------------


def test_changing_the_charge_array_after_pricing_changes_no_certified_claim():
    g, a, m = tail_recursion(), np.ones(2), np.ones(2)
    p = g.price(charge=a, shares=m)
    a *= 5.0
    m[:] = (0.1, 1.9)
    cert = p.certificate()
    lo, hi = (Fraction(float(end["S"])) for end in cert.bracket)
    assert lo * lo <= 2 <= hi * hi and hi - lo < Fraction(1, 10**12)  # x² = 2
    # P(S → a) = Γ̄/(2·1) = √2/2, inside the certified rows
    assert Fraction(float(cert.output_lo["S", 0])) ** 2 <= Fraction(1, 2) <= Fraction(float(cert.output_hi["S", 0])) ** 2


def test_a_cut_pricing_and_a_supplied_charge_keep_their_own_arrays():
    g = tail_recursion()
    resolved = scfg.charge.resolve(np.ones(2), g)
    assert not resolved.values.flags.writeable
    a = np.ones(2)
    result = solve.solve(g, a, np.ones(2), cut=True)
    a *= 7.0
    assert result.solved_charge_lo[0] ** 2 <= 2 <= result.solved_charge_hi[0] ** 2


def test_the_arrays_of_a_result_cannot_be_written():
    p = tail_recursion().price()
    for array in (p.solution.solved_charge, p.solution.charge, p.solution.solved_charge_lo, p.solution.solved_charge_hi,
                  p.solved_charge.array, p.probabilities.array):
        with pytest.raises(ValueError):
            array[0] = 1.0


def test_a_share_step_keeps_its_own_arrays():
    g, gamma, new = tail_recursion(), np.ones(2), np.array([1.001, 0.999])
    step = solve_calculus.share_step(g, gamma, np.ones(2), np.array([math.sqrt(2)]), new)
    before = step.start(0.01)
    gamma *= 9.0
    new[:] = (0.1, 1.9)
    assert before is not None and np.array_equal(step.start(0.01), before)


def test_a_certificate_keeps_the_vector_it_was_checked_on():
    M, u = np.array([[0.5, 0.0], [0.0, 0.25]]), np.ones(2)
    cert = certify.certify_radius(M, candidates=(u,))
    u[:] = -1.0
    assert cert.finite and certify.verify(M, cert)


# -- copies and pickles ----------------------------------------------------------------------------------------


def copies(value):
    return pickle.loads(pickle.dumps(value)), copy.deepcopy(value)


def test_a_grammar_can_be_copied_and_pickled():
    g = Grammar({"S": [["a"], (["b", Ref("S")], {"cost": 2, "label": "more"})], "U": [["u"]]}, start="S")
    for c in copies(g):
        assert c == g and c.rules == ("S",) and c.pruned == g.pruned and c.start == "S"
        assert [(q.body, q.cost, q.label) for q in c.productions] == [(q.body, q.cost, q.label) for q in g.productions]
        assert np.array_equal(c.C, g.C) and c.price().solved_charge["S"] == g.price().solved_charge["S"]


@pytest.mark.parametrize("make", [
    lambda g: g.price(),
    lambda g: g.price(charge=DiversityCharge()),
    lambda g: g.price().recharge({("expr", 0): 0.5}),
    lambda g: g.flat_base(),
    lambda g: g.import_probabilities({"expr": [0.3, 0.7], "term": [0.2, 0.8], "factor": [0.5, 0.4, 0.1]}),
], ids=["step", "diversity", "recharged", "flat base", "imported"])
def test_a_pricing_can_be_copied_and_pickled(make):
    p = make(expression())
    for c in copies(p):
        assert np.array_equal(c.probabilities.log, p.probabilities.log) and c.grammar == p.grammar
        assert c.cut == p.cut and (c.imported is None) == (p.imported is None) and c.base == p.base
        theirs, ours = c.certificate(), p.certificate()
        for a, b in zip(theirs.bracket, ours.bracket):
            assert np.array_equal(a.array, b.array)
        assert not c.solution.solved_charge.flags.writeable and not c.probabilities.array.flags.writeable
        assert c.sample(3, seed=5) == p.sample(3, seed=5)


def test_the_records_can_be_copied_and_pickled():
    g = expression()
    p = g.price()
    records = [p.certificate(), p.mask(("factor", 0)), scfg.union(p, g.price()), scfg.estimate(g, p.sample(20, seed=1)),
               scfg.stall_guard(p), p.resolved_charge, families.certified_exports(g), families.ledger(g, [1.0, 2.0, 3.0]),
               scfg.as_line("escort", p), scfg.as_line("escort", p).exit(), linear.component_row_sums(p),
               bracket.row_bounds(p), scfg.Drawer(p), positivity_condition.check_family(DiversityCharge(), [g])]
    for record in records:
        for c in copies(record):
            assert type(c) is type(record)


def test_a_constrained_grammar_remembers_its_constraint_through_a_copy():
    first = expression().price().constrain(HeightAutomaton(5), start_states=None, max_productions=10_000).priced
    again = first.constrain(HeightAutomaton(4), start_states=None, max_productions=10_000).priced
    for c in copies(first):
        there = c.constrain(HeightAutomaton(4), start_states=None, max_productions=10_000).priced
        assert there.grammar == again.grammar and np.array_equal(there.probabilities.log, again.probabilities.log)


def test_an_error_crosses_a_process_boundary_whole():
    with pytest.raises(scfg.NotProductive) as caught:
        Grammar({"S": [["a", Ref("T")]], "T": [[Ref("T")]]})
    for c in copies(caught.value):
        assert type(c) is scfg.NotProductive and c.rules == caught.value.rules and str(c) == str(caught.value)


# -- the ends of the double range --------------------------------------------------------------------------------


def balanced():
    """`R → a | ⟨R⟩⟨R⟩`: at charge 1 on both, `x = 2/(1 + 1/(1 + 2x))`, that is `x² = x + 1`: the golden ratio."""
    return Grammar({"R": [["a"], [Ref("R"), Ref("R")]]})


def tower(height):
    """`A_0 → ⟨A_1⟩⟨A_1⟩, …`: the solved charge of `A_i` at unit charge is `2^{height−i+1} − 1`."""
    rules = {f"A{i}": [[Ref(f"A{i + 1}")] * 2] for i in range(height)}
    return Grammar({**rules, f"A{height}": [["c"]]})


@pytest.mark.parametrize("make, charge", [
    (expression, 1e308), (expression, 1e-308), (balanced, 5e307), (lambda: tower(1100), 1.0),
], ids=["too large", "too small", "through a production", "a tower"])
def test_solved_charges_beyond_a_double_are_refused_at_once_and_said_so(make, charge):
    g = make()
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        with pytest.raises(SolveFailed, match="leave the range of a double"):
            g.price(charge=np.full(len(g.productions), charge))


@pytest.mark.parametrize("exponent", [-1000, -300, 0, 300, 1000])
def test_within_the_range_the_scale_of_the_charge_moves_nothing_else(exponent):
    c = 2.0**exponent
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        p = balanced().price(charge=np.full(2, c))
    x = Fraction(p.solved_charge["R"]) / Fraction(c)
    assert abs(x * x - x - 1) < Fraction(1, 10**12)
    assert p.probabilities["R", 0] == pytest.approx((1 + math.sqrt(5)) / 4, rel=1e-13)
    tall = tower(900).price()
    assert tall.solved_charge["A0"] == pytest.approx(float(2**901 - 1), rel=1e-12)


def test_a_probability_is_at_most_one():
    # one production per rule: its probability is one, whatever the charge
    g = Grammar({"A": [["a", Ref("B")]], "B": [[Ref("C"), Ref("C")]], "C": [["c", Ref("D")]], "D": [["d"]]})
    for seed in range(200):
        P = g.price(charge=np.random.default_rng(seed).uniform(0.1, 9.0, 4)).probabilities
        assert np.all(P.array <= 1.0) and np.all(P.log <= 0.0) and np.allclose(P.array, 1.0, rtol=1e-14)


def test_a_charge_below_the_smallest_double_is_shown_by_its_logarithm():
    """`B_i → ⟨B_{i+1}⟩⟨B_{i+1}⟩`, each rule a component: the variety `2^{2^{12}}` at the top, so the Diversity
    charge, its reciprocal, is `e^{−4096 ln 2}`."""
    rules = {f"B{i}": [[Ref(f"B{i + 1}")] * 2] for i in range(12)}
    p = Grammar({**rules, "B12": [["x"], ["y"]]}).price(charge=DiversityCharge())
    assert p.solved_charge.array[0] == 0.0
    shown = re.search(r"solved charge e\^(-[0-9.]+)", repr(p))
    assert shown and float(shown.group(1)) == pytest.approx(-4096 * math.log(2), rel=1e-4)


# -- what a certificate claims ----------------------------------------------------------------------------------


def test_the_upper_bound_factor_bounds_the_exact_solved_charge():
    rng = np.random.default_rng(7)
    cases = [[0, 1]] + [rng.integers(0, 50, rng.integers(2, 7)).tolist() for _ in range(300)]
    for costs in cases:
        p = Grammar({"R": [([f"t{i}"], {"cost": int(c)}) for i, c in enumerate(costs)]}).price()
        factor = p.certificate().upper_bound_factor
        assert exact_solved_charge(costs) <= Fraction(factor) * Fraction(p.solved_charge["R"])
        assert 1.0 <= factor <= 1.0 + 1e-12


def test_the_subcriticality_certificate_holds_for_the_stored_mean_matrix():
    small = [Grammar.load(GRAMMARS / name) for name in ("equi-probable-basic.json", "expr.json", "json_value.json")]
    for g in (tail_recursion(), expression(), balanced(), *small):
        p = g.price()
        cert, M = p.certificate().subcriticality, p.mean_matrix()
        assert cert.finite and certify.verify(M, cert) and certify.verify(sp.csr_matrix(M), cert)


def test_a_vector_over_blocks_on_a_cycle_certifies_nothing():
    B = np.array([[0.0, 2.0], [2.0, 0.0]])  # eigenvalues 2 and −2
    parts = [np.array([0]), np.array([1])]
    with pytest.raises(InvalidArgument, match="acyclic"):
        certify.certify_radius(B, parts=parts, block_candidate=np.ones(2))
    with pytest.raises(InvalidArgument, match=r"linear\.blocks"):
        linear.spectral_radius(B, parts)
    assert linear.spectral_radius(B) == pytest.approx(2.0)


@pytest.mark.parametrize("digits", [12, 13, 14, 15])
def test_a_law_written_to_a_few_digits_finishes(digits):
    """`S → a | c | ⟨S⟩` at thirds rounded down: the mean matrix is 1/3, so a derivation finishes."""
    g = Grammar({"S": [["a"], ["c"], [Ref("S")]]})
    q = [round(1 / 3, digits)] * 3
    for point in (domain.classify(g, np.log(q)), domain.classify(g, rows=q)):
        assert point.kind == "interior" and not point.conditioned


def test_a_supercritical_law_is_conditioned_on_finishing():
    """`S → a | ⟨S⟩⟨S⟩` at (1/3, 2/3): mean 4/3, and `z = 1/3 + 2z²/3` has the least root 1/2."""
    point = domain.classify(Grammar({"S": [["a"], [Ref("S"), Ref("S")]]}), np.log([1 / 3, 2 / 3]))
    assert point.conditioned and point.log_total == pytest.approx(math.log(1 / 2), rel=1e-12)


def test_the_depth_test_certifies_nothing_at_depth_zero():
    sys_ = operator.global_system(tail_recursion(), np.ones(2), np.ones(2))
    root = np.array([math.sqrt(2)])
    for factor in (0.3, 0.9, 1.5, 4.0):
        assert not certificate.depth_test(sys_, factor * root, root, depth=0).certifies


def test_a_far_rung_is_reached_in_few_steps():
    """`R → a | b` at charges 1 and 2: the rung `r` weighs each charge `u` by `u^r`: the mean
    `(1 + 2·2^r)/(1 + 2^r)`, tending to the least charge as `r → −∞`."""
    g = Grammar({"R": [["a"], (["b"], {"cost": 1})]})
    sys_ = operator.global_system(g, np.array([1.0, 2.0]), np.ones(2))
    calls = 0
    plain = operator.mean_shape_operator

    def counted(*args):
        nonlocal calls
        calls += 1
        return plain(*args)

    for r in (-10.0, -1e3, -1e5):
        with pytest.MonkeyPatch.context() as patch:
            patch.setattr(operator, "mean_shape_operator", counted)
            calls = 0
            found = operator.rung_fixed_point(sys_, r).expected_charge[0]
        assert found == pytest.approx((1 + 2 * 2.0**r) / (1 + 2.0**r), rel=1e-10)
        assert calls < 200


def false_certificates():
    """Certificates about the matrix `(0.6)`, whose radius is 0.6, that no reading of it supports."""
    one, make = np.ones(1), certify.FinitenessCertificate
    yield make("infinite", 1.15, vector=one, rows=np.array([0, 0]))  # the row counted twice: 0.6 + 0.6
    yield make("infinite", 0.5, vector=one, rows=np.array([0]))  # below the threshold
    for rows in ([3], [-1], [0.0], [], [[0]], [True]):
        yield make("infinite", 1.15, vector=one, rows=np.array(rows))
    for blocks in (([5],), ([-1],), ([0, 0],), ([0], [0]), ([0.0],), ()):
        yield make("finite", 0.7, vector=one, blocks=tuple(np.array(b) for b in blocks))
    yield make("finite", 0.7, vector=one, entry_error=NAN)
    yield make("finite", 0.7, vector=np.array([NAN]))
    yield make("finite", NAN, vector=one)


def test_a_false_certificate_does_not_verify():
    B = np.array([[0.6]])
    assert certify.verify(B, certify.certify_radius(B))
    for false in false_certificates():
        assert certify.verify(B, false) is False
    twice = np.array([[0.3, 0.3, 0.0], [0.3, 0.3, 0.0], [0.0, 0.0, 1.5]])  # radii 0.6 and 1.5
    true = certify.certify_radius(twice)
    assert true.verdict == "infinite" and certify.verify(twice, true)
    assert not certify.verify(twice, dataclasses.replace(true, rows=np.array([0, 1]), vector=np.ones(3)))


def test_a_partition_that_repeats_or_misses_a_row_is_refused():
    B = np.array([[0.5, 0.0], [0.2, 0.5]])
    assert linear.spectral_radius(B, [np.array([0]), np.array([1])]) == pytest.approx(0.5)
    for parts in ([np.array([0]), np.array([0])], [np.array([0]), np.array([2])], [np.array([0]), np.array([-1])]):
        with pytest.raises(InvalidArgument, match="every row once"):
            linear.spectral_radius(B, parts)


def test_a_line_whose_end_is_not_found_claims_only_what_was_certified():
    """`A → B | a`, `B → C`, `C → A | c`. The cycle weighs `e^(−8 + 2^−52 t)` at `t`: the line leaves the interior at
    `t = 2^55`, far beyond where the sum of its three log-weights is still resolved."""
    g = Grammar.from_text('A -> B | "a"\nB -> C\nC -> A | "c"')
    line = scfg.line_exit(g, [0.0, -1.0, 0.0, -8.0, -1.0], [1 + 2.0**-52, 0.0, -1.0, 0.0, 0.0])
    end = line.upper
    assert end.kind == "undecided" and end.bracket is None and math.isnan(end.t) and math.isnan(line.interval[1])
    assert 0 < line.certified_interval[1] == end.inner == end.reached < 2.0**55
    assert line.certified_interval[0] == -math.inf  # there the cycle only loses weight
    whole = domain.Line("slice", g, "A", line.base, line.direction)
    for read in (lambda: whole.end(1), whole.interval):
        with pytest.raises(scfg.Undecided, match="certified interior up to"):
            read()
    assert whole.end(-1) is None


# -- charges below the smallest double ------------------------------------------------------------------------------


def doubling(n):
    """`R_i → a | ⟨R_{i+1}⟩⟨R_{i+1}⟩` for `i < n`, `R_n → a | b`."""
    return Grammar({**{f"R{i}": [["a"], [Ref(f"R{i + 1}")] * 2] for i in range(n)}, f"R{n}": [["a"], ["b"]]})


def derivations(n):
    """Of `doubling(n)`: `R_i` has `N_i = N_{i+1}² + 1` derivations, `N_n = 2`, and at equal shares the variety of the
    Diversity pricing below a production is their number."""
    counts = [2]
    for _ in range(n):
        counts.append(counts[-1] ** 2 + 1)
    return counts[::-1]


def log_shares_by_hand(counts, exits):
    """The log-shares the chart reads off the law that takes `a` at `R_i` with probability `exits[i]`, at the charge
    `(1, 1/N_{i+1}²)`: on the cut no production reads another rule, so `m_p = 2 Q_p γ_p / Σ_q Q_q γ_q`."""
    out = []
    for i, q in enumerate(exits[:-1]):
        log_gamma = -2 * math.log(counts[i + 1])
        row = math.log(q + (1 - q) * math.exp(log_gamma))
        out += [math.log(2 * q) - row, math.log(2 * (1 - q)) + log_gamma - row]
    return np.array([*out, math.log(2 * exits[-1]), math.log(2 * (1 - exits[-1]))])


@pytest.mark.parametrize("n", [6, 10, 14])
def test_a_law_is_read_at_a_charge_below_the_smallest_double(n):
    """At 11 rules `ln γ(R_0) = −834`: the float view of the charge is 0 and its logarithm is not."""
    g, counts = doubling(n), derivations(n)
    base = g.price(charge=DiversityCharge())
    assert base.charge.log[1] == pytest.approx(-2 * math.log(counts[1]), rel=1e-12)
    law = np.tile([0.75, 0.25], n + 1)
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        p = g.import_probabilities(law, charge=DiversityCharge())
        assert p.shares.log == pytest.approx(log_shares_by_hand(counts, [0.75] * (n + 1)), rel=1e-11, abs=1e-11)
        assert p.probabilities.array == pytest.approx(law, rel=1e-11)
        assert p.imported.residual < 1e-11
        assert p.imported.share_error < 1e-9 if n == 6 else p.imported.share_error == math.inf  # no bound, and said so

        again = g.import_probabilities(law, charge=base.resolved_charge)  # the same charge, handed over as resolved
        assert again.shares.log == pytest.approx(p.shares.log, rel=1e-12, abs=1e-12) and again.cut

        flat_law = scfg.FlatBase(0.4).build(g, DiversityCharge())
        totals = [0.8]  # Σ x^size over the derivations of R_n, …, R_0 at x = 0.4
        for _ in range(n):
            totals.append(0.4 * (1 + totals[-1] ** 2))
        exits = [0.4 / t for t in totals[::-1]]
        assert flat_law.probabilities.array[::2] == pytest.approx(exits, rel=1e-9)
        assert flat_law.shares.log == pytest.approx(log_shares_by_hand(counts, exits), rel=1e-9, abs=1e-9)

        unit = scfg.UnitBase().build(g, DiversityCharge())  # charge 1, equal shares: P(a) = x/2 at R with charge x
        solved = [1.0]
        for _ in range(n):
            solved.append(2 / (1 + 1 / (1 + 2 * solved[-1])))
        exits = [x / 2 for x in solved[::-1]]
        assert unit.shares.log == pytest.approx(log_shares_by_hand(counts, exits), rel=1e-9, abs=1e-9)

        tilted = domain.slice_tilt(base, "size", math.log(0.9))
        # the base's law is uniform, its rows (1, N_{i+1}²)/N_i, so Z_i = 0.9 (1 + N_{i+1}² Z_{i+1}²)/N_i
        log_total, log_exits = math.log(0.9), [math.log(0.5)]
        for k in range(n - 1, -1, -1):
            stop = math.log(0.9) - math.log(counts[k])
            log_total = np.logaddexp(stop, stop + 2 * math.log(counts[k + 1]) + 2 * log_total)
            log_exits.append(stop - log_total)
        assert tilted.probabilities.log[::2] == pytest.approx(log_exits[::-1], rel=1e-9, abs=1e-9)


@pytest.mark.parametrize("stay, leave", [(-2000.0, 0.0), (0.0, -2000.0), (0.0, 0.0), (-3.0, 5000.0)])
def test_a_law_is_read_where_the_charges_of_one_component_are_far_apart(stay, leave):
    """`S → a | b⟨S⟩` with probabilities 3/4, 1/4: `x = 3/4 γ_a + 1/4 (γ_b + x)`, so `x = γ_a + γ_b/3`, and the shares are
    `2·(3/4) γ_a/x` and `2·(1/4)(γ_b + x)/x`."""
    g, log_gamma = tail_recursion(), np.array([leave, stay])
    with np.errstate(over="ignore"):
        resolved = charge.Resolved(np.exp(log_gamma), True, log_values=log_gamma)
    got = priced.log_read_off(g, np.log([0.75, 0.25]), resolved)
    top = max(leave, stay)
    x = math.exp(leave - top) + math.exp(stay - top) / 3
    want = [math.log(1.5) + leave - top - math.log(x), math.log(0.5 * (math.exp(stay - top) + x) / x)]
    assert got == pytest.approx(want, rel=1e-12, abs=1e-12)  # a logarithm of 5000 is stored to 1e-12


def test_an_export_vector_beyond_the_floats_prices_by_its_logarithm():
    g = doubling(12)
    base = g.price(charge=DiversityCharge())
    again = families.export_vector_pricing(g, families.exports(base))
    assert again.charge.log == pytest.approx(base.charge.log, rel=1e-12, abs=1e-12)
    assert again.probabilities.array == pytest.approx(base.probabilities.array, rel=1e-9)


def test_the_family_check_compares_charges_the_floats_show_as_zero():
    class Skewed(DiversityCharge):
        """The Diversity charge, one production of every rule twice as dear when the grammar has a rule `_top`."""

        def log_of_component(self, grammar, component, below):
            logs = np.array(super().log_of_component(grammar, component, below))
            if "_top" in grammar.rule_positions:
                logs[-1] += math.log(2.0)
            return logs

    g, counts = doubling(11), derivations(11)
    report = positivity_condition.check_family(DiversityCharge(), g)
    assert report.ok and report.least_charge == (0.0,)
    assert report.log_least_charge[0] == pytest.approx(-2 * math.log(counts[1]), rel=1e-12)
    found = positivity_condition.check_family(Skewed(), g)
    assert any(f.startswith("locality") and "('R0', 1)" in f for f in found.failures)


def test_the_line_of_greatest_entropy_refuses_a_charge_that_is_supplied():
    with pytest.raises(scfg.Refused, match="fixed charge"):
        scfg.as_line("max_entropy", tail_recursion(), DiversityCharge())


# -- what a certificate reports, and what it costs --------------------------------------------------------------------


def epochs_of_the_stopping_rule(charges, stays):
    """The first epoch at which the exact iteration `x ← n/Σ 1/(γ_p + c_p x)` from zero moves by at most `min γ/2`."""
    x, epoch = Fraction(0), 0
    while True:
        epoch += 1
        new = len(charges) / sum(1 / (Fraction(c) + k * x) for c, k in zip(charges, stays))
        if abs(new - x) <= Fraction(min(charges)) / 2:
            return epoch
        x = new


def test_the_stopping_rule_runs_on_each_component_at_its_own_tolerance():
    g = Grammar({"S": [["a"], [Ref("S"), Ref("S")], [Ref("T")]], "T": [["b"], [Ref("T"), Ref("T"), Ref("T")]]})
    gamma = [100.0, 100.0, 100.0, 0.25, 8.0]
    cert = priced.price(g, gamma, cut=True).certificate()
    alone = (epochs_of_the_stopping_rule([100, 100, 100], [0, 2, 0]), epochs_of_the_stopping_rule([Fraction(1, 4), 8], [0, 3]))
    assert cert.stopping_epochs == max(alone)
    assert cert.stopping_tolerance == 0.125 and cert.log_least_charge == pytest.approx(math.log(0.25))


def test_a_certificate_does_not_wait_for_a_stopping_rule_that_takes_long(monkeypatch):
    """`R_i → a | ⟨R_i⟩⟨R_{i+1}⟩⟨R_{i+1}⟩`: up the chain the two charges of a rule lie ever further apart, and the epochs
    the rule needs multiply with them."""
    n, calls = 14, 0
    g = Grammar({**{f"R{i}": [[Ref(f"R{i + 1}")] * 2 + [Ref(f"R{i}")], ["a"]] for i in range(n)}, f"R{n}": [["a"], ["b"]]})
    p = g.price(charge=DiversityCharge())
    plain = logsolve.LogSystem.phi

    def counted(self, *args):
        nonlocal calls
        calls += 1
        return plain(self, *args)

    monkeypatch.setattr(logsolve.LogSystem, "phi", counted)
    p.certificate(max_epochs=1)  # the rest of the certificate
    rest, calls = calls, 0
    cert = p.certificate(max_epochs=200)
    assert cert.stopping_epochs is None and calls - rest < 200
    assert cert.subcriticality.finite and cert.supersolution
    assert cert.log_least_charge == pytest.approx(float(p.charge.log.min()))


def test_a_certificate_of_a_deep_pricing_warns_of_nothing():
    g = doubling(200)
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        cert = g.price(charge=DiversityCharge()).certificate()
    assert cert.width == math.inf and cert.stopping_tolerance == 0.0 and math.isfinite(cert.log_least_charge)


def test_a_component_family_searches_what_lies_below_only_when_asked(monkeypatch):
    searches, plain = 0, graph.reachable

    def counted(*args, **kwargs):
        nonlocal searches
        searches += 1
        return plain(*args, **kwargs)

    g, counts = doubling(8), derivations(8)
    monkeypatch.setattr(graph, "reachable", counted)
    p = g.price(charge=DiversityCharge())
    assert searches == 0 and p.charge.log[1] == pytest.approx(-2 * math.log(counts[1]))


# -- the rung axis --------------------------------------------------------------------------------------------------


@pytest.mark.filterwarnings("error")
def test_no_fixed_point_is_made_up_where_the_state_runs_off_to_infinity():
    """At `r = 0` and equal shares `Φ_0(x)(R)` is the plain average of `γ_p + Σ c_p x` over the rule. Here every average
    of the references is one, so `Φ_0(x) ≥ min x + min γ` and there is no fixed point, though the relative residual
    `|Φ_0(x) − x|/x` falls to a rounding along a state that grows without bound."""
    g = Grammar.from_text('S -> A S | A | "a"\nA -> S S | "a" | S')
    rng = np.random.default_rng(5)
    for _ in range(20):
        sys_ = operator.global_system(g, rng.uniform(0.1, 5.0, 6), np.ones(6))
        for r in (0.0, 1.0):
            with pytest.raises(SolveFailed, match=f"at r = {r:g}: .*at r ≥ 0"):
                operator.rung_fixed_point(sys_, r)
    three = operator.global_system(Grammar.from_text('R -> "t" | "u" | "v" | R R'), np.ones(4), np.ones(4))
    assert operator.rung_fixed_point(three, 0.0).expected_charge[0] == pytest.approx(2.0)  # x = 1 + 2x/4


# -- names, numbers and types a caller gets wrong ------------------------------------------------------------------


def test_a_misspelt_name_is_refused_wherever_a_mapping_is_read():
    g = expression()
    p = g.price()
    full = {q.key: 1.0 for q in g.productions}
    theta = {q.key: -3.0 for q in g.productions}
    for read in (lambda: g.price(charge={**full, ("trem", 0): 9.0}),
                 lambda: g.price(warm_start={**dict(p.solved_charge), "trem": 1.0}),
                 lambda: p.recharge({("trem", 0): 1.0}),
                 lambda: solve_calculus.sensitivity(p, {("trem", 0): 1.0}),
                 lambda: domain.classify(g, {**theta, ("trem", 0): 1.0})):
        with pytest.raises(UnknownName, match="trem"):
            read()


def test_not_a_number_is_refused_by_name():
    g = expression()
    p, n = g.price(), len(g.productions)
    bad = np.ones(n)
    bad[2] = NAN
    name = re.escape(repr(g.productions[2].key))
    for read in (lambda: p.recharge(bad), lambda: p.recharge({g.productions[2].key: NAN}),
                 lambda: solve_calculus.sensitivity(p, dgamma=bad), lambda: solve_calculus.sensitivity(p, dm=bad),
                 lambda: domain.classify(g, bad), lambda: g.price(charge=bad),
                 lambda: solve.structural_bound(g, bad, np.ones(n)), lambda: operator.global_system(g, bad, np.ones(n)),
                 lambda: solve_calculus.share_step(g, np.ones(n), np.ones(n), p.solved_charge.array, bad)):
        with pytest.raises((InvalidArgument, GrammarError), match=name):
            read()
    with pytest.raises(InvalidArgument):
        g.price(warm_start={"term": NAN})
    for read in (lambda: linear.spectral_radius(np.array([[NAN]])), lambda: certify.certify_radius(np.eye(1), log_scale=NAN),
                 lambda: scfg.as_line("escort", p).table(NAN)):
        with pytest.raises(InvalidArgument):
            read()


def test_a_wrong_kind_of_argument_is_one_of_the_package_errors():
    g = expression()
    p = g.price()
    body = {"S": [["a"]]}
    for read in (lambda: Grammar({"S": [(["a"], {"cost": "abc"})]}), lambda: Grammar({"S": None}), lambda: Grammar([body]),
                 lambda: Grammar.from_text(None), lambda: g.price(charge=["a"] * len(g.productions)),
                 lambda: g.price(warm_start=[1.0]), lambda: scfg.as_line("escort", "x"),
                 lambda: scfg.as_line("max_entropy", "x"), lambda: domain.slice_table(g, None, 1.0),
                 lambda: scfg.stall_guard(g), lambda: scfg.stall_guard(p, draws=True), lambda: scfg.stall_guard(p, draws=2.5),
                 lambda: certificate.certify(g), lambda: linear.component_row_sums(g), lambda: families.exports(g)):
        with pytest.raises(ScfgError):
            read()
    for read in (lambda: scfg.as_line("escort", "x"), lambda: certificate.certify(g)):
        with pytest.raises(WrongType):
            read()


def test_an_argument_of_the_wrong_form_is_refused_by_a_sentence():
    g = tail_recursion()
    p = g.price()
    a, b = ("S", 0), ("S", 1)
    sys_ = operator.global_system(g, np.ones(2), np.ones(2))
    frame = certificate.depth_test(sys_, 1.5 * np.ones(1), np.array([math.sqrt(2)]))
    for error, match, call in (
            (WrongType, "named", lambda: p.share_transfer(0, 1, 0.1)),
            (UnknownName, "share_transfer", lambda: p.share_transfer(a, ("T", 0), 0.1)),
            (WrongType, "delta", lambda: p.share_transfer(a, b, None)),
            (InvalidArgument, "nan", lambda: p.share_transfer(a, b, NAN)),
            (WrongType, "name of a rule", lambda: Grammar({"S": [["a"]]}, start=["S"])),
            (InvalidArgument, "boolean mask", lambda: g.restricted(np.array([True]))),
            (InvalidArgument, "boolean mask", lambda: g.restricted(np.array([True, True, False]))),
            (InvalidArgument, "boolean mask", lambda: g.restricted(np.array([0, 1]))),
            (InvalidArgument, "depth", lambda: certificate.depth_test(sys_, np.ones(1), np.ones(1), depth=1.5)),
            (InvalidArgument, "depth", lambda: frame.slack_at(1.5)),
            (InvalidArgument, "entry 'S' is NaN", lambda: domain.potential_shift(g, [NAN])),
            (UnknownName, "trem", lambda: domain.potential_shift(g, {"S": 1.0, "trem": 1.0})),
            (InvalidArgument, "no grammar", lambda: positivity_condition.check_family(DiversityCharge(), [])),
            (WrongType, "PricedGrammar", lambda: positivity_condition.check_family(DiversityCharge(), [p])),
            (InvalidArgument, "entry_error", lambda: certify.certify_radius([[0.5]], entry_error=-1.0)),
            (InvalidArgument, "entry_error", lambda: certify.certify_radius([[0.5]], entry_error=NAN)),
            (InvalidArgument, "one value per production", lambda: flat.is_flat(g, [1.0])),
            (InvalidArgument, r"entry \('S', 1\) is NaN", lambda: flat.is_flat(g, [0.5, NAN])),
            (InvalidArgument, "is NaN", lambda: operator.remainder(sys_, [NAN], [1.0])),
            (InvalidArgument, "u = 1 ", lambda: operator.mean_shape_operator(sys_, lambda u: u - 1)(np.ones(1))),
            (InvalidArgument, "certify", lambda: certificate.certify_cut(p))):
        with pytest.raises(error, match=match):
            call()
    with pytest.raises(AttributeError, match="'Grammar' object has no attribute 'nosuch'"):
        g.nosuch  # noqa: B018
    assert g.restricted([True, False])[0].productions == g.rule("S")[:1]


def test_the_family_check_reads_one_grammar_and_counts_what_it_charged():
    class OnlySmall(DataCharge):
        """A family that fails on every grammar with a token `t`, which only the extended grammar has."""

        def of(self, content):
            return 0.0 if "t" in content.tokens else 1.0

    one = positivity_condition.check_family(DiversityCharge(), expression())
    assert one.ok and len(one.least_charge) == 1 and one.localities_tested == 1
    report = positivity_condition.check_family(OnlySmall(), [expression()])
    assert report.localities_tested == 0 and [f for f in report.failures if f.startswith("locality")]


def test_a_sensitivity_outside_the_floats_is_refused_with_what_to_do():
    g = doubling(11)
    with pytest.raises(InvalidArgument, match="outside the range of a double"):
        solve_calculus.sensitivity(g.price(charge=DiversityCharge()), dm={("R0", 0): 0.1})


def test_a_numpy_integer_is_an_integer():
    p = expression().price()
    assert scfg.stall_guard(p, draws=np.int64(500)) == scfg.stall_guard(p, draws=500)


def test_a_function_of_a_pricing_reads_a_record_that_carries_one():
    change = expression().price().mask(("factor", 0))
    p = change.priced
    assert certificate.certify(change).spectral_radius == p.certificate().spectral_radius
    assert np.array_equal(solve_calculus.sensitivity(change, dgamma=np.ones(len(p.grammar.productions))).array,
                          solve_calculus.sensitivity(p, dgamma=np.ones(len(p.grammar.productions))).array)
    assert np.array_equal(bracket.row_bounds(change).hi, bracket.row_bounds(p).hi)
    assert linear.component_row_sums(change)[-1].radius == linear.component_row_sums(p)[-1].radius
    assert np.array_equal(families.exports(change).array, families.exports(p).array)
    assert scfg.stall_guard(change) == scfg.stall_guard(p)


def test_the_family_check_reports_an_error_of_the_family_itself():
    class ByReferences(DataCharge):
        def of(self, content):
            return 1 / content.ref_count

    class Missing(ComponentCharge):
        def of_component(self, *args, **kwargs):
            raise KeyError("no such table")

    class OnlyHere(DataCharge):
        """Reads the original grammar's tokens and stumbles on those the locality check adds."""

        def of(self, content):
            return {("a",): 1.0, ("b",): 2.0}[content.tokens]

    g = tail_recursion()
    for family, error in ((ByReferences(), "ZeroDivisionError"), (Missing(), "KeyError"), (OnlyHere(), "KeyError")):
        report = positivity_condition.check_family(family, [g])
        assert not report.ok and error in report.failures[0]


# -- the ends of a bracket below the smallest double -----------------------------------------------------------


def _tower(n):
    """`R_i -> R_{i+1} R_{i+1} | "s_i"`, `R_n -> "a" | "b"`. At the Diversity charge and equal shares the solved charge
    of a rule of two productions is `2/N`, `N` the number of its derivations: `N_n = 2`, `N_i = N_{i+1}² + 1`."""
    rows = [f'R{i} -> R{i + 1} R{i + 1} | "s{i}"' for i in range(n)] + [f'R{n} -> "a" | "b"']
    number = {f"R{n}": 2}
    for i in range(n - 1, -1, -1):
        number[f"R{i}"] = number[f"R{i + 1}"] ** 2 + 1
    return Grammar.from_text("\n".join(rows)), number


@pytest.mark.parametrize("n", [3, 10, 16])
def test_a_certified_upper_end_is_never_below_a_positive_solved_charge(n):
    g, number = _tower(n)
    lower, upper = g.price(charge=DiversityCharge()).certificate().bracket
    for i, rule in enumerate(g.rules):
        exact = Fraction(2, number[rule])
        assert Fraction(lower[rule]) <= exact <= Fraction(upper[rule])
        log = math.log(2) - math.log(number[rule])  # `math.log` takes an integer of any size
        slack = 4 * abs(log) * 2.0**-52
        assert lower.log[i] <= log + slack and log - slack <= upper.log[i]
        assert upper.log[i] - lower.log[i] < 1e-6 * max(1.0, abs(log))


def test_the_upper_bound_factor_times_the_solved_charge_covers_it_where_the_view_is_a_normal_double():
    g, number = _tower(10)
    p = g.price(charge=DiversityCharge())
    factor = Fraction(p.certificate().upper_bound_factor)
    normal = [R for R in g.rules if p.solved_charge[R] >= sys.float_info.min]
    assert 0 < len(normal) < len(g.rules)
    for rule in normal:
        assert Fraction(2, number[rule]) <= factor * Fraction(p.solved_charge[rule])


# -- a derivation of another grammar, its height and its line ----------------------------------------------------


def test_a_derivation_of_the_grammar_before_a_mask_is_refused_by_its_production():
    g = Grammar.from_text('S -> "x" | "a" S | "b"')
    p = g.price()
    change = p.mask([("S", 0)])
    tree = Derivation(g.production("S", 1), [Derivation(g.production("S", 2))])  # a b
    q = change.priced
    for read in (lambda: scfg.estimation.counts(q.grammar, [tree]), lambda: scfg.estimate(q, [tree])):
        with pytest.raises(ScfgError, match=r'"b".*change\.forward\(derivation\)'):
            read()
    assert scfg.estimation.counts(q.grammar, [change.forward(tree)]).array.tolist() == [1.0, 1.0]


def test_the_height_and_the_line_of_a_derivation():
    g = Grammar.from_text('s -> np vp\nnp -> "she" | "stars" | ε\nvp -> "saw" np | "( \'" vp "" | "big cat"')
    she, stars, none = (Derivation(g.production("np", i)) for i in range(3))
    saw = Derivation(g.production("vp", 0), [stars])
    tree = Derivation(g.production("s", 0), [she, saw])
    assert (she.height, saw.height, tree.height) == (1, 2, 3)
    assert tree.bracketed() == "(s (np she) (vp saw (np stars)))"
    assert Derivation(g.production("s", 0), [none, Derivation(g.production("vp", 2))]).bracketed() \
        == "(s (np) (vp 'big cat'))"
    wrapped = Derivation(g.production("vp", 1), [saw]).bracketed()
    assert wrapped == "(vp " + repr("( '") + " (vp saw (np stars)) '')"


def test_the_height_and_the_line_of_a_very_deep_derivation():
    g = Grammar.from_text('S -> "a" S | "b"')
    n = 20_000
    tree = Derivation(g.production("S", 1))
    for _ in range(n - 1):
        tree = Derivation(g.production("S", 0), [tree])
    assert tree.height == n
    assert tree.bracketed() == "(S a " * (n - 1) + "(S b" + ")" * n


# -- a charge multiplied out of the range of a double, and the solve put off ---------------------------------------


@pytest.mark.parametrize("h", [800.0, -800.0])
def test_a_recharge_past_the_doubles_names_the_production_and_the_factor(h):
    p = Grammar.from_text('S -> "a" S | "b"').price()
    with pytest.raises(GrammarError, match=rf"h = {h:g} at production \('S', 1\)"):
        p.recharge({("S", 1): h})


def test_the_pricings_between_the_steps_of_a_change_are_the_ones_a_solve_gives():
    from scfg.structure import binarize

    g = Grammar.from_text('S -> S "+" S "*" S "-" S | A A A\nA -> "a" | "b"')
    p = g.price(shares={("S", 0): 0.4, ("S", 1): 1.6, ("A", 0): 0.7, ("A", 1): 1.3})
    for stored in (False, True):
        change = binarize(p)
        change = pickle.loads(pickle.dumps(change)) if stored else change
        assert len(change.steps) > 2
        for step in change.steps:
            q = step.priced
            again = q.grammar.price(charge=q.charge.array, shares=q.shares.array)
            np.testing.assert_allclose(q.solved_charge.array, again.solved_charge.array, rtol=1e-12)
            np.testing.assert_allclose(q.probabilities.array, again.probabilities.array, rtol=1e-12)
            np.testing.assert_array_equal(copy.deepcopy(q).solved_charge.array, q.solved_charge.array)
            with pytest.raises(AttributeError):
                _ = q.no_such_field


# -- the surface --------------------------------------------------------------------------------------------------


@pytest.mark.parametrize("module", ["certify", "solve", "solve_calculus", "linear", "operator", "priced", "certificate",
                                    "named", "systems"])
def test_a_module_is_an_attribute_of_the_package_from_the_start(module):
    code = f"import scfg; print(scfg.{module}.__name__)"
    out = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, timeout=120)
    assert out.stdout.strip() == f"scfg.{module}", out.stderr


def test_results_compare_and_hash_without_an_error():
    g = expression()
    p = g.price()
    sys_ = operator.global_system(g, np.ones(7), np.ones(7))
    results = [p.solution, sys_, solve_calculus.output_at(sys_), bracket.row_bounds(p), domain.classify(g, -3 * np.ones(7)),
               solve_calculus.share_step(g, np.ones(7), np.ones(7), p.solved_charge.array, np.ones(7)),
               linear.component_row_sums(p)[0], scfg.as_line("escort", p), scfg.as_line("escort", p).exit(),
               bracket.RowSpread(np.ones(7)), bracket.SignedRowMean(np.ones(7))]
    for a in results:
        assert (a == a) is True and (a == copy.copy(a)) in (True, False) and isinstance(hash(a), int)


def test_the_derivations_of_a_finite_grammar_are_counted():
    g = Grammar({"S": [[Ref("A"), Ref("A")], [Ref("B")], ["s"]], "A": [["a"], ["b"], [Ref("B")]], "B": [["x"], ["y"]]})

    def trees(rule):
        return [(p.key, *kids) for p in g.rule(rule)
                for kids in itertools.product(*(trees(s.name) for s in p.body if isinstance(s, Ref)))]

    assert flat.derivation_count(g) == len(set(trees("S"))) == 4 * 4 + 2 + 1
    assert flat.derivation_count(tail_recursion()) is None


class Counting(dict):
    """A dictionary that counts the entries read from it, one by one or in a pass."""

    read = 0

    def __getitem__(self, key):
        self.read += 1
        return super().__getitem__(key)

    def __contains__(self, key):
        self.read += 1
        return super().__contains__(key)

    def items(self):
        self.read += len(self)
        return super().items()


def test_reading_one_row_reads_that_row_alone():
    keys = Counting({(f"R{k}", i): 2 * k + i for k in range(1000) for i in range(2)})
    values = maps.ProductionMap(keys, np.arange(2000.0))
    assert values.row("R700").tolist() == [1400.0, 1401.0] and keys.read <= 10
    with pytest.raises(UnknownName):
        values.row("R1000")


CORE = ("production", "grammar", "graph", "maps", "charge", "bases", "domain", "domain_line", "domain_point",
        "positivity_condition", "operator", "linear", "flat", "solve", "solve_bracket", "solve_calculus", "logsolve",
        "bracket", "certificate", "certify", "priced", "errors", "_frozen", "families", "families.diversity",
        "families.diversity_certified")
LABEL = re.compile(r"[IVX]+\.D?\d+[′″‴]?(?:\([a-z]+\))*[′″]?")


@pytest.mark.parametrize("name", CORE)
def test_the_texts_cite_what_a_reader_can_open_and_cite_it_once(name):
    source = inspect.getsource(importlib.import_module(f"scfg.{name}"))
    assert not re.search(r"\bOPEN\b", source)
    assert not re.search(r"\btW\b|\bD_W\b|\bW_D\b|D̃_W|δ_𝒜", source)  # the solved charge is written Γ̄ throughout
    for inside in re.findall(r"\(((?:[^()]|\([^()]*\))*)\)", source):
        labels = [x for x in map(str.strip, re.split(r"[;,]", inside)) if LABEL.fullmatch(x)]
        assert len(labels) == len(set(labels)), inside
