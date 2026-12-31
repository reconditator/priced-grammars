"""The checked bracket of the solved charges and what it encloses (II.34(c), II.44).

- every solve returns `Γ̄^lo ≤ Γ̄ ≤ Γ̄^hi`, re-checked here under outward rounding on the global system
  (and per component in logs at a cut pricing);
- the outward-rounded operator brackets the exact operator (fractions; high-precision decimals in logs);
- hand checks: on grammars whose values are known in closed form, every `_bracket` reader contains the
  exact value (II.44(a), (b), (e));
- the enclosures narrow with the bracket and close as it closes (II.44(c), (d));
- refusals: no supersolution, a lower end that is not positive in the reference slot;
- the interface: one operator over `RowEnclosure`, a caller's own reading included;
- scale: a thousand-rule sparse grammar within budget.
"""

import dataclasses
import decimal
import importlib.util
import math
import pathlib
import time
from fractions import Fraction

import numpy as np
import pytest

import scfg
from grammars import BATTERY, branching, right_linear
from scfg import bracket, measure, solve
from scfg.certify import verify
from scfg.errors import Refused, Undecided
from scfg.families import DiversityCharge
from scfg.logsolve import LogSystem
from scfg.operator import is_checked_supersolution, is_subsolution, operator_bounds
from scfg.priced import price
from scfg.systems import mean_matrix, pieces

SQRT2 = math.sqrt(2.0)


def pricings(g):
    return [g.price(), g.price(charge=DiversityCharge()), price(g, cut=True)]


# -- the bracket of every solve -------------------------------------------------------------------------


@pytest.mark.parametrize("make", BATTERY)
def test_every_solve_returns_a_checked_bracket(make):
    g = make()
    for p in pricings(g):
        sol = p.solution
        assert sol.solved_charge_lo is not None and sol.solved_charge_hi is not None
        if sol.log_solved_charge is None:
            system = solve.global_system(g, p.charge.array, p.shares.array)
            assert is_subsolution(system, sol.solved_charge_lo) and is_checked_supersolution(system, sol.solved_charge_hi)
            assert np.all(sol.solved_charge_lo <= sol.solved_charge) and np.all(sol.solved_charge <= sol.solved_charge_hi)
            assert np.max(sol.solved_charge_hi / sol.solved_charge_lo - 1) < 1e-9
        else:
            for piece in pieces(g):
                sys = LogSystem(sol.log_charge[piece.prods], piece.inside, p.shares.log[piece.prods],
                                g.n[piece.rules], piece.rule_of)
                assert sys.is_checked_subsolution(sol.log_solved_charge_lo[piece.rules])
                assert sys.is_checked_supersolution(sol.log_solved_charge_hi[piece.rules])
            assert np.all(sol.log_solved_charge_lo <= sol.log_solved_charge)
            assert np.all(sol.log_solved_charge <= sol.log_solved_charge_hi)
            assert np.max(sol.log_solved_charge_hi - sol.log_solved_charge_lo) < 1e-8


@pytest.mark.parametrize("make", BATTERY)
def test_certificate_carries_the_bracket_and_its_rows(make):
    g = make()
    for p in pricings(g):
        cert = p.certificate()
        assert cert.bracket is not None and cert.width < 1e-8 and cert.output_width < 1e-8
        lo, hi = cert.output_lo.array, cert.output_hi.array
        P = np.exp(p.probabilities.log)
        assert np.all(lo >= 0) and np.all(hi <= 1)
        assert np.all(lo <= P * (1 + 1e-14)) and np.all(np.minimum(P, 1.0) <= hi * (1 + 1e-14))
        assert cert.subcriticality_of == "upper" and cert.subcriticality.finite
        assert verify(mean_matrix(g, hi, sparse=True), cert.subcriticality)
        assert p.spectral_radius() <= cert.subcriticality.bound


ENDS = ("solved_charge_lo", "solved_charge_hi", "log_solved_charge_lo", "log_solved_charge_hi")


def _same(x, y):
    return (x is None and y is None) or (x is not None and y is not None
                                         and np.array_equal(x, y, equal_nan=True))


@pytest.mark.parametrize("make", BATTERY)
def test_the_bracket_is_lazy_cached_and_order_free(make):
    """A pricing does not compute the bracket; the first read of any end computes all four, once; the
    values do not depend on which end is read first, nor on whether the certificate reads them."""
    g = make()
    for build in (lambda: g.price(), lambda: g.price(charge=DiversityCharge()), lambda: price(g, cut=True)):
        first, second, third = build(), build(), build()
        assert first.solution.__dict__["_solved_charge_lo"] is solve.PENDING
        ends = [getattr(first.solution, e) for e in ENDS]
        assert first.solution.bracket_of is None
        assert all(getattr(first.solution, e) is x for e, x in zip(ENDS, ends))  # cached, not recomputed
        backwards = [getattr(second.solution, e) for e in reversed(ENDS)][::-1]
        third.certificate()  # the certificate forces the bracket: it is the checked claim
        assert third.solution.bracket_of is None
        for x, y, z in zip(ends, backwards, (getattr(third.solution, e) for e in ENDS)):
            assert _same(x, y) and _same(x, z)


def test_operator_bounds_contain_the_exact_operator():
    g = scfg.Grammar.from_text('''
        E -> E "+" T | T
        T -> T "*" F | F
        F -> "x" | "(" E ")"
    ''')
    rng = np.random.default_rng(7)
    gamma = rng.uniform(0.3, 3.0, len(g.productions))
    m = rng.uniform(0.5, 1.5, len(g.productions))
    m = m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
    system = solve.global_system(g, gamma, m)
    C = system.C.toarray()
    for _ in range(20):
        x = rng.uniform(0.0, 50.0, len(g.rules))
        lo, hi = operator_bounds(system, x)
        for R in range(len(g.rules)):
            total = Fraction(0)
            for p in np.flatnonzero(g.prod_rule == R):
                gamma_x = Fraction(gamma[p]) + sum(Fraction(C[p, S]) * Fraction(x[S]) for S in range(len(g.rules)))
                total += Fraction(m[p]) / gamma_x
            exact = Fraction(int(g.n[R])) / total
            assert Fraction(lo[R]) <= exact <= Fraction(hi[R])
            assert hi[R] - lo[R] <= 1e-13 * hi[R]


def test_log_operator_bounds_contain_the_exact_operator():
    decimal.getcontext().prec = 60
    D = decimal.Decimal
    g = branching()
    rng = np.random.default_rng(8)
    for _ in range(10):
        log_gamma = rng.uniform(-40.0, 40.0, len(g.productions))
        piece = pieces(g)[0]
        sys = LogSystem(log_gamma, piece.inside, np.zeros(len(g.productions)), g.n.astype(float), piece.rule_of)
        v = rng.uniform(-5.0, 5.0, 1)
        lo, hi = sys.phi_bounds(v)
        C = piece.inside.toarray()
        sig = sys.sigma
        total = D(0)
        for p in range(len(g.productions)):  # exact: Γ̃ = ln(e^{lnγ−σ} + Σ c e^{σ+v−σ})
            gamma_x = (D(log_gamma[p]) - D(sig[0])).exp() + sum(D(C[p, 0]) * D(v[0]).exp() for _ in [0])
            total += 1 / gamma_x
        exact = D(int(g.n[0])).ln() - total.ln()
        assert D(lo[0]) <= exact <= D(hi[0])


# -- hand checks: the true value is known -------------------------------------------------------------


def test_right_linear_hand_values_are_enclosed():
    """`S → a S | b` at the step charge and equal shares: `Γ̄ = √2`, `P(b) = 1/√2`, the visits `√2`,
    the size `√2`, the entropy `√2·h(1/√2)`; the count of `S → a S` has mean `√2 − 1`, and its
    covariance with the size is its variance `p_a/p_b²` (a geometric count)."""
    g = right_linear()
    p = g.price()
    pa, pb = 1 - 1 / SQRT2, 1 / SQRT2
    lo, hi = p.certificate().bracket
    assert lo["S"] <= SQRT2 <= hi["S"]
    v_lo, v_hi = measure.visits_bracket(p)
    assert v_lo["S"] <= SQRT2 <= v_hi["S"]
    a, b = measure.expected_size_bracket(p)
    assert a <= SQRT2 <= b and b - a < 1e-10
    h = -(pa * math.log(pa) + pb * math.log(pb))
    a, b = measure.entropy_bracket(p)
    assert a <= SQRT2 * h <= b and b - a < 1e-10
    count = {("S", 0): 1.0, ("S", 1): 0.0}
    a, b = measure.statistic_mean_bracket(p, count)
    assert a <= SQRT2 - 1 <= b
    a, b = measure.statistic_covariance_bracket(p, "size", count)
    assert a <= pa / pb**2 <= b and b - a < 1e-9
    a, b = measure.accumulated_bracket(p, {("S", 0): 2.0, ("S", 1): 3.0})
    assert a <= SQRT2 * (2 * pa + 3 * pb) <= b


def test_branching_hand_values_are_enclosed():
    """`S → S S | a` at the step charge: `Γ̄ = φ` (the golden ratio), `P(S S) = q = (3 − √5)/4`; the
    size is the total progeny of a Galton–Watson tree with offspring 0 or 2: mean `1/(1 − 2q) = φ`,
    variance `4q(1 − q)/(1 − 2q)³`."""
    g = branching()
    p = g.price()
    phi = (1 + math.sqrt(5)) / 2
    q = (3 - math.sqrt(5)) / 4
    lo, hi = p.certificate().bracket
    assert lo["S"] <= phi <= hi["S"]
    a, b = measure.expected_size_bracket(p)
    assert a <= phi <= b
    var = 4 * q * (1 - q) / (1 - 2 * q) ** 3
    a, b = measure.statistic_variance_bracket(p, "size")
    assert a <= var <= b and b - a < 1e-9 * var
    a, b = measure.entropy_bracket(p)
    h = -(q * math.log(q) + (1 - q) * math.log(1 - q))
    assert a <= phi * h <= b


def test_divergence_hand_values_are_enclosed_in_both_slots():
    """`S → a S | b`: at shares `(2 − m, m)` the pricing gives `P(b) = √(m/2)`. With `P` at equal shares
    (`P(b) = 1/√2`) and `Q` at `m = 1/2` (`Q(b) = 1/2`), `KL(P ‖ Q) = √2·KL_row(P ‖ Q)` and
    `KL(Q ‖ P) = 2·KL_row(Q ‖ P)`; each is enclosed with either law bracketed."""
    g = right_linear()
    p = g.price()
    q = g.price(shares={"S": [1.5, 0.5]})

    def row(a, b):
        return sum(x * math.log(x / y) for x, y in zip(a, b))

    P, Q = (1 - 1 / SQRT2, 1 / SQRT2), (0.5, 0.5)
    for first, second, value in ((p, q, SQRT2 * row(P, Q)), (q, p, 2 * row(Q, P))):
        for slot in ("first", "second"):
            a, b = measure.divergence_bracket(first, second, bracketed=slot)
            assert a <= value <= b and b - a < 1e-10


# -- they narrow and close with the bracket (II.44(c), (d)) ------------------------------------------


def widened(p, eps):
    """`p` with its bracket widened by `eps` (a subsolution times `t ≤ 1` and a supersolution times
    `κ ≥ 1` stay so, by concavity), the result re-checked."""
    sol = p.solution
    lo = bracket.down(sol.solved_charge_lo * (1 - eps))
    hi = bracket.up(sol.solved_charge_hi * (1 + eps))
    system = solve.global_system(p.grammar, p.charge.array, p.shares.array)
    assert is_subsolution(system, lo) and is_checked_supersolution(system, hi)
    return dataclasses.replace(p, solution=dataclasses.replace(sol, solved_charge_lo=lo, solved_charge_hi=hi))


@pytest.mark.parametrize("make", [right_linear, branching] + BATTERY[8:11])
def test_enclosures_narrow_and_close_with_the_bracket(make):
    g = make()
    p = g.price()
    f = np.random.default_rng(5).normal(size=len(g.productions))
    s = g.start_index
    readers = {
        "entropy": (lambda r: measure.entropy_bracket(r), measure.entropy(p)),
        "size": (lambda r: measure.expected_size_bracket(r), measure.expected_size(p)),
        "mean": (lambda r: measure.statistic_mean_bracket(r, f), measure.statistic_mean(p, f).array[s]),
        "variance": (lambda r: measure.statistic_variance_bracket(r, f), measure.statistic_variance(p, f).array[s]),
    }
    previous = dict.fromkeys(readers, math.inf)
    first = {}
    rows_prev = None
    for eps in (1e-2, 1e-3, 1e-4, 1e-6, 1e-8):
        r = widened(p, eps)
        rows = bracket.row_bounds(r)
        if rows_prev is not None:  # (c): narrower rows
            assert np.all(rows.lo >= rows_prev.lo) and np.all(rows.hi <= rows_prev.hi)
        rows_prev = rows
        for name, (read, value) in readers.items():
            a, b = read(r)
            tol = 1e-12 * max(1.0, abs(value))
            assert a - tol <= value <= b + tol, (name, eps)
            width = b - a
            assert width <= previous[name] * (1 + 1e-9) + 1e-12, (name, eps)  # (c): narrower ends
            previous[name] = width
            first.setdefault(name, width)
    for name in readers:  # (d): closing, at the rate the bracket closes (eps fell by 1e6)
        assert previous[name] <= 1e-4 * first[name] + 1e-12 * max(1.0, abs(readers[name][1]))


# -- refusals -------------------------------------------------------------------------------------------


def test_no_supersolution_is_undecided_and_a_zero_lower_end_is_refused_in_the_reference_slot():
    g = right_linear()
    p = g.price()
    q = g.price(shares={"S": [1.5, 0.5]})
    bare = dataclasses.replace(p, solution=dataclasses.replace(p.solution, solved_charge_hi=None))
    with pytest.raises(Undecided):
        measure.entropy_bracket(bare)
    assert bare.certificate().bracket is None and bare.certificate().subcriticality_of == "float law"
    zero = dataclasses.replace(p, solution=dataclasses.replace(p.solution, solved_charge_lo=np.zeros(len(g.rules))))
    with pytest.raises(Refused):
        measure.divergence_bracket(q, zero, bracketed="second")
    a, b = measure.divergence_bracket(zero, q)  # the drawing slot needs no positive lower end
    assert a <= measure.divergence(p, q) <= b


# -- the interface ------------------------------------------------------------------------------------


def test_one_operator_over_row_enclosures_a_callers_own_included():
    p = scfg.Grammar.from_text('''
        E -> E "+" T | T
        T -> T "*" F | F
        F -> "x" | "(" E ")"
    ''').price()
    g = p.grammar

    class Size:
        def ends(self, grammar, bounds):
            one = np.ones(len(grammar.rules))
            return one, one

    assert isinstance(Size(), scfg.RowEnclosure) and isinstance(bracket.RowEntropy(), scfg.RowEnclosure)
    assert bracket.visit_weighted(p, Size(), g.start_index) == measure.expected_size_bracket(p)
    a, b = bracket.visit_weighted(p, bracket.RowEntropy(), g.start_index)
    assert a <= measure.entropy(p) <= b


# -- scale ---------------------------------------------------------------------------------------------


def _synthetic(rules):
    path = pathlib.Path(__file__).resolve().parent.parent / "examples" / "scale_check.py"
    spec = importlib.util.spec_from_file_location("scale_check", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.synthetic(rules, 0)


def _inside(value, ends, rel=1e-9):
    a, b = ends
    tol = rel * max(1.0, abs(value))
    return a - tol <= value <= b + tol


@pytest.mark.timing
def test_a_thousand_rules_within_budget():
    g = _synthetic(1000)
    assert len(g.rules) >= 1000
    start = time.perf_counter()
    p = g.price()
    cert = p.certificate()
    assert cert.bracket is not None and cert.subcriticality.finite
    s = g.start_index
    lo, hi = measure.visits_bracket(p)
    v = measure.visits(p).array
    assert np.all(lo.array <= v * (1 + 1e-9)) and np.all(v <= hi.array * (1 + 1e-9))
    assert _inside(measure.entropy(p), measure.entropy_bracket(p))
    assert _inside(measure.statistic_mean(p, "size").array[s], measure.statistic_mean_bracket(p, "size"))
    assert _inside(measure.statistic_variance(p).array[s], measure.statistic_variance_bracket(p))
    q = p.with_shares(None)
    assert _inside(measure.divergence(p, q), measure.divergence_bracket(p, q))
    assert _inside(measure.divergence(p, q), measure.divergence_bracket(p, q, bracketed="second"))
    assert time.perf_counter() - start < 60.0


@pytest.mark.slow
def test_plsql_under_the_diversity_charge_reads_through_the_logs():
    """5,208 rules, log-charges down to about −67,785: the cut bracket and the enclosures of the cut
    law, visits underflowing below the smallest double included."""
    path = pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real" / "plsql.json"
    g = scfg.Grammar.load(str(path))
    p = g.price(charge=DiversityCharge())
    cert = p.certificate()
    assert cert.bracket is not None and cert.subcriticality.finite and cert.width < 1e-6
    assert _inside(measure.expected_size(p), measure.expected_size_bracket(p))
    assert _inside(measure.entropy(p), measure.entropy_bracket(p))
    assert _inside(measure.statistic_variance(p, "size").array[g.start_index],
                   measure.statistic_variance_bracket(p, "size"))


# -- the row bounds at a supplied charge with a certified band (III.18(d), IV.21; X1) -------------------


class _BelowSum(scfg.ComponentCharge):
    """A family that reads the solution below and certifies no interval of its charge (no `supply_band`)."""

    def of_component(self, grammar, component, below):
        prods = np.flatnonzero(np.isin(grammar.prod_rule, component))
        return np.array([1.0 + np.nansum(below.solved_charge[np.flatnonzero(grammar.C[k])]) for k in prods])


@pytest.mark.parametrize("make", BATTERY)
def test_banded_row_bounds_are_the_ii44_readers_rows_and_contain_the_stored_charges(make):
    """IV.21(c): "The rows `P(p|R) = W(R)/(n_R w(p))` ... lie in explicit intervals read from (a) and (b)", with (a)
    "`γ_D(p) ∈ [γ̲(p), γ̄(p)]`"; III.18(d) "A charge supplied with error". At a Diversity cut pricing
    (`charge_certified == "band"`) `row_bounds` IS `cut.band_row_bounds`: the rows of the EXACT `γ_D`, which contain
    the stored-charge rows; the certificate's `output_lo/hi` and the II.44 readers (`visits_bracket`) read the same
    rows, so both describe the law at the exact supplied charge."""
    g = make()
    p = g.price(charge=DiversityCharge())
    cert = p.certificate()
    assert cert.charge_certified == "band"
    rows, banded = bracket.row_bounds(p), scfg.cut.band_row_bounds(p)
    assert banded is not None
    for end in ("lo", "hi", "log_lo", "log_hi"):
        assert np.array_equal(getattr(rows, end), getattr(banded, end))
    stored_lo, stored_hi = bracket._cut_log_rows(p)  # the rows at the stored float charge
    assert np.all(rows.log_lo <= stored_lo) and np.all(stored_hi <= rows.log_hi)
    assert np.array_equal(cert.output_lo.array, rows.lo) and np.array_equal(cert.output_hi.array, rows.hi)
    y, x = bracket.visits_bounds(g, banded, g.start_index)
    lower, upper = measure.visits_bracket(p)
    assert np.array_equal(lower.array, y) and np.array_equal(upper.array, x)
    assert _inside(measure.expected_size(p), measure.expected_size_bracket(p))


def test_a_stored_supplied_charge_keeps_the_stored_rows():
    """`Certificate.charge_certified == "stored"` (a supplied charge with no certified band): no band rows, and
    `row_bounds` is the stored charge's."""
    g = scfg.Grammar.from_text('S -> A A | "s"\nA -> "a" A | "x"')
    p = g.price(charge=_BelowSum())
    assert p.certificate().charge_certified == "stored"
    assert scfg.cut.band_row_bounds(p) is None
    rows = bracket.row_bounds(p)
    stored_lo, stored_hi = bracket._cut_log_rows(p)
    assert np.array_equal(rows.log_lo, stored_lo) and np.array_equal(rows.log_hi, stored_hi)
