"""The outward rounding of each certified step, read where the step is made.

An enclosure is certified because every step that builds it rounds to the safe side. A test of the finished enclosure
has room to spare and would not notice one step that rounds to the nearest double instead, so every step is held here
against exact arithmetic of its own: fractions where the step is rational, 60-digit decimals where it takes a logarithm.
"""

import collections
import decimal
import importlib
import itertools
import math
import pathlib
import types
from fractions import Fraction as Q

import numpy as np
import pytest
import scipy.sparse as sp

import scfg
from scfg import bracket, chart, countable, logsolve, solve_bracket, systems
from scfg.certificate import Certificate
from scfg.certify import exact_at_least_one, mulvec_bounds, ratio_down, ratio_up, threshold
from scfg.counting import SizeTables
from scfg.enumeration.kbest import ProbabilityOrder
from scfg.estimation import corners, decision, enclosure
from scfg.families import diversity_certified
from scfg.measure import common, images
from scfg.moves.ceiling import selection_bound
from scfg.operator import System, operator_bounds
from scfg.polycert import YSystem
from scfg.sweep import Sweep, kappa
from scfg.sweep.laps import ForcedLaw, Ranges, collision, forced_powered
from scfg.sweep.ramp import solve_ramp
from scfg.systems import pieces

stage_certificate = importlib.import_module("scfg.measure.stage_certificate")  # the module: `scfg.measure` holds its function
GRAMMARS = pathlib.Path(__file__).resolve().parent.parent / "grammars"


def test_the_threshold_of_a_logarithm_holds_its_exponential():
    """`threshold(x)` holds `e^x` between its ends, at 5000 `x`, against 50-digit decimals."""
    with decimal.localcontext(prec=50):
        for x in np.random.default_rng(0).uniform(-700, 700, 5000).tolist():
            lo, hi = threshold(x)
            assert decimal.Decimal(lo) <= decimal.Decimal(x).exp() <= decimal.Decimal(hi)
            assert hi <= lo * (1 + 1e-14)


def test_the_sum_bounds_hold_a_sum_the_floats_lose():
    """`1` and a thousand terms of `1e-16`, each below half a unit in the last place of one: the float sum, added from
    either end, misses the exact one."""
    for terms in ([1.0] + [1e-16] * 1000, [-1.0] + [-1e-16] * 1000, [1.0, *[1e-16] * 1000, -1.0]):
        lo, hi = bracket.sum_bounds(np.array(terms))
        exact = sum(map(Q, terms))
        assert Q(lo) <= exact <= Q(hi)
        assert hi - lo <= 1e-12
    assert bracket.sum_bounds(np.zeros(3)) == (0.0, 0.0)


def test_the_row_sum_bounds_hold_the_exact_sum_of_every_rule():
    """200 rows of 1000 terms of sizes from `1e-8` to `100`, of one sign and of both, two rules at a time."""
    g = scfg.Grammar.from_text("S -> A | " + " | ".join(f'"s{k}"' for k in range(999))
                               + "\nA -> " + " | ".join(f'"a{k}"' for k in range(1000)))
    rng = np.random.default_rng(0)
    for k in range(100):
        terms = rng.random(2000) * 10.0 ** rng.integers(-8, 3, 2000) * (rng.choice([-1, 1], 2000) if k % 2 else 1)
        lo, hi = bracket.row_sum_bounds(g, terms)
        for R in range(2):
            exact = sum(map(Q, terms[g.prod_rule == R].tolist()))
            assert Q(float(lo[R])) <= exact <= Q(float(hi[R]))


def test_the_greatest_entropy_term_on_an_interval_is_not_below_its_peak():
    """`−t ln t` rises to `1/e` at `t = 1/e` and falls after it: on an interval around `1/e` the greatest value is `1/e`,
    which neither end takes; on the others it is the value at the end nearer to `1/e`."""
    ends = [(0.3, 0.45), (0.0, 1.0), (0.36787944117144233, 0.36787944117144233), (0.36, 0.3678794411714423),
            (0.3678794411714424, 0.4), (0.1, 0.2), (0.5, 0.9)]
    got = bracket.neg_mul_log_hi(*map(np.array, zip(*ends)))
    with decimal.localcontext(prec=50):
        peak = decimal.Decimal(-1).exp()
        for (a, b), hi in zip(ends, got.tolist()):
            t = min(max(peak, decimal.Decimal(a)), decimal.Decimal(b))
            exact = -t * t.ln()
            assert exact <= decimal.Decimal(hi) <= exact * (1 + decimal.Decimal("1e-14"))


def test_a_radius_just_below_one_is_not_read_as_one():
    """`exact_at_least_one` has no tolerance: true at the matrix `(1)`, false at `1 − 2^-40`; and on a
    loop of two rules true where both entries are one, false where one of them is a `2^-40`th below it."""
    at = np.array([0])
    assert exact_at_least_one(at, at, [Q(1)], 1)
    assert not exact_at_least_one(at, at, [1 - Q(1, 2**40)], 1)
    loop = np.array([0, 1]), np.array([1, 0])
    for entries, least_one in (([Q(1), Q(1)], True), ([Q(1), 1 - Q(1, 2**40)], False)):
        assert exact_at_least_one(*loop, entries, 2) is least_one


def _greatest_selection_radius(g, m):
    """A lower bound on the greatest spectral radius over every selection of one reference per production, exact in
    40-digit decimals up to `1e-30`: for a nonnegative matrix and a positive `v`, `min_R (Ev)(R)/v(R) ≤ ρ(E)`."""
    r = g.prod_rule
    stays = [p for p in range(len(r)) if g.productions[p].refs]
    place, best = {R: k for k, R in enumerate(g.rules)}, None
    for chosen in itertools.product(*(sorted(set(g.productions[p].refs)) for p in stays)):
        E = np.zeros((len(g.rules),) * 2)
        for p, S in zip(stays, chosen):
            E[r[p], place[S]] += m[p] / g.n[r[p]]
        rho = float(np.max(np.abs(np.linalg.eigvals(E))))
        if best is None or rho > best[0]:
            best = rho, chosen
    with decimal.localcontext(prec=40):
        E = [[decimal.Decimal(0)] * len(g.rules) for _ in g.rules]
        for p, S in zip(stays, best[1]):
            E[r[p]][place[S]] += decimal.Decimal(float(m[p])) / int(g.n[r[p]])
        v = [decimal.Decimal(1)] * len(g.rules)
        for _ in range(400):
            Ev = [sum(a * x for a, x in zip(row, v)) + x for row, x in zip(E, v)]  # E + I: no rule alternates
            low = min(a / x for a, x in zip(Ev, v)) - 1
            v = [a / max(Ev) for a in Ev]
        return low


def test_the_selection_bound_is_not_below_the_best_selection():
    """I.19: `upper ≥ ρ_sel ≥ value`, against every selection enumerated and the best one's radius in 40 digits."""
    g = scfg.Grammar.from_text('S -> A S B | A | "s"\nA -> B S | B A | "a"\nB -> A B | S | "b"')
    for seed in range(40):
        m = np.random.default_rng(seed).random(9) + 0.01
        m = m * g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
        got, exact = selection_bound(g, m), _greatest_selection_radius(g, m)
        assert exact <= decimal.Decimal(got.upper)
        assert got.upper <= float(exact) * (1 + 1e-9) and got.value == pytest.approx(float(exact), rel=1e-9)


def test_the_row_factor_of_a_charge_band_is_not_below_the_exact_one():
    """III.18(d)'s `(1 + ε)/(1 − ε)` in fractions, at the sizes a certified band has and up to one."""
    rng = np.random.default_rng(0)
    for e in (10.0 ** rng.uniform(-17, -3, 2000)).tolist() + rng.uniform(1e-3, 0.98, 4000).tolist():
        factor = Certificate(0.0, 0.0, 0.0, True, 1.0, charge_error=e).row_error_factor
        exact = (1 + Q(e)) / (1 - Q(e))
        assert exact <= Q(factor) <= exact * (1 + Q(1, 2**44))
    assert Certificate(0.0, 0.0, 0.0, True, 1.0).row_error_factor == 1.0


def test_the_operator_covers_a_row_whose_small_terms_the_float_sum_loses():
    """One rule, no reference, charge one: `Φ(x) = n / Σ m`. The row is `1` followed by 4000 terms of `2^-54`, each
    below half a unit in the last place of the running sum, so a plain sum returns the `1` alone and `n / 1` lies above
    the exact value."""
    k = 4001
    m = np.full(k, 2.0**-54)
    m[0] = 1.0
    system = System(np.ones(k), sp.csr_matrix((k, 1)), m, np.array([float(k)]), np.zeros(k, dtype=int))
    lo, hi = operator_bounds(system, np.zeros(1))
    exact = Q(k) / sum(Q(float(t)) for t in m)
    assert Q(float(lo[0])) <= exact <= Q(float(hi[0]))


@pytest.mark.parametrize("box", [1e-3, 2.0**-47])
def test_the_matrix_product_covers_every_matrix_in_the_entry_box(box):
    """`mulvec_bounds(B, v, box)` holds `B' v` for the two extreme matrices of the box, `B (1 ± box)`, exactly."""
    rng = np.random.default_rng(0)
    for _ in range(50):
        B = rng.uniform(0, 1, (4, 4)) * (rng.uniform(size=(4, 4)) < 0.7)
        v = rng.uniform(0.1, 1, 4)
        lo, hi = mulvec_bounds(sp.csr_matrix(B), v, box)
        for R in range(4):
            exact = sum(Q(float(b)) * Q(float(x)) for b, x in zip(B[R], v))
            assert Q(float(lo[R])) <= exact * (1 - Q(box))
            assert exact * (1 + Q(box)) <= Q(float(hi[R]))


def test_minus_t_ln_t_lies_in_its_enclosure():
    """`bracket._neg_mul_log` at 2000 random `t`, against 60-digit decimals; exactly zero at `t = 0`."""
    t = np.random.default_rng(0).uniform(0, 1, 2000)
    lo, hi = bracket._neg_mul_log(t)
    with decimal.localcontext(prec=60):
        for x, a, b in zip(t.tolist(), lo.tolist(), hi.tolist()):
            exact = -decimal.Decimal(x) * decimal.Decimal(x).ln()
            assert decimal.Decimal(a) <= exact <= decimal.Decimal(b)
    at_zero = bracket._neg_mul_log(np.zeros(1))
    assert at_zero[0][0] == 0.0 <= at_zero[1][0] <= 1e-300


def test_a_rational_charge_and_share_lie_between_the_ends_of_the_ball():
    """The ends a ball keeps of the charges 1/3, 2/3 and the shares 2/7, 12/7, none of them a double."""
    exact = [(Q(1, 3), Q(2, 7)), (Q(2, 3), Q(12, 7))]
    g = countable.CountableGrammar(0, lambda r: [((), *exact[0]), ((r + 1,), *exact[1])])
    b = g.ball(0, 2)
    for k, (first, second) in enumerate(exact * 2):
        assert Q(float(b.first_lo[k])) < first < Q(float(b.first_hi[k]))
        assert Q(float(b.second_lo[k])) < second < Q(float(b.second_hi[k]))


def test_the_tail_beyond_the_tables_is_not_below_the_exact_tail():
    """`S → a S | b` at the law (1/2, 1/2): the mass beyond size `H` is exactly `2^-H`. From `H = 50` or so it is below
    the rounding of the tabulated sum, and that sum's difference from the total says nothing about it."""
    p = scfg.Grammar.from_text('S -> "a" S | "b"').import_probabilities({"S": [0.5, 0.5]}, charge=scfg.UnitCharge())
    for H in range(10, 200, 7):
        assert SizeTables.of(p, horizon=H).log_mass_tail("S", H + 1) >= -H * math.log(2)


def test_the_stage_certificate_divides_by_an_upper_end_of_ln_x():
    """`_tuple_scan` returns a `v` with `x^v` at most the bound its tuple proves, `(1 − e₊ − e₋) L e^{i(A−d)n/K²}`, hence
    at most `L e^{i(A−d)n/K²}`: a rational exponent here, compared with `v ln x` in 60 digits. `ln L` is just below 16
    and `ln x` just above 8, where an error in `ln x` weighs most against the other roundings."""
    K, tried = 2, 0
    lower, upper = np.full((K, 2), -np.inf), np.full((K * (K + 1), 2), -60.0)
    for x in np.exp(np.linspace(8.0001, 8.2, 200)):
        lower[1, 1] = 15.99
        v, tup, *_ = stage_certificate._tuple_scan(lower, upper, float(x), K, Q(0), Q(4), 1, True)
        assert tup is not None and v > 1
        exponent = Q(15.99) + tup.beta * (tup.a - tup.delta) * tup.n
        with decimal.localcontext(prec=60):
            bound = decimal.Decimal(exponent.numerator) / decimal.Decimal(exponent.denominator)
            assert decimal.Decimal(v) * decimal.Decimal(float(x)).ln() <= bound
        tried += 1
    assert tried == 200


@pytest.mark.parametrize("transpose", [False, True])
def test_the_affine_bounds_are_checked_whatever_the_solver_returns(monkeypatch, transpose):
    """`affine_upper` and `affine_lower` return an `x` with `b + Bx ≤ x` and a `y` with `y ≤ b + By`, exactly, even when
    the linear solve behind them is wrong by a relative `1e-10`: the solve proposes, the check decides."""
    g = scfg.Grammar.from_text('S -> T S | "a" | S S\nT -> S T | "b"')
    rows = np.array([0.3, 0.5, 0.2, 0.25, 0.75])
    exact = [[sum(Q(float(rows[p])) * int(g.C[p, S]) for p in np.flatnonzero(g.prod_rule == R)) for S in range(2)]
             for R in range(2)]
    if transpose:
        exact = [list(column) for column in zip(*exact)]
    rng, solve = np.random.default_rng(0), bracket.resolvent_solve
    monkeypatch.setattr(bracket, "resolvent_solve",
                        lambda *a, **k: (lambda z: z * (1 + 1e-10 * rng.uniform(-1, 1, z.shape)))(solve(*a, **k)))
    b = np.array([1.0, 2.0])
    for _ in range(20):
        x, y = (f(g, rows, b, transpose) for f in (bracket.affine_upper, bracket.affine_lower))
        for z, sign in ((x, 1), (y, -1)):
            z = [Q(float(t)) for t in z]
            assert all(sign * (z[R] - Q(float(b[R])) - sum(exact[R][S] * z[S] for S in range(2))) >= 0 for R in range(2))
            assert z[0] > 1


def test_the_upper_corner_operator_is_not_below_the_exact_maximum():
    """`Φ^up(x)`: the maximum of `Σ_p q_p γ_x(p)` over the rows of the box, a fractional knapsack solved here in
    fractions. 200 random boxes and states; the lower corner operator likewise not above the exact minimum."""
    g = scfg.Grammar.from_text('S -> S S | "a" | "b" S | "c" S S S | "d" | "e" T\nT -> "x" | S T | "y"')
    rng = np.random.default_rng(1)

    def exact(box, weight, best_first):
        out = []
        for R in range(len(g.rules)):
            ps = sorted(np.flatnonzero(g.prod_rule == R).tolist(), key=lambda p: weight[p], reverse=best_first)
            low = {p: Q(float(box.low[p])) for p in ps}
            spare, total = 1 - sum(low.values()), Q(0)
            for p in ps:
                took = min(Q(float(box.high[p])) - low[p], spare)
                spare -= took
                total += (low[p] + took) * weight[p]
            assert spare == 0
            out.append(total)
        return out

    for _ in range(200):
        counts = rng.integers(20, 400, len(g.productions)).astype(float)
        box = corners.visit_box(g, counts, 0.05)
        gamma, x = rng.uniform(0.1, 3, len(g.productions)), rng.uniform(0.1, 9, len(g.rules))
        weight = [Q(float(c)) + sum(int(n) * Q(float(v)) for n, v in zip(row, x)) for c, row in zip(gamma, g.C)]
        up = corners._upper_operator(corners._Corners(g, gamma, box, maximise=True), x)
        down = corners._lower_operator(corners._Corners(g, gamma, box, maximise=False), x)
        assert all(Q(float(u)) >= e for u, e in zip(up, exact(box, weight, True)))
        assert all(Q(float(d)) <= e for d, e in zip(down, exact(box, weight, False)))


def test_the_polynomial_system_is_bounded_outward():
    """`YSystem` at `T(y)_R = Σ_p a_p Π y^{c_p}`: the monomials against 60-digit decimals (seventh powers of numbers near
    one), the row sum against exact fractions, on rows whose float sum loses the small terms (rounds down) and rows
    where it rounds up."""
    rng = np.random.default_rng(8)
    C = sp.csr_matrix(np.repeat([[7.0, 0.0], [3.0, 4.0]], 20, axis=0))
    log_at = rng.normal(-3, 1, 40)
    system = YSystem(log_at, np.zeros(40), np.zeros(40), C, np.repeat([0, 1], 20), 2)
    y = np.array([1.37, 0.81])
    context = decimal.Context(prec=60)
    ln_y = [context.ln(decimal.Decimal(float(v))) for v in y]
    low, high = system.monomials(y, -1), system.monomials(y, 1)
    for p, row in enumerate(C.toarray()):
        log = decimal.Decimal(float(log_at[p])) + sum((decimal.Decimal(int(c)) * x for c, x in zip(row, ln_y)), decimal.Decimal(0))
        assert decimal.Decimal(float(low[p])) <= context.exp(log) <= decimal.Decimal(float(high[p]))

    ulp = 2.0**-52
    for small in (0.4 * ulp, 0.75 * ulp):  # lost from below one by one; rounded up at the first
        m = np.where(np.arange(40) % 20 == 0, 1.0, small)
        m[21:] = 0.0
        m[21] = small
        exact = [sum(map(Q, m[:20].tolist())), sum(map(Q, m[20:].tolist()))]
        plain = np.bincount(system.rule_of, m)
        assert any(Q(float(v)) != e for v, e in zip(plain, exact))  # the plain sum misses
        for side in (1, -1):
            got = system.operator(y, side, m)
            assert all(side * (Q(float(v)) - e) >= 0 for v, e in zip(got, exact))


def _extreme_share(j, a_lo, a_hi, lo, hi, largest):
    """The largest (least) `n q_j a_j / Σ q a` over `{lo ≤ q ≤ hi, Σ q = 1}` and `a_lo ≤ a ≤ a_hi`, in fractions: a ratio
    of linear forms is extreme at a vertex, where all coordinates but one sit at an end."""
    n = len(lo)
    a = [Q(float((a_hi if (i == j) == largest else a_lo)[i])) for i in range(n)]
    ends = [(Q(float(x)), Q(float(y))) for x, y in zip(lo, hi)]
    values = []
    for free in range(n):
        for q in itertools.product(*(ends[:free] + [(Q(0),)] + ends[free + 1:])):
            rest = 1 - sum(q)
            if ends[free][0] <= rest <= ends[free][1]:
                q = q[:free] + (rest,) + q[free + 1:]
                values.append(n * q[j] * a[j] / sum(x * y for x, y in zip(q, a)))
    return max(values) if largest else min(values)


def test_the_share_enclosure_of_a_row_holds_the_exact_extremes():
    """Both ends of the certified share bounds against the exact extremes, on 200 rows; close to them as well."""
    rng = np.random.default_rng(0)
    for _ in range(200):
        n = int(rng.integers(2, 5))
        q, reach, a = rng.dirichlet(np.ones(n)), rng.uniform(0, 0.2, n), np.exp(rng.normal(0, 3, n))
        lo, hi = np.maximum(q - reach, 0), np.minimum(q + reach, 1)
        a_lo, a_hi = a * (1 - 1e-3 * rng.random(n)), a * (1 + 1e-3 * rng.random(n))
        j = int(rng.integers(n))
        lower, upper = enclosure._share_bounds_row(j, a_lo, a_hi, lo, hi)
        least, most = (_extreme_share(j, a_lo, a_hi, lo, hi, largest) for largest in (False, True))
        assert Q(lower) <= least and most <= Q(upper)
        assert lower >= float(least) * (1 - 1e-9) and upper <= float(most) * (1 + 1e-9)


def test_the_knapsack_bound_covers_the_terms_its_float_sum_loses():
    """`_knapsack_upper` at a sum of `1` and 126 terms just below half a unit in its last place: many of them are lost in
    the float sum. The exact maximum by the greedy fill in fractions."""
    w, hi, lo = np.zeros(128), np.ones(128), np.zeros(128)
    w[0], hi[0] = 2.0, 0.5
    w[1:127], hi[1:127] = 2.0**-40, 2.0**-13 * (1 - 2.0**-20)
    spare, exact = Q(1), Q(0)
    for j in range(128):  # the weights descend
        take = min(Q(float(hi[j])), spare)
        spare, exact = spare - take, exact + take * Q(float(w[j]))
    assert spare == 0 and exact <= Q(enclosure._knapsack_upper(w, lo, hi)) <= exact + Q(1, 2**44)


def test_the_margin_vector_is_checked_whatever_the_solver_returns(monkeypatch):
    """VI.13(i): the vector handed out has `Φ^up(u) ≤ u`, read here in fractions; from a linear solve a tenth too low the
    iterates stay below the fixed point, and nothing is handed out."""
    g = scfg.Grammar.from_text('S -> S S | "a" | "b" S')
    box = corners.visit_box(g, np.array([200.0, 1000.0, 300.0]), 0.05)
    upper = corners._Corners(g, np.ones(3), box, maximise=True)
    u = Q(float(decision._margin_vector(upper)[0][0]))
    weight, spare, total = [1 + 2 * u, 1 + u, Q(1)], 1 - sum(Q(float(x)) for x in box.low), Q(0)
    for w, p in zip(weight, (0, 2, 1)):  # the dearest production first
        low, high = Q(float(box.low[p])), Q(float(box.high[p]))
        take = min(high - low, spare)
        spare, total = spare - take, total + (low + take) * w
    assert spare == 0 and total <= u
    solve = decision.systems.resolvent_solve
    monkeypatch.setattr(decision.systems, "resolvent_solve", lambda *a, **k: 0.9 * solve(*a, **k))
    assert decision._margin_vector(upper) is None


def test_the_coefficients_of_a_powered_sum_are_rounded_up(monkeypatch):
    """`Y_β` is solved at coefficients not below `β` times the upper row bounds, and so not below `β ln P(p|R)`: the
    products in fractions."""
    p = scfg.Grammar.from_text('S -> S S | "a" | "b" S | "c"').price(shares={"S": [0.7, 1.3, 1.1, 0.9]})
    ends = [Q(float(x)) for x in common.log_row_bounds(p)[1]]
    assert all(end >= Q(float(x)) for end, x in zip(ends, np.log(p.probabilities.array)))
    seen, solve = [], systems.certified_least_solution
    monkeypatch.setattr(systems, "certified_least_solution", lambda g, c, *a, **k: (seen.append(c), solve(g, c, *a, **k))[1])
    orders = np.random.default_rng(0).uniform(0.8, 1, 50).tolist()
    for beta in orders:
        images.image_powered_sum(p, lambda d: d.size, beta, 1)
    assert len(seen) == len(orders)
    for beta, coefficients in zip(orders, seen):
        assert all(Q(float(c)) >= Q(beta) * end for c, end in zip(coefficients, ends))


def test_the_mass_of_an_image_is_not_above_the_exact_one():
    """II.54: every derivation of at most nine rule applications is its own image: the logarithm of its mass, read at
    the lower row bounds, against the logarithm in 50 digits of the product in fractions."""
    p = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"').import_probabilities({"S": [0.3, 0.33, 0.37]})
    P = [Q(float(x)) for x in p.probabilities.array]
    met = []
    masses, _ = images._image_masses(p, lambda d: met.append(tuple(n.production.index for n in d.nodes())) or met[-1], 9, None)
    assert len(masses) == len(met) == 2**9 - 1
    context = decimal.Context(prec=50)
    for productions, log_mass in zip(met, masses):
        exact = math.prod(P[k] for k in productions)
        log_exact = context.ln(context.divide(decimal.Decimal(exact.numerator), decimal.Decimal(exact.denominator)))
        assert log_exact - decimal.Decimal("1e-10") <= decimal.Decimal(log_mass) <= log_exact


def test_the_total_of_an_image_is_rounded_down(monkeypatch):
    """The same with the width of the row bounds taken away: images of several derivations each, whose logarithms are
    added in floats, against the sum of their exponentials in 50 digits."""
    p = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"').import_probabilities({"S": [0.3, 0.33, 0.37]})
    log_P = np.log(p.probabilities.array)
    monkeypatch.setattr(common, "log_row_bounds", lambda priced: (log_P, log_P))
    met = collections.defaultdict(list)

    def image(d):
        rows = [n.production.index for n in d.nodes()]
        key = (len(rows), sum(rows) % 8)
        met[key].append(sum(Q(float(log_P[k])) for k in rows))
        return key

    masses, _ = images._image_masses(p, image, 9, None)
    assert len(masses) == len(met) > 30
    context = decimal.Context(prec=50)
    for parts, log_mass in zip(met.values(), masses):
        exact = sum(context.exp(context.divide(decimal.Decimal(x.numerator), decimal.Decimal(x.denominator))) for x in parts)
        assert decimal.Decimal(log_mass) <= context.ln(exact) <= decimal.Decimal(log_mass + 1e-12)


def test_the_error_bound_of_the_shares_covers_an_expected_charge_that_is_off():
    """III.7(v) at `S → a S | b`, `(q, 1 − q)`, unit charges, `Γ̄ = 1/(1 − q)`: shares read at a `Γ̄` wrong by a relative
    `1e-6`, against the exact ones in fractions; near the critical law the residual is `1 − q` times the error it stands for."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    for q in (0.5, 0.99, 0.9999):
        Q_ = np.array([q, 1 - q])
        exact = 1 / (1 - Q(q))
        for off in (1e-6, -1e-6):
            x = float(exact) * (1 + off)
            bound = chart.share_error_bound(g, Q_, np.ones(2), expected_charge=np.array([x]))
            through = 1 + Q(x), Q(1)
            total = sum(Q(float(w)) * t for w, t in zip(Q_, through))
            for t, right in zip(through, (1 + exact, Q(1))):
                assert abs((t / total) / (right / exact) - 1) <= Q(bound)
            assert bound <= 1e-5


def test_a_probability_of_the_order_is_read_from_below():
    """II.49(b): the least probability among the first forty is not above any exact product of the stored probabilities,
    though the order's keys are rounded to nine decimals."""
    p = scfg.Grammar.from_text('S -> "a" S | "b" S | "c"').import_probabilities({"S": [0.3, 0.33, 0.37]})
    order = ProbabilityOrder(p)
    order.first(40)
    P = [Q(float(x)) for x in p.probabilities.array]
    for item in order._merge(0, order._L, 40):
        exact = math.prod(P[node.production.index] for node in item.derivations[0].nodes())
        low = Q(order.least_probability([item]))
        assert low <= exact <= low * (1 + Q(1, 10**6))


@pytest.mark.parametrize("off", [1e-6, -1e-6])
def test_the_ratio_bound_is_checked_whatever_the_lambert_function_returns(monkeypatch, off):
    """V.D16: `ln κ` is a `u` with `u ≥ Ψ(λ, e^u)`, `Ψ` recomputed in 60 digits, even when the Lambert `W` behind it is
    wrong by a relative `1e-6`: the root search proposes, the one-sided check decides."""
    from test_sweep import _psi_decimal, _skewed_chain

    N = 10**6
    sweep = Sweep(_skewed_chain(), budget=0.05)
    sweep.route = "collision"
    ramp = solve_ramp(sweep._staleness(120, N, N, ()), 20.0)
    lambert = kappa.lambert_w_exp
    monkeypatch.setattr(kappa, "lambert_w_exp", lambda y: lambert(y) * (1 + off))
    u = kappa.log_kappa(ramp)
    assert u < ramp.strength * (N - 1) / 10  # the root, not the cap
    assert _psi_decimal(ramp, u) <= decimal.Decimal(u)


def test_the_centred_ledger_holds_the_solution_at_every_corner():
    """IV.21(c): `(I − M)^{-1} s` for `M` at either end of a box of nonnegative 2 x 2 matrices and `s` at every corner of
    its own, solved in fractions, lies between the two ends."""
    rng = np.random.default_rng(0)
    for _ in range(50):
        M_lo = rng.uniform(0, 0.3, (2, 2))
        M_hi = M_lo + rng.uniform(0, 0.15, (2, 2))
        s_lo = rng.uniform(-2, 2, 2)
        s_hi = s_lo + rng.uniform(0, 0.5, 2)
        lo, hi = diversity_certified._centred_ledger(sp.csr_matrix(M_lo), sp.csr_matrix(M_hi), s_lo, s_hi)
        for M in (M_lo, M_hi):
            (a, b), (c, d) = [[int(i == j) - Q(float(M[i, j])) for j in range(2)] for i in range(2)]
            for s in itertools.product(*zip(s_lo, s_hi)):
                s, t = (Q(float(x)) for x in s)
                exact = (d * s - b * t) / (a * d - b * c), (a * t - c * s) / (a * d - b * c)
                assert all(Q(float(x)) <= e <= Q(float(y)) for x, e, y in zip(lo, exact, hi))


def test_the_steps_of_the_diversity_certificate_cover_their_rounding(monkeypatch):
    """IV.21(c), each step against its own formula in 40 digits, at the very doubles it is read from, on a grammar whose
    gains are small: the gain of a stay `ln Γ̄(p) − ln γ(p)`, a sum of three logarithms that cancel; the row
    `P(p) = Γ̄(R)/(n Γ̄(p))`; the source `ln n − ln Γ̄(R) + Σ_p P g` of a component's ledger. Shares are equal, `ln m = 0`."""
    g = scfg.Grammar.load(str(GRAMMARS / "json_value.json"))
    readings, rows, sources = [], [], []
    through, row_sums = diversity_certified.LogSystem.through_bounds, diversity_certified._weighted_row_sums
    ledger = diversity_certified._centred_ledger

    def reading(self, w):
        readings.append((self, w, through(self, w)))
        return readings[-1][2]

    def summing(*step):
        rows.append((*readings[-2:], *step, row_sums(*step)))
        return rows[-1][-1]

    def solving(M_lo, M_hi, src_lo, src_hi):
        sources.append((rows[-1], src_lo, src_hi))
        return ledger(M_lo, M_hi, src_lo, src_hi)

    monkeypatch.setattr(diversity_certified.LogSystem, "through_bounds", reading)
    monkeypatch.setattr(diversity_certified, "_weighted_row_sums", summing)
    monkeypatch.setattr(diversity_certified, "_centred_ledger", solving)
    diversity_certified.certified_exports(g)
    D, stays = (lambda x: decimal.Decimal(float(x))), 0
    with decimal.localcontext(prec=40):
        for (at_lo, w_lo, (_, low, _)), (at_hi, w_hi, (_, _, high)), P_lo, P_hi, f_lo, f_hi, rule_of, _, _ in rows:
            for p, R in enumerate(rule_of):
                assert D(P_lo[p]) <= (D(w_lo[R]) - D(high[p])).exp() / D(at_lo.n[R])
                assert D(P_hi[p]) >= min((D(w_hi[R]) - D(low[p])).exp() / D(at_lo.n[R]), 1)
            for p in np.flatnonzero(np.diff(at_lo.C.indptr)):
                anchor = D(at_lo.sigma[rule_of[p]])
                assert D(f_lo[p]) <= max(D(low[p]) + anchor - D(at_hi.log_gamma[p]), 0)
                assert D(f_hi[p]) >= D(high[p]) + anchor - D(at_lo.log_gamma[p])
                stays += 1
        scales = scfg.charge.resolve(scfg.families.DiversityCharge(), g).solution.log_scale
        cyclic = [piece for piece in pieces(g) if piece.inside.nnz]
        assert stays > 5 and len(cyclic) == len(sources) > 0
        for piece, (((at, w_lo, _), (_, w_hi, _), *_, (S_lo, S_hi)), src_lo, src_hi) in zip(cyclic, sources):
            for R, rule in enumerate(piece.rules):
                frame = D(at.n[R]).ln() - D(scales[rule]) - D(at.sigma[R])
                assert D(src_lo[R]) <= frame - D(w_hi[R]) + D(S_lo[R])
                assert D(src_hi[R]) >= frame - D(w_lo[R]) + D(S_hi[R])


# -- the elementary steps: products, quotients, sums in logarithms -------------------------------------------------------


def test_products_and_quotients_are_rounded_away_from_the_exact_value():
    """5000 pairs of random doubles; a factor zero makes the product exactly zero."""
    a, b = np.random.default_rng(0).uniform(0.1, 10, (2, 5000))
    ends = zip(a, b, bracket.mul_down(a, b), bracket.mul_up(a, b), ratio_down(a, b), ratio_up(a, b))
    for x, y, low, high, below, above in ends:
        assert Q(float(low)) < Q(float(x)) * Q(float(y)) < Q(float(high)) and high <= low * (1 + 1e-15)
        assert Q(float(below)) < Q(float(x)) / Q(float(y)) < Q(float(above)) and above <= below * (1 + 1e-15)
    assert bracket.mul_down(0.0, 3.0) == bracket.mul_up(0.0, 3.0) == 0.0


def test_a_product_with_reference_counts_covers_terms_of_both_signs():
    """`C x` for 300 references and an `x` of either sign whose terms nearly cancel, in fractions."""
    rng = np.random.default_rng(0)
    for _ in range(200):
        counts, x = rng.integers(1, 4, 300), rng.normal(size=300) * 10.0 ** rng.integers(-8, 3, 300)
        lo, hi = bracket.signed_mulvec_bounds(sp.csr_matrix(counts.astype(float)), x)
        exact = sum(int(c) * Q(t) for c, t in zip(counts, x.tolist()))
        assert Q(float(lo[0])) <= exact <= Q(float(hi[0]))


def test_the_least_entropy_term_on_an_interval_is_at_its_lower_end():
    """`−t ln t` is concave, so its least value on `[a, b]` is at `a` or at `b`: at either, by the interval."""
    a, b = np.array([0.1, 0.3, 0.0, 0.5]), np.array([0.2, 0.99, 0.5, 0.9])
    low = bracket.neg_mul_log_lo(a, b)
    exact = [-0.1 * math.log(0.1), -0.99 * math.log(0.99), 0.0, -0.9 * math.log(0.9)]
    assert low == pytest.approx(exact, rel=1e-14, abs=0) and np.all(low <= exact)


def test_the_error_of_a_log_sum_exp_is_within_its_bound():
    """`ln Σ e^t` of 2000 terms, in 40 digits: the float value is off by less than `lse_error`, and in some row by more
    than one unit in its last place."""
    rng, seen = np.random.default_rng(0), 0.0
    with decimal.localcontext(prec=40):
        for size in (2, 50, 2000):
            for _ in range(5):
                terms = rng.uniform(-3, 0.5, size)
                got = float(logsolve.log_sum_exp(terms, np.zeros(size, dtype=int), 1)[0])
                miss = abs(decimal.Decimal(got) - sum(decimal.Decimal(t).exp() for t in terms.tolist()).ln())
                assert miss <= decimal.Decimal(float(logsolve.lse_error(size, got)))
                seen = max(seen, float(miss) / math.ulp(got))
    assert seen > 0.1


def _log_operator(system, v):
    """`(ln Γ̄(p) − σ, ln Φ(R) − σ)` of a `LogSystem` at `v`, in decimals from its charge, anchors and references."""
    D, C = decimal.Decimal, system.C.toarray()
    sigma, v = ([D(x) for x in xs.tolist()] for xs in (system.sigma, v))
    through = [(D(float(system.log_gamma[p])).exp()
                + sum(D(float(C[p, S])) * (sigma[S] + v[S]).exp() for S in range(system.size))).ln() - sigma[R]
               for p, R in enumerate(system.rule_of.tolist())]
    phi = [(D(float(system.n[R]))
            / sum((D(float(system.log_m[p])) - through[p]).exp() for p in np.flatnonzero(system.rule_of == R))).ln()
           for R in range(system.size)]
    return through, phi


def test_the_pricing_operator_in_logarithms_lies_between_its_bounds():
    """`LogSystem`: the charge through each production and the operator at each rule at 200 random states, charges from
    `e^-30` to `e^30`, in 50 digits; the ends are apart by no more than `1e-11`."""
    g = scfg.Grammar.from_text('S -> T S | "a" | S S\nT -> S T | "b" | T T S')
    rng = np.random.default_rng(0)
    with decimal.localcontext(prec=50):
        for _ in range(200):
            log_gamma, log_m = rng.uniform(-30, 30, 6), rng.uniform(-3, 1, 6)
            system = logsolve.LogSystem(log_gamma, g.C, log_m, g.n, g.prod_rule)
            v = rng.uniform(-5, 20, 2)
            through, phi = _log_operator(system, v)
            _, low, high = system.through_bounds(v)
            for (lo, hi), exact in (((low, high), through), (system.phi_bounds(v), phi)):
                assert all(decimal.Decimal(float(a)) < e < decimal.Decimal(float(b)) for a, e, b in zip(lo, exact, hi))
                assert np.max(hi - lo) <= 1e-11


# -- the variance and the covariance of a row -------------------------------------------------------------------------------


@pytest.mark.parametrize("width", [0.0, 0.3])
def test_the_spreads_of_a_row_lie_between_their_ends(width):
    """II.44(e): the variance and the covariance of two statistics under a row, in fractions, for laws, values and means
    inside their boxes: boxes of the given width around them, placed at random."""
    g = scfg.Grammar.from_text("S -> " + " | ".join(f'"a{k}"' for k in range(4)))
    rng = np.random.default_rng(0)

    def box(exact, least=-math.inf):
        x = np.array([float(e) for e in exact])
        below, above = width * rng.random((2, len(x))) * (rng.random((2, len(x))) < 0.7)
        # the nearest double can lie on either side of the exact value: one step outward holds it
        return np.maximum(np.nextafter(x - below, -np.inf), least), np.nextafter(x + above, np.inf)

    for _ in range(300):
        weights = [int(w) for w in rng.integers(1, 50, 4)]
        P = [Q(w, sum(weights)) for w in weights]
        y, z = ([Q(int(n), 7) for n in rng.integers(-20, 20, 4)] for _ in range(2))
        mean_y, mean_z = (sum(p * t for p, t in zip(P, x)) for x in (y, z))
        bounds = types.SimpleNamespace(**dict(zip(("lo", "hi"), box(P, 0.0))))
        ys, zs, my, mz = box(y), box(z), box([mean_y]), box([mean_z])
        variance = sum(p * (t - mean_y) ** 2 for p, t in zip(P, y))
        covariance = sum(p * (t - mean_y) * (w - mean_z) for p, t, w in zip(P, y, z))
        for (lo, hi), exact in ((bracket.row_spread_ends(g, bounds, *ys, *my), variance),
                                (bracket.row_cospread_ends(g, bounds, *ys, *my, *zs, *mz), covariance)):
            assert Q(float(lo[0])) <= exact <= Q(float(hi[0]))
            if not width:
                assert hi[0] - lo[0] <= 1e-11


def test_the_product_of_two_intervals_is_spanned_by_their_corners():
    rng = np.random.default_rng(0)
    for _ in range(300):
        (a, b), (c, d) = np.sort(rng.uniform(-2, 2, (2, 2)), axis=1)
        lo, hi = bracket._interval_mul(a, b, c, d)
        corners_ = [Q(float(x)) * Q(float(y)) for x in (a, b) for y in (c, d)]
        assert Q(float(lo)) < min(corners_) and max(corners_) < Q(float(hi)) and hi - lo <= float(max(corners_) - min(corners_)) + 1e-14


# -- the Diversity certificate ----------------------------------------------------------------------------------------------


def test_the_rows_of_the_diversity_certificate_are_summed_outward():
    """`Σ_p P f` over 1000 productions, `P` and `f` in boxes: the least and the greatest in fractions, by the sign of `f`."""
    rng, rule_of = np.random.default_rng(0), np.zeros(1000, dtype=int)
    for _ in range(50):
        P = rng.random(1000)
        f = rng.normal(size=1000) * 10.0 ** rng.integers(-6, 3, 1000)
        for eps in (0.0, 1e-3):
            P_lo, P_hi, f_lo, f_hi = P, P * (1 + eps), f, f + eps
            lo, hi = diversity_certified._weighted_row_sums(P_lo, P_hi, f_lo, f_hi, rule_of, 1)
            least = sum(Q(float(l if t >= 0 else h)) * Q(float(t)) for l, h, t in zip(P_lo, P_hi, f_lo))
            greatest = sum(Q(float(h if t >= 0 else l)) * Q(float(t)) for l, h, t in zip(P_lo, P_hi, f_hi))
            assert Q(float(lo[0])) <= least and greatest <= Q(float(hi[0]))


def test_the_mean_matrix_of_the_diversity_certificate_is_bounded_outward():
    """One rule naming itself in 400 productions: the entry `Σ_p P(p) c_p` in fractions."""
    g = scfg.Grammar.from_text("S -> " + " | ".join(f'"a{k}" ' + "S " * (1 + k % 3) for k in range(400)) + ' | "x"')
    (piece,) = pieces(g)
    rng = np.random.default_rng(0)
    for _ in range(50):
        P = rng.random(401)
        lo, hi = diversity_certified._mean_bounds(piece, P, P)
        exact = sum(Q(p) * int(c) for p, c in zip(P.tolist(), piece.inside.toarray()[:, 0]))
        assert Q(float(lo[0, 0])) <= exact <= Q(float(hi[0, 0])) and hi[0, 0] <= lo[0, 0] * (1 + 1e-12)


def test_the_exports_of_a_rule_of_exits_hold_the_exact_logarithm():
    """IV.5(b): at equal shares `ln eff = ln Σ_p 1/γ(p)`, over 2000 exits, in 40 digits."""
    rng, rule_of = np.random.default_rng(0), np.zeros(2000, dtype=int)
    nothing = np.full(1, -np.inf), np.full(1, np.inf)  # no other enclosure to be cut with
    with decimal.localcontext(prec=40):
        for _ in range(10):
            log_gamma = rng.uniform(-3, 0, 2000)
            lo, hi = diversity_certified._all_exit_exports(np.zeros(2000), log_gamma, log_gamma, rule_of, 1, None, None, *nothing)
            exact = sum((-decimal.Decimal(t)).exp() for t in log_gamma.tolist()).ln()
            assert decimal.Decimal(float(lo[0])) <= exact <= decimal.Decimal(float(hi[0])) and hi[0] - lo[0] <= 1e-8


def test_the_ledger_solutions_are_checked_whatever_the_solver_returns(monkeypatch):
    """`_affine_upper` and `_affine_lower` return an `x ≥ y + Mx` and an `x ≤ y + Mx`, exactly, when the linear solve that
    proposes them is wrong by a relative `1e-10`."""
    rng, solve = np.random.default_rng(0), diversity_certified._float_solve
    monkeypatch.setattr(diversity_certified, "_float_solve",
                        lambda *a: (lambda z: z * (1 + 1e-10 * rng.uniform(-1, 1, z.shape)))(solve(*a)))
    for _ in range(50):
        M, y = rng.uniform(0, 0.45, (2, 2)), rng.uniform(0.1, 2, 2)
        for solution, sign in ((diversity_certified._affine_upper, 1), (diversity_certified._affine_lower, -1)):
            x = [Q(float(t)) for t in solution(sp.csr_matrix(M), y)]
            assert all(sign * (x[i] - Q(float(y[i])) - sum(Q(float(M[i, j])) * x[j] for j in range(2))) >= 0 for i in range(2))
            assert min(x) > 0


# -- the brackets of a solved charge and the repeat measure ------------------------------------------------------------------


def test_the_brackets_of_a_solved_charge_are_checked_whatever_the_refinement_returns(monkeypatch):
    """The lower end `y` has `Φ(y) ≥ y` and the upper one `Φ(y) ≤ y`, in fractions, when the state they start from is
    wrong by a relative `1e-7` and nothing refines it."""
    g = scfg.Grammar.from_text('S -> T S | "a" | S S\nT -> S T | "b"')
    rng = np.random.default_rng(0)
    monkeypatch.setattr(solve_bracket, "_refine", lambda system, x: x)
    for _ in range(30):
        gamma, shares = rng.uniform(0.5, 2, 5), np.array([0.9, 1.5, 0.6, 0.8, 1.2])
        solved = scfg.solve.global_system(g, gamma, shares)
        start = g.price(gamma, shares=shares).solved_charge.array * (1 + 1e-7 * rng.uniform(-1, 1, 2))
        for end, sign in ((solve_bracket.lower_bracket(solved, start), 1), (solve_bracket.upper_bracket(solved, start), -1)):
            y = [Q(float(t)) for t in end]
            through = [Q(float(gamma[p])) + sum(int(g.C[p, S]) * y[S] for S in range(2)) for p in range(5)]
            for R in range(2):
                phi = int(g.n[R]) / sum(Q(float(shares[p])) / through[p] for p in np.flatnonzero(g.prod_rule == R))
                assert sign * (phi - y[R]) >= 0
            assert np.max(np.abs(end / start - 1)) < 1e-4


def test_the_repeat_measure_of_a_stage_holds_the_exact_weighted_sum(monkeypatch):
    """V.D22 in fractions, at pair masses given as doubles, and at draws so many that the number of pairs is no double."""
    masses = iter(np.random.default_rng(0).random(10_000).tolist())
    monkeypatch.setattr(collision, "pair_mass", lambda mu, nu: (lambda m: collision.Mass(m, m, m))(next(masses)))
    given = np.random.default_rng(0).random(10_000).tolist()
    used = 0
    for n1, n2, own in [(3, 5, 7), (60, 50, 80), (10**9 + 7, 10**9 + 9, 10**9 + 21)] * 100:
        N = n1 + n2 + own
        reading = collision.CollisionMeasure(N, own, ((None, n1), (None, n2))).reading(None)
        weights = [n1 * (n1 - 1) // 2, n1 * n2, n2 * (n2 - 1) // 2, own * (own - 1) // 2, n1 * own, n2 * own]
        exact = sum(w * Q(m) for w, m in zip(weights, given[used:used + 6])) / N
        used += 6
        assert Q(reading.lower) < exact < Q(reading.upper) and reading.upper <= reading.lower * (1 + 1e-14)


def _solved_exactly(A, b):
    """`(I − A)^{-1} b` in decimals, by elimination without pivoting (`A` nonnegative, of radius below one)."""
    m = len(b)
    rows = [[(i == j) - A[i][j] for j in range(m)] + [b[i]] for i in range(m)]
    for k in range(m):
        rows[k] = [x / rows[k][k] for x in rows[k]]
        for i in range(m):
            if i != k:
                rows[i] = [x - rows[i][k] * y for x, y in zip(rows[i], rows[k])]
    return [row[-1] for row in rows]


@pytest.mark.parametrize("text", ['S -> "a" A | "b" B | "c"\nA -> "d" B | "e" S | "f" A\nB -> "g" S | "h" S',
                                  'S -> "a" A | "b" B | "c"\nA -> "d" B | "e" S | "f" A\nB -> "g" S | "h" A'])
def test_the_exit_free_rules_of_a_forced_law_are_solved_outward(monkeypatch, text):
    """`y_R = Σ_t a_t y_t + b_R` over the rules of a component without an exit, one after the other or in a loop: at every
    count the lower and the upper end, given in logarithms, hold the solution at the coefficients of each end in 40 digits."""
    solve, seen = forced_powered._solve_sum, []
    monkeypatch.setattr(forced_powered, "_solve_sum", lambda part, coef, b, terms: (
        seen.append((part, coef.copy(), b.copy(), solve(part, coef, b, terms))), seen[-1][-1])[1])
    p = scfg.Grammar.from_text(text).price()
    for beta in (0.5, 0.9, 1.0):
        ForcedLaw(p, Ranges((40,), (1,))).powered_sum(beta)
    compared = 0
    with decimal.localcontext(prec=40):
        for part, coef, b, y in seen:
            for ch, sign in ((0, 1), (2, -1)):
                if not np.all(np.isfinite(b[ch])):
                    continue
                A = [[decimal.Decimal(0)] * part.m for _ in range(part.m)]
                for t, (R, S) in enumerate(zip(part.plan.owner.tolist(), part.plan.kid.tolist())):
                    A[R][S] += decimal.Decimal(float(coef[ch, t])).exp()
                exact = _solved_exactly(A, [decimal.Decimal(float(x)).exp() for x in b[ch]])
                assert all(sign * (e.ln() - decimal.Decimal(float(z))) > 0 for e, z in zip(exact, y[ch]))
                compared += 1
    assert compared > 50


def test_an_integer_weight_lies_between_two_doubles():
    for w in (0, 1, 2**53, 2**53 + 1, 2**60 + 1, 2**60 - 1, 3**50):
        lo, hi = collision._ends(w)
        assert int(lo) <= w <= int(hi) and hi - lo <= 2 * math.ulp(lo)
    assert collision._ends(2**53) == (2.0**53, 2.0**53)
