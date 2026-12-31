"""The measurements on hard inputs: cut pricings, laws given on rules the start does not reach, probabilities far
below one, statistics that are large and close together, values past the double range, and arguments that are no
answer to the question asked. Every expected value is computed here: by enumeration, in exact fractions, or by hand."""

import inspect
import itertools
import math
import pathlib
import random
from decimal import Decimal, localcontext
from fractions import Fraction as F

import numpy as np
import pytest

import scfg
from scfg import measure
from scfg.errors import InvalidArgument, Refused, Undecided, UnknownName, Unrepresentable, WrongType
from scfg.measure import counting_sequence, maxent_radius

G = scfg.Grammar.from_text
WORDS = 'S -> A B | B A\nA -> "a" | "b" | "c"\nB -> "x" | "y"'  # 12 derivations, all of three nodes, 12 words


def exact_solve(A, b):
    """`x` with `A x = b` in fractions."""
    n = len(b)
    rows = [[F(v) for v in A[i]] + [F(b[i])] for i in range(n)]
    for i in range(n):
        k = next(j for j in range(i, n) if rows[j][i] != 0)
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(n):
            if j != i:
                rows[j] = [a - rows[j][i] * c for a, c in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def exact_moments(g, P, f):
    """`(mean, variance)` per rule of the sum of `f` over a derivation, from the first two moments in fractions."""
    P, f = [F(float(v)) for v in P], [F(float(v)) for v in f]
    refs = [[g.rule_index(S) for S in p.refs] for p in g.productions]
    n = len(g.rules)
    A = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    for p, R in enumerate(g.prod_rule):
        for S in refs[p]:
            A[int(R)][S] -= P[p]
    mean = exact_solve(A, [sum(P[p] * f[p] for p in range(len(P)) if g.prod_rule[p] == R) for R in range(n)])
    # E X² = Σ_p P_p (Σ_i E X_i² + (f_p + Σ_i E X_i)² − Σ_i (E X_i)²)
    rest = [F(0)] * n
    for p, R in enumerate(g.prod_rule):
        y = f[p] + sum(mean[S] for S in refs[p])
        rest[int(R)] += P[p] * (y * y - sum(mean[S] ** 2 for S in refs[p]))
    second = exact_solve(A, rest)
    return mean, [s - m * m for s, m in zip(second, mean)]


# -- moments ----------------------------------------------------------------------------------------------------


def test_charge_moments_at_a_cut_pricing_are_those_of_the_whole_derivation():
    p = G('S -> S T | "a" U\nT -> "t1" | "t2" U\nU -> "u" | "v" | "w" "w"').price(charge=scfg.DiversityCharge())
    assert p.cut
    mean, variance = exact_moments(p.grammar, p.probabilities.array, p.charge.array)
    assert measure.charge_mean(p).array == pytest.approx([float(v) for v in mean], rel=1e-12)
    assert measure.charge_variance(p).array == pytest.approx([float(v) for v in variance], rel=1e-10, abs=1e-15)
    assert float(variance[0]) == pytest.approx(1.58546, abs=1e-5)


@pytest.mark.parametrize("base", [1e7, 1e9, 1e12])
def test_variance_keeps_the_digits_of_close_values(base):
    """`f = (base, base + 1)` at probabilities one half: the variance is `1/4`."""
    p = G('S -> "a" | "b"').price()
    assert measure.statistic_variance(p, [base, base + 1])["S"] == pytest.approx(0.25, rel=1e-12)
    assert measure.statistic_covariance(p, [base, base + 1], [base + 1, base])["S"] == pytest.approx(-0.25, rel=1e-12)


def test_variance_of_close_charges():
    q = G('S -> "a" | "b"').price(charge={("S", 0): 1e6, ("S", 1): 1e6 + 0.01})
    gap = F(1e6 + 0.01) - F(1e6)
    P = [F(float(v)) for v in q.probabilities.array]
    true = float(P[0] * P[1] * gap**2)
    assert measure.charge_variance(q)["S"] == pytest.approx(true, rel=1e-9, abs=0)
    assert measure.statistic_variance(q)["S"] == pytest.approx(true, rel=1e-9)


def test_variances_at_extreme_charges():
    """Charges `1, 10^300, 10^-300, 1, 1, 1` at equal shares: `Γ̄(A) = 2·10^-300`, `P(A→b) = 10^-300`, and
    `P(S→BA) = 2·10^-300` at `Γ̄(S) = 4`, so `Var(S) = 2·10^300` and `Var(A) = 10^-300`, by the two-point law."""
    e = G('S -> A B | B A\nA -> "a" | "b"\nB -> "x" | "y"').price(charge=np.array([1.0, 1e300, 1e-300, 1.0, 1.0, 1.0]))
    for variance in (measure.statistic_variance(e), measure.charge_variance(e)):
        assert variance.array == pytest.approx([2e300, 1e-300, 0.0], rel=1e-12, abs=0)
    residual = measure.cross_read(e, scfg.UnitCharge()).residual
    assert residual["S"] == pytest.approx(math.log(2), rel=1e-12)


def test_moment_past_the_doubles_is_refused():
    p = G('S -> "a" | "b"').price()
    with pytest.raises(Unrepresentable, match="larger unit"):
        measure.statistic_variance(p, [1e200, -1e200])


def test_residual_and_mean_depth_keep_small_values():
    """The residual `ln n − H(θ)` of shares near equal, and a mean mark depth far below one: both would be lost as a
    difference of numbers near one."""
    p = G('S -> A | "a"\nA -> "b"').price(shares={"S": [1e-20, 2.0 - 1e-20]})
    # the mark lies at A with probability P(S→A)·Γ̄(A)/Γ̄(S), Γ̄(A) = 1
    true = float(p.probabilities[("S", 0)]) / float(p.solved_charge["S"])
    assert measure.mean_depth(p) == pytest.approx(true, rel=1e-12, abs=0) and true < 1e-19
    d = 1e-7
    q = G('S -> "a" | "b"').price(shares={"S": [1 + d, 1 - d]})
    # ln 2 − H((1+d)/2, (1−d)/2) = d²/2 + O(d⁴), at the shares the pricing holds
    held = q.shares.array[0] - 1.0
    residual = measure.cross_read(q, scfg.UnitCharge()).residual["S"]
    assert residual == pytest.approx(held**2 / 2, rel=0.05, abs=0)


def test_cross_entropy_does_not_depend_on_the_charge():
    p = G('S -> S S | "a" | "b"').price()
    q = p.with_shares({"S": [0.6, 1.2, 1.2]})
    P, Q = p.probabilities.array, q.probabilities.array
    true = float(-(P @ np.log(Q)) / (1 - 2 * P[0]))  # 1/(1 − 2P(S→SS)) nodes, each the row's cross entropy
    for gamma in (None, np.full(3, 1e12)):
        assert measure.cross_entropy(p, q, charge=gamma) == pytest.approx(true, rel=1e-12)


# -- strings ----------------------------------------------------------------------------------------------------


@pytest.mark.parametrize("a, b", [((0.1, 0.2, 2.7), (0.3, 1.7)), ((0.9, 1.0, 1.1), (0.9, 1.1)), ((0.7, 1.1, 1.2), (1.0, 1.0))])
def test_string_divergence_bracket_on_a_finite_language(a, b):
    """Every derivation of size three has its own word, so the divergence of the words is the sum over the twelve."""
    g = G(WORDS).price()
    p, q = g.with_shares({"B": list(b)}), g.with_shares({"A": list(a)})
    P, Q = p.probabilities, q.probabilities
    terms = []
    for s, i, j in itertools.product(range(2), range(3), range(2)):
        x = P[("S", s)] * P[("A", i)] * P[("B", j)]
        terms.append(x * math.log(x / (Q[("S", s)] * Q[("A", i)] * Q[("B", j)])))
    true = math.fsum(terms)
    r = measure.string_divergence(p, q, n=0, size=3)
    assert r.lower <= true <= r.upper
    assert r.upper - r.lower < 1e-11


def test_posterior_divergence_is_not_negative():
    p = G('S -> "a" | A\nA -> "a" | "b"').price()
    r = measure.string_divergence(p, p.with_shares({"S": [0.5, 1.5]}), n=50, seed=3, size=8)
    assert r.mean_posterior_divergence >= 0.0 and r.lower <= r.upper


def test_a_sentence_is_a_sequence_of_tokens():
    p = G('S -> "if" "x" | "skip"').price()
    assert measure.word_mass(p, ["skip"]) == pytest.approx(0.5, rel=1e-12)
    for text in ("skip", "if x"):
        with pytest.raises(WrongType, match="sequence of tokens"):
            measure.word_mass(p, text)


# -- a law given as rows ----------------------------------------------------------------------------------------


def test_law_visits_keeps_the_rows_of_unreached_rules():
    """`S → a` surely, `A → b` surely: `A` is not visited, and a derivation from it finishes surely."""
    r = measure.law_visits(G('S -> A | "a"\nA -> "b" | A A'), {"S": [0.0, 1.0], "A": [1.0, 0.0]})
    assert dict(r.finishing) == {"S": 1.0, "A": 1.0}
    assert np.array_equal(np.asarray(r.rows, dtype=float), [0.0, 1.0, 1.0, 0.0])
    assert dict(r.visits) == {"S": 1.0, "A": 0.0}


def test_law_visits_reads_a_named_statistic_and_refuses_a_partial_one():
    r = measure.law_visits(G('S -> S S | "a"'), {"S": [0.3, 0.7]})
    assert r.mean("size") == pytest.approx(1 / (1 - 2 * 0.3), rel=1e-12)
    with pytest.raises(InvalidArgument, match="missing"):
        r.mean({("S", 0): 1.0})


def test_a_law_with_nan_is_refused():
    with pytest.raises(InvalidArgument, match="NaN"):
        measure.law_visits(G('S -> S S | "a"'), {"S": [math.nan, 0.7]})


# -- the maximum-entropy law at radius zero and near one --------------------------------------------------------

FIVE = '''R0 -> R3 R0 | R4 R3 | R2 R3 | R4 R1 | "R00" | "R01" | "R02"
R1 -> R2 | R0 | R2 R4 R4 | R2 | "R10"
R2 -> R0 R2 R3 | R0 R2 R3 | R4 R1 | R3 R3 R4 | "R20" | "R21"
R3 -> R4 | R0 | R3 R0 R4 | R2 R1 | "R30" | "R31" | "R32"
R4 -> R0 R1 | R1 R1 R1 | R3 R0 R0 | R4 R3 | "R40"'''


def most_derivations(g):
    """The largest number of derivations from the start on an acyclic support: over every order of the rules, count
    with each rule using only earlier ones."""
    best = 0
    for order in itertools.permutations(g.rules):
        count = {}
        for R in order:
            count[R] = sum(math.prod(count.get(S, 0) for S in p.refs) for p in g.productions if p.rule == R)
        best = max(best, count[g.start])
    return best


def test_radius_zero_finds_the_largest_support():
    g = G(FIVE)
    r = measure.max_entropy_at_radius(g, 0.0)
    assert r.entropy == pytest.approx(math.log(most_derivations(g)), rel=1e-12)
    assert r.certificate.kind == "global" and r.certificate.supports > 0


def test_radius_zero_by_search_claims_nothing(monkeypatch):
    """Past the exhaustive limits the law returned is the best found: at most the maximum, certified in no field."""
    monkeypatch.setattr(maxent_radius, "ZERO_EXHAUSTIVE", 0)
    monkeypatch.setattr(maxent_radius, "ZERO_ORDERS", 0)
    g = G(FIVE)
    r = measure.max_entropy_at_radius(g, 0.0)
    assert r.entropy <= math.log(most_derivations(g)) + 1e-12
    c = r.certificate
    assert c.kind == "none" and c.supports == 0
    assert all(math.isnan(v) for v in (c.gradient, c.curvature, c.reopen_gain, c.multiplier))


def test_radius_zero_over_the_acyclic_supports(monkeypatch):
    """Where the orders are too many but few productions stay in their component, the supports themselves are listed: the
    answer is `ln` of the most derivations on one, counted here over every order, at 40 random grammars of two to four
    rules; and `global`, as at a loop of eight rules, whose 40320 orders pass the limit: without the reference that closes
    the loop `R0` has the eight derivations `R0 → … → Rk → t`."""
    ring = G("\n".join(f'R{k} -> R{(k + 1) % 8} | "t{k}"' for k in range(8)))
    r = measure.max_entropy_at_radius(ring, 0.0)
    assert r.entropy == pytest.approx(math.log(8), rel=1e-12)
    assert (r.certificate.kind, r.certificate.supports) == ("global", 8)  # one reference of the loop is left out
    monkeypatch.setattr(maxent_radius, "ZERO_ORDERS", 0)
    rng, checked = np.random.default_rng(268), 0
    while checked < 40:
        rules = "SABC"[:int(rng.integers(2, 5))]
        rows = {R: [f'"{R.lower()}"'] + [" ".join(rng.choice(list(rules), size=int(rng.integers(1, 3))))
                                         for _ in range(int(rng.integers(1, 4)))] for R in rules}
        g = G("\n".join(f"{R} -> {' | '.join(dict.fromkeys(row))}" for R, row in rows.items()))
        r = measure.max_entropy_at_radius(g, 0.0)
        assert r.entropy == pytest.approx(math.log(most_derivations(g)), rel=1e-12, abs=1e-12)
        assert r.certificate.kind == "global" and r.certificate.supports > 0
        checked += 1


@pytest.mark.parametrize("r", [0.5, 0.9, 0.99])
def test_radius_target_of_the_binary_grammar(r):
    """`S → S S | a | b` at radius `r = 2P(S→SS)`: the entropy is the row's over `1 − r`, greatest at equal `a`, `b`."""
    q = r / 2
    true = -(q * math.log(q) + (1 - q) * math.log((1 - q) / 2)) / (1 - r)
    law = measure.max_entropy_at_radius(G('S -> S S | "a" | "b"'), r)
    assert law.entropy == pytest.approx(true, rel=1e-6)
    assert law.certificate.kind == "local"


@pytest.mark.parametrize("r", [0.5, 0.9, 0.99])
def test_radius_target_with_a_linear_loop(r):
    """`S → S S | x S | a` at `r = 2 P_0 + P_1`: the greatest `h(P)/(1 − r)` on that segment, by a ternary search; near
    radius one the entropy is large and its gradient at the optimum is read on that scale."""
    def entropy(y):
        P = ((r - y) / 2, y, 1 - (r - y) / 2 - y)
        return -sum(v * math.log(v) for v in P) / (1 - r)

    lo, hi = 1e-12, r - 1e-12
    for _ in range(200):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (a, hi) if entropy(a) < entropy(b) else (lo, b)
    law = measure.max_entropy_at_radius(G('S -> S S | "x" S | "a"'), r)
    assert law.entropy == pytest.approx(entropy((lo + hi) / 2), rel=1e-6)
    assert law.certificate.kind == "local"


def test_radius_zero_entropy_is_not_negative():
    """One derivation at radius zero: entropy zero."""
    assert measure.max_entropy_at_radius(G('S -> S S | S S S | "a"'), 0.0).entropy == 0.0


# -- growth and discovery ---------------------------------------------------------------------------------------


@pytest.mark.parametrize("reading", [measure.equipartition_interval, measure.legendre_entropy_interval])
@pytest.mark.parametrize("steps", [(-0.1,), (0.0,), (), (math.nan,), (math.inf,)])
def test_chord_steps_are_positive(reading, steps):
    with pytest.raises(InvalidArgument, match="steps"):
        reading(G('S -> S S | "a"').price(shares={"S": [0.8, 1.2]}), steps=steps)


@pytest.mark.parametrize("name", [None, "c"])
def test_discovery_exponent_takes_few_solves(name, monkeypatch):
    """Each solve costs seconds on a large grammar: about twenty are used, and bisection alone would use a hundred."""
    if name is None:
        p = G('S -> S S | "a" | A\nA -> "c" S | "d" | A A S').price()
    else:
        path = pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real" / f"{name}.json"
        p = scfg.Grammar.load(str(path)).price()
    solves = []
    for solver in ("certified_least_solution", "log_least_solution"):
        original = getattr(counting_sequence, solver)
        monkeypatch.setattr(counting_sequence, solver, lambda *a, _f=original, **k: (solves.append(1), _f(*a, **k))[1])
    measure.discovery_exponent(p)
    assert 0 < len(solves) <= 30


def test_discovery_exponent_of_the_binary_grammar():
    """`Y = u Y² + v` with `u = P(S→SS)^β`, `v = 2P(S→a)^β` is finite exactly where `4uv ≤ 1`."""
    p = G('S -> S S | "a" | "b"').price()
    P = [float(v) for v in p.probabilities.array]
    lo, hi = 0.0, 1.0
    for _ in range(60):
        beta = (lo + hi) / 2
        lo, hi = (lo, beta) if 4 * P[0] ** beta * (P[1] ** beta + P[2] ** beta) <= 1 else (beta, hi)
    found = measure.discovery_exponent(p)
    assert found == pytest.approx(hi, abs=2e-12) and found <= hi
    assert measure.divergence_criterion(p).bound <= found + 1e-12


@pytest.mark.parametrize("loop", [0.31, 0.37, 0.41, 0.43, 0.47])
def test_divergence_criterion_is_not_above_its_order(loop):
    """`S → S S | a`: the powered radius `2 P(S→SS)^β` crosses one at `β = ln 2/−ln P(S→SS)`, in fifty digits."""
    p = G('S -> S S | "a"').import_probabilities({"S": [loop, 1 - loop]})
    with localcontext() as ctx:
        ctx.prec = 50
        held = Decimal(float(p.probabilities.log[0]))
        order = Decimal(2).ln() / -held
        bound = Decimal(measure.divergence_criterion(p).bound)
        assert 0 <= order - bound < Decimal("2e-12")


def test_stage_certificate_at_a_horizon_where_no_tuple_qualifies():
    """Four derivations of probability one quarter: at `x = 3/2` none has probability `1/x`, and nothing qualifies."""
    p = G('S -> "a" | "b" | "c" | "d"').price()
    r = measure.stage_certificate(p, 1.5)
    assert measure.counting_function(p, 1.5) == 0
    assert r.value == 0.0 and r.qualifying == 0 and r.tuple is None
    for text in (measure.stage_certificate.__doc__, measure.StageCertificate.__doc__):
        assert "qualifying > 0" in text


def test_discovery_bounds_arguments():
    q = G('S -> S S | "a"').import_probabilities({"S": [0.3, 0.7]})
    with pytest.raises(InvalidArgument, match="draws"):
        measure.discovery_bounds(q, math.nan, 0.95)
    with pytest.raises(InvalidArgument, match="horizon"):
        measure.discovery_bounds(q, 10, 0.95, horizon=math.nan)
    with pytest.raises(InvalidArgument, match="largest double"):
        measure.discovery_bounds(q, 10**400, 0.95)


@pytest.mark.filterwarnings("error")
def test_discovery_bounds_of_a_sure_derivation():
    lo, hi = measure.discovery_bounds(G('S -> "a"').price(), 3, 0.5).expected
    assert lo <= 1.0 <= hi and hi - lo < 1e-12


def test_image_bounds():
    """No draw finds nothing, also at an order where the powered sum is infinite; the bracket holds at the identity."""
    q = G('S -> S S | "a"').import_probabilities({"S": [0.3, 0.7]})
    assert measure.distinct_bound(q, 0, 0.1) == 0.0
    p = G('S -> "a" | "b" | "c"').price(shares={"S": [0.7, 1.1, 1.2]})
    for beta in (0.3, 0.7, 1.0):
        true = math.fsum(float(v) ** beta for v in p.probabilities.array)
        b = measure.image_powered_sum(p, lambda d: d.production.key, beta, 1)
        assert b.lower <= true <= b.upper and b.upper - b.lower < 1e-12


def test_image_horizon_is_a_size():
    p = G('S -> "a" | "b"').price()
    for reading in (lambda h: measure.fibre_bound(p, str, h), lambda h: measure.image_pressure(p, str, 1.0, h)):
        with pytest.raises(InvalidArgument, match="horizon"):
            reading("3")


# -- uses and covers --------------------------------------------------------------------------------------------


@pytest.mark.parametrize("m", [1e-3, 1e-12, 3e-16, 1e-17, 1e-200])
def test_the_chance_of_a_rare_use(m):
    """One application per derivation: the chance of using `S → b` is its probability, and the mean number of draws
    until it is used the inverse."""
    p = G('S -> "a" | "b"').price(shares={"S": [2 - m, m]})
    use = float(p.probabilities[("S", 1)])
    assert measure.use_probability(p, ("S", 1)) == pytest.approx(use, rel=1e-14, abs=0)
    assert measure.covering_time(p, ("S", 1)) == pytest.approx(1 / use, rel=1e-13)


def test_covering_time_at_the_limit_of_its_size():
    """The productions of one rule of fourteen, equally likely: `14·(1 + 1/2 + … + 1/14)` draws (coupons)."""
    p = G("S -> " + " | ".join(f'"t{i}"' for i in range(14))).price()
    true = float(14 * sum(F(1, k) for k in range(1, 15)))
    assert measure.covering_time(p, [("S", i) for i in range(14)]) == pytest.approx(true, rel=1e-11)


# -- diversity and the orders near one --------------------------------------------------------------------------


def test_diversity_past_the_doubles():
    """`2^2000` equally likely derivations."""
    p = G("S -> " + " ".join(["A"] * 2000) + '\nA -> "a" | "b"').price()
    log = 2000 * math.log(2)
    assert measure.entropy(p) == pytest.approx(log, rel=1e-12)
    with pytest.raises(Unrepresentable, match="entropy"):
        measure.diversity(p)
    for k in (0, 2, math.inf):
        assert measure.log_renyi_diversity(p, k) == pytest.approx(log, rel=1e-12)
        with pytest.raises(Unrepresentable, match="log_renyi_diversity"):
            measure.renyi_diversity(p, k)


@pytest.mark.parametrize("d", [1e-3, 1e-7, 1e-9, 1e-11, 1e-13, -1e-9])
def test_orders_near_one(d):
    """One-node derivations: `ln Σ P^k/(1 − k)` and `ln Σ P^k Q^{1−k}/(k − 1)` in fifty digits."""
    p = G('S -> "a" | "b" | "c"').price(shares={"S": [0.5, 1.0, 1.5]})
    q = p.with_shares({"S": [1.2, 0.8, 1.0]})
    k = 1.0 + d
    with localcontext() as ctx:
        ctx.prec = 50
        P, Q = ([Decimal(float(v)) for v in r.probabilities.array] for r in (p, q))
        P, Q = [v / sum(P) for v in P], [v / sum(Q) for v in Q]
        K = Decimal(k)
        entropy = float(sum((K * v.ln()).exp() for v in P).ln() / (1 - K))
        divergence = float(sum((K * v.ln() + (1 - K) * w.ln()).exp() for v, w in zip(P, Q)).ln() / (K - 1))
    assert measure.renyi_row_entropy(p, k)["S"] == pytest.approx(entropy, rel=1e-12)
    assert measure.renyi_diversity(p, k) == pytest.approx(math.exp(entropy), rel=1e-12)
    assert measure.renyi_divergence(p, q, k) == pytest.approx(divergence, rel=1e-12)


# -- the normal bound -------------------------------------------------------------------------------------------


@pytest.mark.parametrize("value", [0.1, 0.123, 0.7, 1.0, 3.3, 1e-150, 1e9])
def test_a_constant_statistic_has_no_normal_bound(value):
    with pytest.raises(Refused, match="variance"):
        measure.normal_bound(G(WORDS).price(), [value] * 7)


def test_a_statistic_constant_on_the_derivations_has_no_normal_bound():
    """`A → a B | b C`: `0.1 + 0.2` on one way and `0.2 + 0.1` on the other, and `0.7` below a cycle's every turn."""
    p = G('S -> A S | A\nA -> "a" B | "b" C\nB -> "x"\nC -> "y"').price()
    with pytest.raises(Refused, match="variance"):
        measure.normal_bound(p, [0.3, 0.3, 0.1, 0.2, 0.2, 0.1], start="A")
    assert measure.normal_bound(p, [0.3, 0.3, 0.1, 0.2, 0.2, 0.1]).variance > 0  # the number of turns varies


@pytest.mark.parametrize("unit", [1e-200, 1e-9, 1.0, 1e60])
def test_the_normal_bound_is_the_same_in_every_unit(unit):
    """`f = ±unit` at one half each: `𝔼(X − φ)⁴ = σ⁴`, so the bound is `21/(4√n)`."""
    b = measure.normal_bound(G('S -> "a" | "b"').price(), [unit, -unit])
    assert b.standardised_fourth_moment == pytest.approx(1.0, rel=1e-12)
    assert b.at(100) == pytest.approx(0.525, rel=1e-12)


@pytest.mark.parametrize("epsilon", [0.3, 1e-3, 1e-6, 1e-8, 1e-10, 1e-12, 1e-100])
def test_corpus_size_is_the_least(epsilon):
    b = measure.normal_bound(G('S -> S S | "a" | "b"').price(shares={"S": [0.6, 1.1, 1.3]}), "size")
    square = F(441, 16) * F(b.standardised_fourth_moment)
    n = b.corpus_size(epsilon)
    assert square <= F(epsilon) ** 2 * n and square > F(epsilon) ** 2 * (n - 1)
    assert b.at(n) <= epsilon < b.at(n - 1)
    assert b.at(np.int64(5)) == b.at(5)


def test_corpus_size_past_the_doubles():
    b = measure.normal_bound(G('S -> "a" | "b"').price(), [1.0, 2.0])
    with pytest.raises(InvalidArgument, match="larger distance"):
        b.corpus_size(1e-200)


# -- chains, fringes, images, spines ----------------------------------------------------------------------------


def test_law_chain_near_a_critical_law():
    """`A → B`, `B → C C | C`, `C → A` with cycle product `x y (2u + v)`, one to within rounding: in fractions it is at
    least one, so the law is not subcritical, and no float radius decides it."""
    x, y, u, v = 0.8225506538413658, 0.9140469270016965, 0.33039206339249017, 0.6692685917107046
    assert 0 <= F(x) * F(y) * (2 * F(u) + F(v)) - 1 < F(1, 10**15)
    g = G('A -> B | "a"\nB -> C C | C | "b"\nC -> A | "c"')
    with pytest.raises((Undecided, Refused)):
        measure.law_chain(g, {"A": [x, 1 - x], "B": [u, v, 1 - u - v], "C": [y, 1 - y]}, 0.0)


def test_law_chain_keeps_its_own_vector():
    g = G('S -> S S | "a"')
    h = np.array([2.0])
    r = measure.law_chain(g, {"S": [0.3, 0.7]}, 0.0, vector=h)
    h[0] = 5.0
    assert r.vector["S"] == 2.0
    with pytest.raises(InvalidArgument, match="missing"):
        measure.law_chain(g, {"S": [0.3, 0.7]}, 0.0, vector={"Q": 1.0})


def test_dearest_chain_without_references():
    p = G('S -> "a" | "b"').price()
    with pytest.raises(InvalidArgument, match="no production of this grammar references a rule"):
        measure.dearest_chain(p)
    assert measure.dearest_chain(p, 1.0).node_tail(1.0)["S"] == pytest.approx(math.exp(-1), rel=1e-12)


def test_bottleneck_upper_sides_hold_in_exact_arithmetic():
    """One rule of one production: the factor is `1` and the bound an equality, which rounding must not turn over."""
    rng = random.Random(5)
    for _ in range(200):
        gamma = [rng.uniform(1e-3, 1e3) for _ in range(3)]
        p = G('S -> A B\nA -> "a"\nB -> "b"').price(charge=np.array(gamma))
        b = measure.bottleneck_bounds(p)
        # N_G = 3, every rule has one production: the bound on S is 3·max γ, on A and B 3·γ
        assert F(float(b.upper["S"])) >= 3 * F(max(gamma)) and F(float(b.upper["A"])) >= 3 * F(gamma[1])
        assert b.upper["S"] == pytest.approx(3 * max(gamma), rel=1e-12)
        assert np.all(b.row_bound.array >= 1.0)


def test_fringe_sums_over_a_set_of_rules():
    p = G('S -> A S | A\nA -> "a" A | "b"').price()
    assert measure.fringe(p, "size", rules=["S", "S"]).total == measure.fringe(p, "size", rules="S").total
    twice = measure.fringe(p, "size", rules=["S", "A", "S"])
    assert twice.rules == ("S", "A")
    assert twice.total == pytest.approx(measure.fringe(p, "size").total, rel=1e-14)


def test_excess_reads_every_state():
    from scfg.structure.automaton import NodeCounter

    p = G('S -> S S | "a" | "b"').price(charge=np.array([1.0, 2.0, 0.5]))
    law = measure.closest_image_law(p, NodeCounter(5), {1: 0.5, 3: 0.5})
    assert law.excess({1: 3.0, 3: 1.0}) == 2.0
    for wrong in ({"typo": 3.0, 1: 0.0, 3: 0.0}, {1: 3.0}, {1: math.nan, 3: 0.0},
                  {1: -0.5, 3: 1.0}):
        with pytest.raises(InvalidArgument):
            law.excess(wrong)


def test_closest_in_interval_at_an_event_nearly_sure():
    """The event fails with probability `ε` far below rounding: bringing `P(A)` down to one half weighs the
    derivations outside it by `1/(2ε)`."""
    from scfg.structure.automaton import NodeCounter

    class OneNode(NodeCounter):
        def accepts(self, state):
            return state == 1

    p = G('S -> A | "a"\nA -> "b"').price(shares={"S": [1e-20, 2.0 - 1e-20]})
    rare = float(p.probabilities[("S", 0)])
    law = measure.closest_in_interval(p, OneNode(3), 0.0, 0.5)
    assert law.target[1] == 0.5 and law.target[2] == 0.5
    assert law.factor[2] == pytest.approx(0.5 / rare, rel=1e-12)


def test_sibling_information_reads_proportions():
    p = G('S -> A A\nA -> "a" | "b"')
    corpus = list(scfg.enumerate(p.price(), count=4))
    weights = [4.0, 1.0, 1.0, 2.0]
    one = measure.sibling_mutual_information(corpus, ("S", 0), 0, 1, weights=weights)
    pairs = [(d.children[0].production.index, d.children[1].production.index) for d in corpus]
    joint = {k: w / 8 for k, w in zip(pairs, weights)}
    left = [sum(v for (a, _), v in joint.items() if a == i) for i in range(2)]
    right = [sum(v for (_, b), v in joint.items() if b == i) for i in range(2)]
    assert one == pytest.approx(sum(v * math.log(v / (left[a] * right[b])) for (a, b), v in joint.items()), rel=1e-12)
    for unit in (1e300, 1e-300):
        scaled = measure.sibling_mutual_information(corpus, ("S", 0), 0, 1, weights=[w * unit for w in weights])
        assert scaled == pytest.approx(one, rel=1e-12)
    with pytest.raises(InvalidArgument):
        measure.sibling_mutual_information(corpus, ("S", 0), 0, 1, weights=[math.inf, 1.0, 1.0, 1.0])


# -- arguments --------------------------------------------------------------------------------------------------


def test_common_slips_are_named():
    g = G('S -> S S | "a"')
    p = g.price()
    with pytest.raises(WrongType, match="law_visits"):
        measure.law_visits(g)
    with pytest.raises(WrongType, match="price it first"):
        measure.entropy(g)
    with pytest.raises(WrongType, match="grammar"):
        measure.max_entropy(p, 8.0)
    with pytest.raises(UnknownName, match="Q"):
        measure.stage_certificate(p, 100.0, start="Q")
    with pytest.raises(UnknownName, match="Q"):
        measure.spine_kernel(p).survival(2, "Q")
    with pytest.raises(InvalidArgument):
        measure.generation_counts(p, math.nan)
    with pytest.raises(WrongType):
        measure.stage_certificate(p, "abc")
    with pytest.raises(WrongType):
        measure.entropy(p, start=0)


def pricing_readings():
    """The measurements that need nothing but a priced grammar."""
    for name in measure.__all__:
        function = getattr(measure, name)
        if inspect.isfunction(function):
            first, *rest = inspect.signature(function).parameters.values()
            if first.name in ("priced", "pricing") and all(p.default is not p.empty or p.kind is p.VAR_KEYWORD for p in rest):
                yield name


@pytest.mark.parametrize("name", list(pricing_readings()))
def test_readings_take_a_record(name):
    """A measurement of a pricing takes a record that carries one: the same reading either way."""
    record = measure.max_entropy(G('S -> S S | "a" | "b"'), 2.0)
    read = getattr(measure, name)
    seed = {"seed": 7} if "seed" in inspect.signature(read).parameters else {}
    assert repr(read(record, **seed)) == repr(read(record.priced, **seed))


@pytest.mark.parametrize("path", sorted((pathlib.Path(measure.__file__).parent).glob("*.py")), ids=lambda p: p.stem)
def test_the_sources_are_plain_text(path):
    assert "***" not in path.read_text(encoding="utf-8")


def test_every_public_name_is_listed_once():
    assert len(set(measure.__all__)) == len(measure.__all__)
    assert not [name for name in measure.__all__ if name.startswith("_") or not hasattr(measure, name)]


# -- probabilities below the smallest double --------------------------------------------------------------------


@pytest.fixture
def dear_choice():
    """`S -> A` at charge `1e200` against `S -> "b"` at `1e-200`, equal shares: `Γ̄(S) = 2/(1e-200 + 1e-200) = 2e-200`
    up to `1e-400`, and `P(S -> A) = 1e-400`, which no double holds, times its charge is half of it."""
    g = G('S -> A | "b"\nA -> "x"')
    return g.price({("S", 0): 1e200, ("S", 1): 1e-200, ("A", 0): 1.0})


def test_a_charge_is_not_lost_with_the_probability_that_carries_it(dear_choice):
    p = dear_choice
    assert float(p.solved_charge["S"]) == pytest.approx(2e-200, rel=1e-12, abs=0)
    assert measure.charge_mean(p)["S"] == pytest.approx(2e-200, rel=1e-12, abs=0)
    assert measure.accumulated(p, p.charge) == pytest.approx(2e-200, rel=1e-12, abs=0)
    assert measure.charge_variance(p)["S"] == pytest.approx(1.0, rel=1e-12)  # 1e-400 · (1e200)²
    assert measure.cumulant(p, 1)["S"] == pytest.approx(2e-200, rel=1e-12, abs=0)
    # `A` is visited 1e-400 times, and each visit carries 1e300: together 1e-100
    assert measure.fringe(p, {"S": 0.0, "A": 1e300}).per_rule["A"] == pytest.approx(1e-100, rel=1e-12, abs=0)
    assert measure.fringe(p, "charge").means["S"] == pytest.approx(2e-200, rel=1e-12, abs=0)


def test_the_spine_of_a_choice_no_double_holds(dear_choice):
    law = measure.stopping_law(dear_choice)
    assert [law.productions[k] for k in (("S", 0), ("S", 1))] == pytest.approx([0.5, 0.5], rel=1e-12)
    assert sum(law.productions.array) == pytest.approx(1.0, rel=1e-12)
    # the spine goes on to `A` with the chance Γ̄(A)/Γ̄(S -> A) · 1/2 = 5e-201
    assert law.productions[("A", 0)] == pytest.approx(5e-201, rel=1e-12, abs=0)
    assert measure.occupation(dear_choice)["A"] == pytest.approx(5e-201, rel=1e-12, abs=0)
    assert measure.mean_depth(dear_choice) == pytest.approx(5e-201, rel=1e-12, abs=0)


@pytest.mark.filterwarnings("error")
def test_a_cross_reading_gives_a_lost_probability_its_share(dear_choice):
    own = measure.cross_read(dear_choice, dear_choice.charge)
    assert np.allclose(own.shares.array, 1.0, rtol=1e-12) and own.agrees
    # at a charge that does not outweigh the probability the share is zero, and the residual is ln 2: `ln n − H = ln 2`
    other = measure.cross_read(dear_choice, [1.0, 1.0, 1.0])
    assert np.allclose(other.shares.array, [0.0, 2.0, 1.0], atol=1e-15)
    assert other.residual["S"] == pytest.approx(math.log(2), rel=1e-12)


def test_a_charge_past_the_largest_double_is_not_inferred(dear_choice):
    with pytest.raises(Unrepresentable, match="past the largest double"):
        measure.infer_charge(dear_choice)


# -- what is read of the strings, near the critical wall ----------------------------------------------------------


def binary(a, b):
    """`(H, KL)` of the two-word laws `(a, 1 − a)` and `(b, 1 − b)`."""
    h = -a * math.log(a) - (1 - a) * math.log(1 - a)
    return h, a * math.log(a / b) + (1 - a) * math.log((1 - a) / (1 - b))


@pytest.mark.parametrize("eps", [1e-1, 1e-3, 1e-5, 1e-7, 1e-9, 1e-12])
def test_the_string_brackets_hold_the_law_of_two_words(eps):
    """`S -> S | "a" | "b"`: whatever the loop's share, the two words are drawn in the proportion of their shares."""
    g = G('S -> S | "a" | "b"')
    p, q = g.price(shares={"S": [3 - eps, eps / 4, 3 * eps / 4]}), g.price(shares={"S": [1.0, 1.0, 1.0]})
    H, KL = binary(0.25, 0.5)
    h = measure.string_entropy(p, 0, size=1)
    assert h.lower <= H <= h.upper
    k = measure.string_divergence(p, q, 0, size=1)
    assert k.lower <= KL <= k.upper
    back = measure.string_divergence(q, p, 0, size=1)
    assert back.lower <= binary(0.5, 0.25)[1] <= back.upper
    if eps > 1e-4:  # away from the wall the ends meet
        assert h.upper - h.lower < 1e-6 and k.upper - k.lower < 1e-5


@pytest.mark.parametrize("eps", [1e-3, 1e-5, 1e-7, 1e-9, 1e-12])
def test_one_word_has_no_entropy(eps):
    p = G('S -> S | "a"').price(shares={"S": [2 - eps, eps]})
    h, k = measure.string_entropy(p, 0, size=1), measure.string_divergence(p, p.grammar.price(), 0, size=1)
    assert h.lower <= 0.0 <= h.upper and k.lower <= 0.0 <= k.upper


def test_equal_string_laws_are_never_proved_different():
    """`S -> S | "a"` spells one word, with probability one at every share vector."""
    g = G('S -> S | "a"')
    q = g.price()
    for eps in (1e-6, 1e-9, 3.58e-12):
        assert measure.same_string_law(g.price(shares={"S": [2 - eps, eps]}), q, 1).same
    with pytest.raises(Undecided, match="cannot certify that the exact masses differ"):
        measure.same_string_law(g.price(shares={"S": [2 - 1e-12, 1e-12]}), q, 1)


def test_equal_posteriors_are_never_proved_different():
    """One share vector at two charges in the ratio three: one law, so one posterior over the parses of `a`."""
    g = G('S -> S | "a"')
    near, nearer = ({"S": [2 - eps, eps]} for eps in (1e-10, 1e-13))
    assert measure.posteriors_agree(g.price([1.0, 1.0], shares=near), g.price([3.0, 3.0], shares=near), ["a"])
    with pytest.raises(Undecided, match="no row is certified to differ"):
        measure.posteriors_agree(g.price([1.0, 1.0], shares=nearer), g.price([3.0, 3.0], shares=nearer), ["a"])
    assert not measure.posteriors_agree(g.price(), g.price(shares={"S": [1.5, 0.5]}), ["a"])


def test_different_string_laws_are_told_apart_by_a_word():
    g = G('S -> S | "a" | "b"')
    p, q = (g.price(shares={"S": [1.0, 1.0 + d, 1.0 - d]}) for d in (0.0, 1e-6))
    found = measure.same_string_law(p, q, 1)
    assert not found.same and found.word == ("a",) and found.masses == pytest.approx((0.5, 0.5 + 5e-7), rel=1e-9)
    assert measure.same_string_law(p, G('S -> "a" | "c"').price(), 1).word == ("b",)  # a word the second cannot spell
    assert measure.same_string_law(p, q, 1, tol=1e-5).same


def test_two_grammars_that_spell_differently_have_no_string_divergence():
    p, q = G('S -> "a" | "b"').price(), G('S -> "a" | "c"').price()
    with pytest.raises(InvalidArgument, match="spell different words"):
        measure.string_divergence(p, q, 0, size=1)


# -- ends that hold the exact value ---------------------------------------------------------------------------------


def chain(rng, length, eps):
    """`S0 -> S1 | "a"`, …: its pricing, and the exact probabilities of its derivations, in decimals."""
    g = G("\n".join(f'S{i} -> S{i + 1} | "a"' for i in range(length)) + f'\nS{length} -> "z"')
    shares = {R: [2 - (e := eps * rng.random()), e] if len(g.rule(R)) == 2 else [1.0] for R in g.rules}
    p = g.price({k: rng.uniform(0.5, 20) for k in g.production_positions}, shares=shares)
    below, rows = Decimal(float(p.charge[(f"S{length}", 0)])), {}
    for i in reversed(range(length)):
        a, b = (Decimal(float(p.shares[(f"S{i}", k)])) for k in (0, 1))
        through, stop = Decimal(float(p.charge[(f"S{i}", 0)])) + below, Decimal(float(p.charge[(f"S{i}", 1)]))
        below = (a + b) / (a / through + b / stop)
        rows[i] = (a * below / through / (a + b), b * below / stop / (a + b))
    masses, reached = [], Decimal(1)
    for i in range(length):
        masses.append(reached * rows[i][1])
        reached *= rows[i][0]
    return p, [*masses, reached]


def test_the_expected_number_of_discoveries_lies_between_its_ends():
    rng = random.Random(1)
    with localcontext() as context:
        context.prec = 60
        for length in (1, 3, 10, 40):
            for exponent in (-15, -12, -9, -6):
                p, masses = chain(rng, length, 10.0**exponent)
                for N in (10, 1000, 100_000):
                    found = measure.discovery_bounds(p, N, 0.5)
                    lower, upper = found.expected
                    exact = sum(1 - (1 - z) ** N for z in masses)
                    assert Decimal(lower) <= exact <= Decimal(upper)
                    left_out = sum(z for z in masses if z * Decimal(found.horizon) < Decimal("1.001"))
                    assert upper - lower <= N * (float(left_out) + 1e-8)  # and no wider than the masses left out


def test_the_ceiling_on_distinct_images_is_rounded_up():
    """One draw at order one: exactly one image, so no ceiling below one."""
    rng = random.Random(1)
    for _ in range(40):
        x = [rng.uniform(0.01, 1) for _ in range(rng.randint(2, 6))]
        g = G('S -> A A | "a" S | "b"\nA -> ' + " | ".join(f'"a{i}"' for i in range(len(x))))
        p = g.price(shares={"S": [1, 0.7, 1.3], "A": [len(x) * y / sum(x) for y in x]})
        assert 1.0 <= measure.distinct_bound(p, 1, 1.0) <= 1.0 + 1e-10


def test_the_pressure_and_the_cross_collision_hold_the_exact_output():
    """`S -> "a" S | "b"`: the pressure at order `β` is `β ln P(S -> a S)`, and two laws agree on a derivation with
    probability `P_b Q_b/(1 − P_a Q_a)`, `P` the exact output of the shares and charges."""
    rng, g = random.Random(5), G('S -> "a" S | "b"')

    def exact(p):
        (m, k), (c, d) = ([Decimal(float(v)) for v in x.array] for x in (p.shares, p.charge))
        # with `y = Γ̄(S)`: `y = (m + k)/(m/(c + y) + k/d)`, a quadratic
        A, B, C = k, m * d + k * c - (m + k) * d, -(m + k) * c * d
        y = (-B + (B * B - 4 * A * C).sqrt()) / (2 * A)
        return m * y / (c + y) / (m + k), k * y / d / (m + k)

    with localcontext() as context:
        context.prec = 60
        for _ in range(20):
            e = 10 ** rng.uniform(-6, 0)
            p, q = (g.price([10 ** rng.uniform(-3, 3) for _ in range(2)], shares={"S": [2 - e, e]}) for _ in range(2))
            (a, b), (c, d) = exact(p), exact(q)
            assert abs(a + b - 1) < Decimal("1e-15")
            lower, upper = measure.component_pressures(p, 0.75)[("S",)]
            assert Decimal(lower) <= Decimal("0.75") * a.ln() <= Decimal(upper)
            lower, upper = measure.cross_collision_bracket(p, q)
            assert Decimal(lower) <= b * d / (1 - a * c) <= Decimal(upper)


def test_infinitely_many_derivations_have_an_infinite_zeroth_sum():
    """`Y_0` is the number of derivations: infinite at `S`, one at `A`, two at `B`."""
    p = G('S -> "a" S | B\nB -> A | "c"\nA -> "x"').price()
    assert [measure.powered_sums(p, 0)[R] for R in "SBA"] == [math.inf, 2.0, 1.0]
    assert measure.powered_sums(p, -1)["S"] == math.inf
    assert measure.powered_sums(p, -1)["B"] == pytest.approx(sum(1 / x for x in (p.probabilities[("B", 0)], p.probabilities[("B", 1)])))
    assert measure.renyi_diversity(p, 0) == math.inf == measure.log_renyi_diversity(p, 0)
    assert measure.renyi_diversity(p, 0, start="B") == pytest.approx(2.0)
    assert measure.distinct_bound(p, 5, 0) == math.inf
    assert measure.distinct_bound(p, 5, 0, start="B") == pytest.approx(2.0)


# -- a uniform node close to the critical wall ------------------------------------------------------------------------


def uniform_share_of_A(eps):
    """`𝔼[N_A/|τ|]` for `S -> S S | A "x" | "a"`, `A -> "b" A | "c"` with rows `(1/2 − eps, 0.2, 0.3 + eps)` and
    `(0.4, 0.6)`: the integral of `𝔼[N_A x^{|τ|}]/x` over `(0, 1)`, whose integrand has a closed form (`S`'s total is
    the smaller root of a quadratic), in decimals, on panels that shrink towards `x = 1` like powers of three."""
    nodes, weights = np.polynomial.legendre.leggauss(40)
    with localcontext() as context:
        context.prec = 50
        fork, a, stop = Decimal("0.5") - Decimal(repr(eps)), Decimal("0.2"), Decimal("0.3") + Decimal(repr(eps))

        def integrand(u):
            x = 1 - u * u
            A = x * Decimal("0.6") / (1 - x * Decimal("0.4"))
            rest = x * (a * A + stop)
            S = 2 * rest / (1 + (1 - 4 * x * fork * rest).sqrt())
            return 2 * u * a * A / (1 - 2 * x * fork * S) / (1 - x * Decimal("0.4"))

        edges = [Decimal(0), *(Decimal(3) ** -k for k in range(40, -1, -1))]
        return float(sum((hi - lo) / 2 * Decimal(float(w)) * integrand((lo + hi) / 2 + (hi - lo) / 2 * Decimal(float(t)))
                         for lo, hi in itertools.pairwise(edges) for t, w in zip(nodes, weights)))


@pytest.mark.parametrize("eps", [1e-1, 1e-3, 1e-5, 1e-6, 1e-8, 3e-9, 1e-10])
def test_a_uniform_node_close_to_critical(eps):
    g = G('S -> S S | A "x" | "a"\nA -> "b" A | "c"')
    p = g.import_probabilities({"S": [0.5 - eps, 0.2, 0.3 + eps], "A": [0.4, 0.6]})
    law = measure.uniform_node_label_law(p)
    assert law["A"] == pytest.approx(uniform_share_of_A(eps), abs=1e-11)
    assert law["S"] + law["A"] == pytest.approx(1.0, abs=1e-11)


# -- arguments and signs ------------------------------------------------------------------------------------------------


def test_an_argument_of_the_wrong_kind_is_named():
    p = G('S -> "a" S | "b"').price()
    doors = {
        "WideningGrid": lambda: measure.stage_certificate(p, 1e5, grid=3),
        "lo: a real number": lambda: measure.closest_in_interval(p, None, "a", 1),
        "component_spans: source": lambda: measure.component_spans(5),
        "occupied_residues: source": lambda: measure.occupied_residues(5, "S"),
        "draws are": lambda: measure.distinct_images(5),
        "rules is a rule name": lambda: measure.fringe(p, "size", rules=3),
        "the statistic is a mapping": lambda: measure.fringe(p, 3),
        "a derivation is": lambda: measure.surprisal(p, 3),
        "Derivation, as sample": lambda: measure.surprisal_shift(p, p, 3),
        "a derivation": lambda: measure.sibling_mutual_information([1, 2], ("S", 0), 0, 1),
        "a corpus": lambda: measure.sibling_mutual_information(5, ("S", 0), 0, 1),
    }
    for message, door in doors.items():
        with pytest.raises(WrongType, match=message):
            door()


def test_an_entropy_of_nothing_is_zero_without_a_sign():
    p = G('S -> A\nA -> "a"').price()
    d = p.sample(1, seed=1)[0]
    readings = [measure.row_entropy(p).array, measure.entropy_ledger(p).array, measure.entropy(p), measure.surprisal(p, d),
                *(measure.renyi_row_entropy(p, k).array for k in (0, 0.5, 2, math.inf)),
                *(measure.log_renyi_diversity(p, k) for k in (0, 0.5, 2, math.inf))]
    for value in readings:
        assert np.all(np.asarray(value) == 0) and not np.any(np.signbit(value))


# -- divergences of laws that nearly agree ------------------------------------------------------------------------


NEAR = 'S -> "a" | "b" | "f" S | "g" S S'  # every production of charge one


def decimal_rows(p):
    """The pricing output of `NEAR` in decimals of 80 digits, from its shares as they are stored: the harmonic mean
    `Γ̄ = 4/Σ m_p/(1 + c_p Γ̄)` iterated to its fixed point, then `P(p) = m_p Γ̄/(4 (1 + c_p Γ̄))`."""
    shares = [Decimal(float(m)) for m in p.shares.array]
    solved = Decimal(1)
    for _ in range(600):
        solved = sum(shares) / sum(m / (1 + c * solved) for m, c in zip(shares, (0, 0, 1, 2)))
    return [m * solved / sum(shares) / (1 + c * solved) for m, c in zip(shares, (0, 0, 1, 2))]


def least_root(a, b, c):
    """The least root of `a z² + b z + c = 0`, `a > 0`."""
    return (-b - (b * b - 4 * a * c).sqrt()) / (2 * a)


@pytest.mark.parametrize("step", [1e-3, 1e-6, 1e-8, 1e-9])
def test_the_divergence_of_two_laws_that_nearly_agree(step):
    """`KL = Σ P ln(P/Q)/(1 − P(f) − 2 P(g))`, about `step²`, and `D_α = ln Z/(α − 1)` with `Z` the least root of
    `Z = w_a + w_b + w_f Z + w_g Z²`, `w = P^α Q^{1−α}`."""
    p = G(NEAR).price()
    r = p.share_transfer(("S", 0), ("S", 1), step)
    with localcontext() as context:
        context.prec = 80
        P, Q = decimal_rows(p), decimal_rows(r)
        kl = sum(x * (x / y).ln() for x, y in zip(P, Q)) / (1 - P[2] - 2 * P[3])
        renyi = {}
        for alpha in (Decimal("0.5"), Decimal(2)):
            w = [(alpha * x.ln() + (1 - alpha) * y.ln()).exp() for x, y in zip(P, Q)]
            renyi[float(alpha)] = float(least_root(w[3], w[2] - 1, w[0] + w[1]).ln() / (alpha - 1))
    rel = 1e-14 / step + 1e-11  # a log-ratio of size `step` keeps this many digits
    assert p.divergence(r) == pytest.approx(float(kl), rel=rel, abs=0)
    for alpha, value in renyi.items():
        assert measure.renyi_divergence(p, r, alpha) == pytest.approx(value, rel=rel, abs=0)


def test_the_divergence_from_a_law_with_a_production_more():
    """`p` prices the grammar without its last production: `KL(P ‖ Q) = Σ P ln(P/Q)`, `Q` giving 1e-9 to that one."""
    q = G('S -> "a" | "b" | "c"').price(shares={"S": [1.5, 1.5 - 3e-9, 3e-9]})
    p = G('S -> "a" | "b"').price()
    with localcontext() as context:
        context.prec = 60
        shares = [Decimal(float(m)) for m in q.shares.array]
        true = -sum((2 * m / sum(shares)).ln() for m in shares[:2]) / 2
    assert p.divergence(q) == pytest.approx(float(true), rel=1e-9, abs=0)


def test_the_row_divergences_of_charges_that_nearly_agree():
    """Two productions of charges `1` and `1 + 1e-9` at equal shares: the pricing row against `(1/2, 1/2)`."""
    p = G('S -> "a" | "b"').price(charge=[1.0, 1.0 + 1e-9])
    with localcontext() as context:
        context.prec = 60
        inverse = [1 / Decimal(float(c)) for c in p.charge.array]
        P = [x / sum(inverse) for x in inverse]
        forward = float(sum(x * (2 * x).ln() for x in P))
        reverse = float(-sum((2 * x).ln() for x in P) / 2)
        second = float((2 * sum(x * x for x in P)).ln())  # the order 2
    both = measure.row_share_divergences(p)
    assert both.forward["S"] == pytest.approx(forward, rel=1e-6, abs=0)
    assert both.reverse["S"] == pytest.approx(reverse, rel=1e-6, abs=0)
    assert measure.row_member_divergence(p, -1, 0)["S"] == pytest.approx(forward, rel=1e-6, abs=0)
    assert measure.row_share_renyi(p, 2)["S"] == pytest.approx(second, rel=1e-6, abs=0)


def test_closest_laws_that_nearly_are_the_base():
    """Moving the mean of a statistic by `δ` costs `δ²/(2 Var)` to the first order: the size of a derivation at the
    expected uses, a fair coin (`Var = 1/4`) at the image law; and two fair coins of covariance `δ` hold
    `8 δ²` nats of each other."""
    p = G(NEAR).price()
    delta = 1e-8 * p.expected_size()
    closest = p.with_expected_size(p.expected_size() + delta)
    true = delta**2 / 2 / float(measure.statistic_variance(p, "size")["S"])
    assert closest.divergence == pytest.approx(true, rel=1e-6, abs=0)

    coin = G('S -> "a" | A\nA -> "b"').price(charge=[2.0, 1.0, 1.0])  # both ways cost 2, so each has chance 1/2
    law = measure.closest_image_law(coin, scfg.structure.NodeCounter(2), {1: 0.5 + 1e-9, 2: 0.5 - 1e-9})
    assert law.divergence == pytest.approx(2e-18, rel=1e-6, abs=0)

    corpus = list(scfg.enumerate(G('S -> A A\nA -> "a" | "b"').price(), count=4))
    same = [d.children[0].production.index == d.children[1].production.index for d in corpus]
    weights = [0.25 + 1e-9 if s else 0.25 - 1e-9 for s in same]
    read = measure.sibling_mutual_information(corpus, ("S", 0), 0, 1, weights=weights)
    assert read == pytest.approx(8e-18, rel=1e-6, abs=0)


# -- charges and statistics near the ends of the double range -----------------------------------------------------


@pytest.mark.parametrize("read, order", [
    (measure.charge_variance, 2), (measure.statistic_variance, 2), (measure.row_variance, 2),
    (lambda p: measure.cumulant(p, 3), 3), (lambda p: measure.cumulant(p, 4), 4),
    (lambda p: measure.cumulant_source(p, 2), 2)])
def test_a_moment_below_the_doubles_is_refused(read, order):
    """A moment of order `k` is of degree `k` in the charge: it is right at `2^-200` and refused where the doubles end."""
    g = G('S -> S S | "a"')
    one = float(read(g.price(charge=[1.0, 1.0]))["S"])
    c = 2.0**-200
    assert read(g.price(charge=[c, c]))["S"] == pytest.approx(one * c**order, rel=1e-13, abs=0)
    c = 1e-200
    with pytest.raises(Unrepresentable, match="smaller unit"):
        read(g.price(charge=[c, c]))


def test_a_moment_that_is_zero_is_no_moment_below_the_doubles():
    """Every derivation of `S -> A`, `A -> "a" | "b"` costs `2e-200`: the variance is zero, and a mean of `1e-310` that
    a rare production gives at an ordinary charge is a number like any other."""
    p = G('S -> A\nA -> "a" | "b"').price(charge=[1e-200] * 3)
    assert measure.charge_variance(p).array.tolist() == [0.0, 0.0]
    q = G('S -> "a" | "b"').price(charge=[1e-155, 1e155])
    mean = measure.statistic_mean(q, [0.0, 1.0])["S"]
    assert mean == pytest.approx(1e-310, rel=1e-9, abs=0)


def tower():
    """`R0 -> R1 R1 | "s0"`, …, `R9 -> R10 R10 | "s9"`, `R10 -> "a" | "b"` at the Diversity charge, whose law is uniform
    on its `N_0` derivations, `N_i = N_{i+1}² + 1`, `N_10 = 2`."""
    text = "\n".join([f'R{i} -> R{i + 1} R{i + 1} | "s{i}"' for i in range(10)] + ['R10 -> "a" | "b"'])
    count = 2
    for _ in range(10):
        count = count * count + 1
    return G(text).price(charge=scfg.DiversityCharge()), count


@pytest.mark.filterwarnings("error")
def test_the_diversity_pricing_of_a_tower():
    """Its charge at `R0` lies below the smallest double; the entropy is `ln N_0`, and the size is steered as ever."""
    p, count = tower()
    assert p.charge[("R0", 0)] == 0.0
    rate = measure.entropy_rate(p)
    assert rate == pytest.approx(math.log(count) / p.charge_mean()["R0"], rel=1e-12)
    assert p.with_expected_size(1000).priced.expected_size() == pytest.approx(1000, rel=1e-9)


def test_the_entropy_rate_reads_the_whole_derivation():
    """`S -> S T | "a"`, `T -> "t1" | "t2"` at the Diversity charge: the rate is over the mean charge of the whole
    derivation, not over the solved charge of `S`, the mean over the piece in its component."""
    p = G('S -> S T | "a"\nT -> "t1" | "t2"').price(charge=scfg.DiversityCharge())
    P, gamma = p.probabilities, p.charge
    visits = 1 / (1 - P[("S", 0)])  # of `S`; `T` is visited once by each `S -> S T`
    mean = visits * (P[("S", 0)] * (gamma[("S", 0)] + sum(P[("T", i)] * gamma[("T", i)] for i in (0, 1)))
                     + P[("S", 1)] * gamma[("S", 1)])
    assert measure.entropy_rate(p) == pytest.approx(p.entropy() / mean, rel=1e-12)
    assert mean != pytest.approx(p.solved_charge["S"], rel=0.1)


# -- the counting function ------------------------------------------------------------------------------------------


def test_the_counting_function_far_past_what_it_lists():
    """`S -> S S | "a"` has `C_k` derivations (Catalan) of `k` splits, each of chance `p^k q^(k+1)`: at most 23,714 of
    them are as likely as 1e-9, and at 1e16 there are 2.4e9, too many to list."""
    p = G('S -> S S | "a"').price()
    split, leaf = (math.log(x) for x in p.probabilities.array)
    for x in (1e7, 1e9, 1e10):
        k = range(int(math.log(x) / -(split + leaf)) + 1)
        assert measure.counting_function(p, x) == sum(
            math.comb(2 * j, j) // (j + 1) for j in k if j * split + (j + 1) * leaf >= -math.log(x))
    assert measure.counting_function(p, 1e9) == 23714
    with pytest.raises(Refused, match="smaller horizon"):
        measure.counting_function(p, 1e16)
    bounds = measure.discovery_bounds(p, 10**9, 0.95)
    assert bounds.counting == 23714 and bounds.lower <= bounds.expected[1] and bounds.expected[0] <= bounds.upper


# -- the greatest entropy at a radius near one ----------------------------------------------------------------------


@pytest.mark.parametrize("r", [0.5, 0.99, 0.9999, 0.999999])
def test_the_greatest_entropy_near_the_critical_radius(r):
    """`S -> S S | "a" | "b" | "c"`: the radius `2a = r` fixes the chance `a` of a split, the three leaves share the
    rest equally, and `H = (−a ln a − (1 − a) ln((1 − a)/3))/(1 − r)`."""
    found = measure.max_entropy_at_radius(G('S -> S S | "a" | "b" | "c"'), r)
    a = r / 2
    true = (-a * math.log(a) - (1 - a) * math.log((1 - a) / 3)) / (1 - r)
    assert found.entropy == pytest.approx(true, rel=1e-8)
