"""The one engine for systems (`scfg.systems`): least solutions, the resolvent solves, and the shared readers.

Each shared piece is checked against an independent oracle written here (a plain iteration, a closed
form, a dense numpy solve), so the copies it replaced are shown reproduced, not assumed.
"""

import itertools
import math

import numpy as np
import pytest
import scipy.sparse as sp
from measure_oracle import HARD, wild_shares

import scfg
from grammars import BATTERY, branching, ternary
from scfg import Grammar, InvalidArgument, Ref, Undecided, WrongType, chart, counting, flat, measure, systems
from scfg.derivation import assemble
from scfg.sample import whole_number
from scfg.structure.mask import kept_probabilities


def plain_least_solution(g, a, sweeps=200_000):
    """The iteration from zero, `x ← F(x)`, which increases to the least solution (the oracle)."""
    x = np.zeros(len(g.rules))
    for _ in range(sweeps):
        new = np.bincount(g.prod_rule, a * np.prod(x[None, :] ** g.C, axis=1), minlength=len(g.rules))
        if np.all(np.abs(new - x) <= 1e-16 * np.maximum(new, 1e-300)):
            return new
        x = new
    return x


@pytest.mark.parametrize("make", BATTERY)
def test_least_solution_is_the_iteration_from_zero(make):
    """At the pricing output, its square, and the law with a production of each rule set to zero."""
    g = make()
    P = g.price().probabilities.array
    rng = np.random.default_rng(0)
    Q = P.copy()
    for r in range(len(g.rules)):
        prods = np.flatnonzero(g.prod_rule == r)
        if len(prods) > 1:
            Q[rng.choice(prods)] = 0.0
    for a in (P, P**2, Q):
        with np.errstate(divide="ignore"):
            x = systems.least_solution(g, np.log(a))
        oracle = plain_least_solution(g, a)
        np.testing.assert_allclose(x, oracle, rtol=1e-12, atol=1e-300)
    np.testing.assert_allclose(kept_probabilities(g, Q), plain_least_solution(g, Q), rtol=1e-12)


def test_zero_coefficients_give_zero_rules_and_infinite_sums_are_flagged():
    g = Grammar.from_text('S -> A | "s"\nA -> A A | "a"')
    L = systems.log_least_solution(g, np.zeros(4))  # A = A² + 1 has no real root: every sum diverges
    assert np.all(np.inf == L)
    with np.errstate(divide="ignore"):
        L = systems.log_least_solution(g, np.log([1.0, 0.5, 0.5, 0.0]))  # A never finishes
    assert L[g.rule_index("A")] == -np.inf and L[0] == pytest.approx(np.log(0.5))
    with pytest.raises(InvalidArgument):
        systems.log_least_solution(g, np.array([np.nan, 0.0, 0.0, 0.0]))


def test_counting_series_and_the_critical_reading():
    """C = x(1 + C²): least root (1 − √(1 − 4x²))/(2x) below 1/2; at 1/2 the system is critical."""
    g = branching()
    for x in (0.1, 0.3, 0.49, 0.4999, 0.499999):
        C = counting.least_fixed_point(g, np.full(2, x))[0]
        assert pytest.approx((1 - np.sqrt(1 - 4 * x * x)) / (2 * x), rel=1e-9) == C
    # exactly critical: no float vector certifies either side (every verdict rests on a certificate checked under
    # outward rounding)
    with pytest.raises(Undecided):
        counting.least_fixed_point(g, np.full(2, 0.5))
    assert counting.least_fixed_point(g, np.full(2, 0.5 * (1 + 1e-9))) is None  # certified: past convergence
    finite = [counting.least_fixed_point(g, np.full(2, x)) is not None for x in np.linspace(0.4999, 0.5, 501)[:-1]]
    assert finite == sorted(finite, reverse=True)  # the verdict is monotone: bisection can trust it
    assert flat.singular_point(g) == pytest.approx(0.5, rel=1e-9)
    assert flat.singular_point(ternary()) == pytest.approx(1 / 3, rel=1e-9)  # C = x(2 + C³): C = 1 at 1/3


def test_complement_form_keeps_the_digits_near_one():
    """Why `chart.failure_probabilities` is not read from the engine: `S → S S | a` at `P(SS) = 1/2 + ε`
    has `e = 1 − q = 2ε/(1/2 + ε)`. The engine keeps `ln q` to 1e-14, so `e = −expm1(ln q)` loses
    its digits as `e → 0`; the complement form keeps them."""
    g = branching()
    for eps in (1e-6, 1e-8):
        p = 0.5 + eps
        Q = np.array([p, 1 - p])
        exact = (2 * p - 1) / p
        complement = chart.failure_probabilities(g, Q)[0]
        assert abs(complement - exact) <= 1e-7 * exact
        try:
            plain = -np.expm1(systems.log_least_solution(g, np.log(Q))[0])
        except Undecided:  # 1 − ρ = 2ε: at ε = 1e-8 no supersolution checks in floats
            assert eps < 1e-7
            continue
        assert abs(plain - exact) > 1e-5 * exact  # the plain form is off in the 5th digit or worse


@pytest.mark.parametrize("make", BATTERY)
def test_resolvent_solves_match_numpy_dense_and_sparse(make):
    g = make()
    P = g.price().probabilities.array
    M = systems.mean_matrix(g, P)
    b = np.arange(1.0, len(g.rules) + 1)
    dense = np.linalg.solve(np.eye(len(M)) - M, b)
    np.testing.assert_allclose(systems.resolvent_solve(M, b), dense, rtol=1e-13)
    np.testing.assert_allclose(systems.resolvent_solve(sp.csr_matrix(M), b), dense, rtol=1e-12)
    np.testing.assert_allclose(systems.resolvent_solve(M, b, transpose=True),
                               np.linalg.solve(np.eye(len(M)) - M.T, b), rtol=1e-13)
    v = systems.visitation(g, P, g.start_index)
    assert v @ np.ones(len(v)) == pytest.approx(systems.expected_size(M)[g.start_index], rel=1e-12)


@pytest.mark.parametrize("make", BATTERY)
def test_assemble_inverts_the_preorder(make):
    p = make().price()
    for d in p.sample(20, seed=4):
        preorder = [p.grammar.production_positions[n.production.key] for n in d.nodes()]
        assert assemble(p.grammar.productions, preorder) == d


def test_per_rule_and_whole_number_readers():
    g = Grammar.from_text('S -> S T | "s"\nT -> "t"')
    assert chart.per_rule(g, {"S": 2.0, "T": 3.0}, "targets").tolist() == [2.0, 3.0]
    assert chart.per_rule(g, g.rule_map(np.array([1.0, 4.0])), "targets").tolist() == [1.0, 4.0]
    with pytest.raises(InvalidArgument, match="targets: give a value for every rule"):
        chart.per_rule(g, {"S": 2.0}, "targets")
    with pytest.raises(InvalidArgument, match="positive and finite"):
        chart.per_rule(g, [1.0, -1.0], "targets")
    assert whole_number(3, "n") == 3
    with pytest.raises(WrongType):
        whole_number(True, "n")
    with pytest.raises(InvalidArgument, match="at least 1"):
        whole_number(0, "a draw count", least=1)


# -- scale: the linear half by components, the M-matrix test, the pieces -------------------


def _random_block_triangular(rng, sizes, density=0.4):
    """A nonnegative matrix block lower triangular in the given block sizes, with ρ < 1."""
    n = sum(sizes)
    M = rng.uniform(0, 1, (n, n)) * (rng.uniform(0, 1, (n, n)) < density)
    edges = np.cumsum([0] + list(sizes))
    for a, z in itertools.pairwise(edges):
        M[a:z, z:] = 0.0  # nothing above a block is referenced
    M /= 1.5 * max(1.0, np.max(np.abs(np.linalg.eigvals(M))))
    parts = [np.arange(a, z) for a, z in itertools.pairwise(edges)]
    return M, parts


@pytest.mark.parametrize("seed", range(6))
def test_block_solves_and_radius_match_the_whole_matrix(seed):
    rng = np.random.default_rng(seed)
    M, parts = _random_block_triangular(rng, rng.integers(1, 6, size=12))
    b = rng.uniform(0, 1, len(M))
    whole = np.linalg.solve(np.eye(len(M)) - M, b)
    np.testing.assert_allclose(systems.resolvent_solve(sp.csr_matrix(M), b, parts=parts), whole, rtol=1e-12)
    np.testing.assert_allclose(systems.resolvent_solve(sp.csr_matrix(M), b, transpose=True, parts=parts),
                               np.linalg.solve(np.eye(len(M)) - M.T, b), rtol=1e-12)
    B = np.column_stack([b, 2 * b])
    np.testing.assert_allclose(systems.resolvent_solve(sp.csr_matrix(M), B, parts=parts),
                               np.linalg.solve(np.eye(len(M)) - M, B), rtol=1e-12)
    rho = float(np.max(np.abs(np.linalg.eigvals(M))))
    assert systems.spectral_radius(sp.csr_matrix(M), parts) == pytest.approx(rho, rel=1e-10)


@pytest.mark.parametrize("seed", range(20))
def test_below_one_is_the_spectral_test(seed):
    """`I − B` is a nonsingular M-matrix exactly when `ρ(B) < 1`: one solve decides it."""
    rng = np.random.default_rng(seed)
    B = rng.uniform(0, 1, (6, 6)) * (rng.uniform(0, 1, (6, 6)) < 0.5)
    rho = float(np.max(np.abs(np.linalg.eigvals(B))))
    for scale in (0.5 * rho, 0.99 * rho, 1.01 * rho, 2 * rho):
        if scale > 0:
            assert systems.below_one(B, scale) == (rho < scale)
            assert systems.below_one(sp.csr_matrix(B), scale) == (rho < scale)


def test_pieces_slice_every_reference_once():
    for make in BATTERY:
        g = make()
        rows = np.concatenate([p.prods for p in systems.pieces(g)])
        assert sorted(rows.tolist()) == list(range(len(g.productions)))
        for piece in systems.pieces(g):
            full = g.C_sparse[piece.prods].toarray().astype(float)
            np.testing.assert_array_equal(full[:, piece.rules], piece.inside.toarray())
            outside = full.copy()
            outside[:, piece.rules] = 0.0
            np.testing.assert_array_equal(outside, piece.outside.toarray())
        assert systems.pieces(g) is systems.pieces(g)  # kept with the grammar


@pytest.mark.parametrize("make", BATTERY)
def test_cheapest_by_components_is_value_iteration(make):
    g = make()
    gamma = np.random.default_rng(1).uniform(0.1, 2.0, len(g.productions))
    x = np.full(len(g.rules), np.inf)
    C = g.C.astype(float)
    for _ in range(len(g.rules) + 2):  # the whole-grammar value iteration from ∞ (the oracle)
        through = gamma + C @ np.where(np.isinf(x), 0.0, x)
        through[(C[:, np.isinf(x)] > 0).any(axis=1)] = np.inf
        new = np.full(len(g.rules), np.inf)
        np.minimum.at(new, g.prod_rule, through)
        x = new
    np.testing.assert_allclose(systems.cheapest(g, gamma), x, rtol=1e-13)


def test_a_long_chain_of_subcritical_components_passes_the_sign_check():
    """Expected size ~1.8^60 ≈ 2e15 from the top, past SIZE_LIMIT, yet every component is a single
    acyclic rule (own size 1): the sign check reads each component, so the law imports."""
    rules = {"R0": [["a"]]}
    for k in range(1, 61):
        rules[f"R{k}"] = [[Ref(f"R{k-1}"), Ref(f"R{k-1}")], ["a"]]
    g = Grammar(dict(reversed(list(rules.items()))), start="R60")
    law = np.array([0.9 if p.refs else (1.0 if p.rule == "R0" else 0.1) for p in g.productions])
    p = g.import_probabilities(law)
    assert p.imported.expected_size > systems.SIZE_LIMIT
    np.testing.assert_allclose(p.probabilities.array, law, rtol=1e-9)


# -- fixed point: a monomial past a double is "infinite", never an exception
@pytest.mark.parametrize("trials", [4, pytest.param(40, marks=pytest.mark.slow)])
def test_overflowing_monomial_is_infinite_and_bisecting_callers_return(trials):
    """On a grammar whose powered systems overflow, at wild shares, every bisecting reading returns, and the readings
    agree with one another: the pressure, at every grading, is positive below the discovery exponent and negative
    above it; a Rényi divergence is finite below its order and infinite above."""
    g = scfg.Grammar.from_text(HARD)
    rng = np.random.default_rng(5)
    q = g.price(shares=np.ones(len(g.productions)))
    for _ in range(trials):
        p = g.price(shares=wild_shares(g, rng))
        exponent = measure.discovery_exponent(p)
        assert 0 < exponent < 1 and measure.divergence_criterion(p).bound <= exponent + 1e-9
        beta, near, alpha = rng.uniform(-5, 5), rng.uniform(0, 2), rng.uniform(0, 4)
        grading = np.exp(rng.normal(0, 2, len(g.productions)))
        for order, value in ((beta, measure.pressure(p, beta)), (near, measure.pressure(p, near, grading=grading))):
            assert math.isfinite(value) and (abs(order - exponent) < 1e-6 or (value > 0) == (order < exponent))
        order = measure.divergence_order(p, q)
        assert order > 1 and measure.divergence_order(q, p) > 1
        reading = measure.renyi_divergence(p, q, alpha)
        assert reading >= 0 and (abs(alpha - order) < 1e-6 or math.isfinite(reading) == (alpha < order))
    # coefficients near the range of a double: infinite, no exception
    g2 = scfg.Grammar.from_text('S -> S S | "a"')
    assert np.isinf(systems.log_least_solution(g2, np.array([600.0, 600.0]))[0])


def test_jacobian_pattern_is_the_sparse_product_bit_for_bit():
    """`polycert.JacobianPattern.assemble` (one weighted bincount per Jacobian) gives the arrays of the
    sparse product `agg @ C` it replaces — data, column order and dropped zeros — on every cyclic
    component of the battery and of the C grammar, at random, zero, overflowing and NaN monomials."""
    import pathlib

    from scfg import polycert

    rng = np.random.default_rng(0)
    checked = 0
    real = pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real" / "c.json"
    for g in [make() for make in BATTERY] + [Grammar.load(str(real))]:
        for piece in systems.pieces(g):
            if not piece.cyclic:
                continue
            C, rule_of, size = piece.inside, piece.rule_of, len(piece.rules)
            pattern = polycert.JacobianPattern(C, rule_of, size)
            for trial in range(4):
                with np.errstate(over="ignore"):
                    m = np.exp(rng.normal(0, 30 if trial != 2 else 400, C.shape[0]))
                if trial == 1:
                    m[rng.uniform(size=len(m)) < 0.4] = 0.0
                if trial == 3:
                    m[rng.uniform(size=len(m)) < 0.2] = np.nan
                agg = sp.csr_matrix((m, (rule_of, np.arange(len(m)))), shape=(size, len(m)))
                with np.errstate(all="ignore"):
                    want = (agg @ C).tocsr()
                    got = pattern.assemble(m)
                assert np.array_equal(want.indptr, got.indptr) and np.array_equal(want.indices, got.indices)
                assert np.array_equal(want.data, got.data, equal_nan=True)
                checked += 1
    assert checked > 0


def test_jacobian_pattern_of_a_component_with_no_inner_reference():
    """A component whose kept productions reference nothing inside it: an empty float Jacobian."""
    from scfg import polycert

    C = sp.csr_matrix((3, 2))
    J = polycert.JacobianPattern(C, np.array([0, 1, 1]), 2).assemble(np.array([1.0, 2.0, 3.0]))
    assert J.shape == (2, 2) and J.nnz == 0 and J.dtype == float
