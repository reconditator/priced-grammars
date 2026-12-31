"""G101 -- the natural domain: in log-weights the safe laws are the interior of a convex set (II.53).

Guarantee G101 (quoted):

    "The natural domain: in log-weights the tables with a finite tree total form a convex set whose interior, up to
    a rule potential, is exactly the safe laws and whose remaining points are the strictly positive critical laws;
    every tilt by a tree-additive statistic — the escort, the size tilt, the geometric mixture, the charge tilt — is
    a line that names a safe law until it reaches the boundary, where the law is critical or the total diverges; a
    reading of named laws, the program never moving in log-weights (II.53)."

Guarantee G101: the log-weight tables with a finite tree total form a convex set on which the log tree total is
convex; two tables name one law iff they differ by a rule potential; modulo that gauge the interior is the safe
laws and the rest of the domain the strictly positive critical laws; every tilt is a line that stays safe until
it leaves the domain or reaches its boundary. Lean: the theorems of II.53(a)-(e) and the witnesses W2-W5.

Oracles: closed forms on the witness grammars; the package's own instances (the escort, the size tilt, the
geometric mixture, the maximum-entropy law, the discovery exponent, the pressure, the abscissa) read as lines;
enumerated derivations of the acyclic battery grammar for the slice form.
"""

import math
from fractions import Fraction

import numpy as np
import oracle as O
import pytest
from witnesses import (
    W_II_53_W2,
    W_II_53_W3,
    W_II_53_W4,
    W_II_53_W5,
    W_II_53_e_partition,
    W_II_53_e_rows,
)

import scfg
from scfg import domain as D
from scfg import linear
from scfg.measure import counting_sequence

SMALL = ("right_linear", "branching", "ternary", "mutual", "mutual_linear", "chain", "epsilon")


def _log_rows(p):
    return np.log(p.probabilities.array)


# ------------------------------------------------------------------------------------------- (a) convexity


@pytest.mark.parametrize("seed", range(2))
def test_a_the_domain_and_the_log_total_are_convex_on_samples(grammar, seed):
    """II.53(a): the midpoint of two tables of D_s is in D_s and ln Z there is at most the mean of the ends."""
    g = grammar
    rng = np.random.default_rng(seed)
    p = g.price(shares=O.random_shares(g, rng, 0.5))
    q = g.price(shares=O.random_shares(g, rng, 0.5))
    t1 = _log_rows(p) + rng.normal(0, 0.2, len(g.productions)) - 0.3
    t2 = _log_rows(q) + rng.normal(0, 0.2, len(g.productions)) - 0.3
    z1, z2 = D.log_tree_total(g, t1), D.log_tree_total(g, t2)
    assert np.isfinite(z1) and np.isfinite(z2)
    for lam in (0.25, 0.5, 0.75):
        zm = D.log_tree_total(g, lam * t1 + (1 - lam) * t2)
        assert zm <= lam * z1 + (1 - lam) * z2 + 1e-12


# ----------------------------------------------------------------------------------------------- (b) gauge


@pytest.mark.parametrize("seed", range(2))
def test_b_a_rule_potential_names_the_same_law_and_is_recovered(grammar, seed):
    """II.53(b), gauge: θ + shift(c) has totals e^{c} Z and the same named rows; the potential is recovered."""
    g = grammar
    rng = np.random.default_rng(seed)
    p = g.price(shares=O.random_shares(g, rng, 0.5))
    theta = _log_rows(p) - 0.1
    c = rng.normal(0, 1.0, len(g.rules))
    shifted = theta + D.potential_shift(g, c)
    got = D.gauge_potential(g, theta, shifted)
    assert got is not None and np.max(np.abs(got.array - c)) < 1e-9
    assert D.log_tree_total(g, shifted) == pytest.approx(D.log_tree_total(g, theta) + c[g.start_index], abs=1e-9)
    np.testing.assert_allclose(D.normal_form(g, shifted), D.normal_form(g, theta), atol=1e-9)


def test_b_only_if_a_table_off_the_orbit_names_another_law():
    """II.53(b), the "only if": a perturbation that is no potential changes the named rows."""
    g = scfg.Grammar.from_text('S -> S S | "a" | "b"')
    theta = np.log([0.2, 0.5, 0.3])
    other = theta + np.array([0.0, 0.1, 0.0])
    assert D.gauge_potential(g, theta, other) is None
    assert np.max(np.abs(D.normal_form(g, other) - D.normal_form(g, theta))) > 1e-3


def test_b_the_quotient_has_the_dimension_of_the_share_simplices(grammar):
    """II.53(b), dim: the potentials act freely (c ↦ shift(c) injective), so the quotient has Σ(n_R − 1)."""
    g = grammar
    E = np.zeros((len(g.productions), len(g.rules)))
    for k, c in enumerate(np.eye(len(g.rules))):
        E[:, k] = D.potential_shift(g, c)
    assert np.linalg.matrix_rank(E) == len(g.rules)
    assert D.quotient_dimension(g) == len(g.productions) - len(g.rules) == int(np.sum(g.n - 1))


# ---------------------------------------------------------------------------------- (c) interior and boundary


@pytest.mark.parametrize("seed", range(2))
def test_c_interior_a_safe_law_is_named_by_its_own_log(grammar, seed):
    """II.53(c), interior: ln Q of a safe law is interior, Z ≡ 1, the named rows are Q; the chart prices it."""
    g = grammar
    p = g.price(shares=O.random_shares(g, np.random.default_rng(seed), 0.5))
    point = D.classify(g, _log_rows(p))
    assert point.kind == "interior" and point.proper and point.conditioned is False
    assert point.log_total == pytest.approx(0.0, abs=1e-10)
    np.testing.assert_allclose(point.rows.array, p.probabilities.array, rtol=1e-9, atol=1e-14)
    back = D.slice_tilt(p, "size", 0.0)  # the table ln P read through the chart at the same charge
    np.testing.assert_allclose(back.probabilities.array, p.probabilities.array, rtol=1e-8, atol=1e-14)
    np.testing.assert_allclose(back.shares.array, p.shares.array, rtol=1e-8)


def test_c_boundary_a_critical_rational_law_is_on_the_boundary_with_total_one():
    """II.53(c), boundary: a strictly positive critical law Q is named by ln Q outside the interior, Z ≡ 1."""
    g = scfg.Grammar.from_text('S -> S S S | "a" | "b"')
    Q = [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]  # mean 3·1/3 = 1
    point = D.classify(g, rows=Q)
    assert point.kind == "boundary" and point.log_total == 0.0
    np.testing.assert_allclose(point.rows.array, [1 / 3] * 3)
    assert D.classify(g, np.log([1 / 3] * 3)).kind == "undecided"  # the floats alone cannot place it


def test_c_boundary_no_linear_domain_holds_its_boundary():
    """II.53(c), boundary (iii): on a linear grammar every end of a line diverges (D_s is open), certified."""
    g = scfg.Grammar.from_text('A -> "a" B | "x"\nB -> "b" A | "y"')
    p = g.price()
    for v in (np.ones(len(g.productions)), np.array([1.0, -0.5, 2.0, 0.0])):
        end = D.line_exit(g, _log_rows(p), v).upper
        assert end.kind == "diverges" and end.certified


def test_c_super_a_supercritical_table_names_the_conditioned_law():
    """II.53(c), super: log P of a supercritical P has total q_s < 1 and names P conditioned on finishing."""
    from scfg import finishing

    g = scfg.Grammar.from_text('S -> S S S | "a" | "b"')
    P = np.array([0.5, 0.2, 0.3])  # mean 1.5
    point = D.classify(g, np.log(P))
    q = finishing.finishing_probabilities(g, P)
    assert point.conditioned is True and point.total == pytest.approx(q[0], rel=1e-10) and q[0] < 1
    e = finishing.failure_probabilities(g, P)
    np.testing.assert_allclose(point.rows.array, finishing.conditioned_law(g, P, e), rtol=1e-9)
    assert not np.allclose(point.rows.array, P)


def test_c_face_a_closed_share_vector_is_the_limit_at_minus_infinity():
    """II.53(c), face: θ_t = ln P on the used productions, t on the masked ones: interior for t → −∞, its
    named rows tend to P; the table with −∞ there is classified on the support skeleton."""
    g = scfg.Grammar.from_text('S -> S S | "a" | "b"')
    p = g.price(shares={"S": [0.6, 0.9, 1.5]})
    masked = p.mask(("S", 2)).priced
    P_kept = masked.probabilities.array
    for t in (-10.0, -25.0):
        theta = np.r_[np.log(P_kept), t]
        point = D.classify(g, theta)
        assert point.kind == "interior"
        np.testing.assert_allclose(point.rows.array[:2], P_kept, atol=10 * math.exp(t))
    face = D.classify(g, np.r_[np.log(P_kept), -np.inf])
    assert face.face and face.kind == "interior" and face.log_total == pytest.approx(0.0, abs=1e-12)
    np.testing.assert_allclose(face.rows.array, P_kept, rtol=1e-10)


# ------------------------------------------------------------------------------------------------- (d) lines


@pytest.mark.parametrize("name", SMALL)
def test_d_line_interior_on_the_interval_and_not_beyond(name):
    """II.53(d), line: inside the certified interval every table is interior and names a safe law; just
    beyond an end the table is not interior."""
    import grammars

    g = getattr(grammars, name)()
    rng = np.random.default_rng(5)
    p = g.price(shares=O.random_shares(g, rng, 0.5))
    v = rng.normal(0, 1, len(g.productions))
    line = D.line_exit(g, _log_rows(p), v)
    lo, hi = line.certified_interval
    for t in np.linspace(max(lo, -50), min(hi, 50), 5)[1:-1]:
        assert D.classify(g, line.table(t)).kind == "interior"
    for end in (line.lower, line.upper):
        assert end.kind in ("none", "diverges", "critical")
        if end.bracket is not None:
            beyond = end.t + end.side * 1e-3 * max(1.0, abs(end.t))
            assert D.classify(g, line.table(beyond)).kind in ("outside", "undecided")


def test_d_slice_the_tilt_is_the_named_law_of_the_slice_table():
    """II.53(d), slice: exp⟨λ, f(τ)⟩P(τ)/Σ is the law the chart installs at the table ln P + Σ λ_i f_i
    (every derivation of the acyclic battery grammar, two statistics)."""
    import grammars

    g = grammars.acyclic()
    p = g.price(shares=O.random_shares(g, np.random.default_rng(3), 0.5))
    rng = np.random.default_rng(4)
    f1, f2 = rng.normal(0, 1, len(g.productions)), rng.normal(0, 1, len(g.productions))
    lam = [0.7, -1.3]
    tilted = D.slice_tilt(p, [f1, f2], lam)
    ders = scfg.enumerate(g, first=0, count=7)
    stat = lambda d, f: sum(f[g.production_positions[n.production.key]] for n in d.nodes())  # noqa: E731
    weights = np.array([math.exp(lam[0] * stat(d, f1) + lam[1] * stat(d, f2)) * scfg.measure.derivation_probability(p, d)
                        for d in ders])
    got = np.array([scfg.measure.derivation_probability(tilted, d) for d in ders])
    np.testing.assert_allclose(got, weights / weights.sum(), rtol=1e-9)


def test_d_slice_refuses_beyond_the_interval():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    p = g.price()
    line = D.slice_line(p, "size")
    with pytest.raises(scfg.Refused):
        D.slice_tilt(p, "size", line.exit().upper.t + 0.01)


@pytest.mark.parametrize("name", SMALL)
def test_d_escort_line_leaves_at_the_discovery_exponent(name):
    """II.53(d), escort: Y_β(s) is the tree total at β ln P; the line's lower end is β*."""
    import grammars

    g = getattr(grammars, name)()
    p = g.price()
    line = D.as_line("escort", p)
    end = line.end(-1)
    assert end is not None and end.lo <= counting_sequence.discovery_exponent(p) + 1e-8 and counting_sequence.discovery_exponent(p) - 1e-8 <= end.hi
    beta = end.hi + 0.25
    assert D.log_tree_total(g, line.table(beta)) == pytest.approx(
        math.log(scfg.measure.powered_sums(p, beta).array[g.start_index]), rel=1e-9, abs=1e-12)
    np.testing.assert_allclose(np.exp(D.normal_form(g, line.table(beta))),
                               scfg.escort(p, beta).probabilities.array, rtol=1e-7, atol=1e-14)


def test_d_escort_on_finitely_many_derivations_every_order_is_interior():
    import grammars

    g = grammars.acyclic()
    p = g.price()
    line = D.as_line("escort", p)
    assert line.end(-1) is None and line.end(1) is None
    assert D.classify(g, line.table(-2.0)).kind == "interior"


@pytest.mark.parametrize("name", SMALL)
def test_d_size_line_leaves_at_the_radius_of_convergence(name):
    """II.53(d), size: the size tilt at x is the named law at ln P + (ln x)·𝟙; the exit is x_P."""
    import grammars

    g = getattr(grammars, name)()
    p = g.price()
    line = D.as_line("size_tilt", p)
    end = line.end(1)
    x_P = math.exp(-counting_sequence.pressure(p, 1.0))
    assert end.lo * (1 - 1e-8) <= x_P <= end.hi * (1 + 1e-8)
    x = 0.5 * (1 + end.lo)
    np.testing.assert_allclose(np.exp(D.normal_form(g, line.table(x))),
                               scfg.size_tilt(p, x).probabilities.array, rtol=1e-7, atol=1e-14)


@pytest.mark.parametrize("name", SMALL)
def test_d_mixture_line_holds_the_unit_segment(name):
    """II.53(d), mixture: [0, 1] lies in the interior; the named law at α is the geometric mixture."""
    import grammars

    g = getattr(grammars, name)()
    rng = np.random.default_rng(9)
    p = g.price(shares=O.random_shares(g, rng, 0.5))
    q = g.price(shares=O.random_shares(g, rng, 0.5))
    line = D.as_line("geometric_mix", p, q)
    lo, hi = line.exit().certified_interval
    assert lo < 0 and hi > 1
    for alpha in (0.3, 0.8):
        np.testing.assert_allclose(np.exp(D.normal_form(g, line.table(alpha))),
                                   scfg.geometric_mix(p, q, alpha).probabilities.array, rtol=1e-7, atol=1e-14)


@pytest.mark.parametrize("name", SMALL)
def test_d_maximum_entropy_line_leaves_at_the_abscissa(name):
    """II.53(d), maximum entropy: the law of greatest entropy at θ is the named law at −θγ; the exit is θ_γ."""
    import grammars

    g = getattr(grammars, name)()
    line = D.as_line("max_entropy", g)
    law = scfg.measure.max_entropy(g, 1.5 * g.price().solved_charge.array[g.start_index])
    end = line.end(-1)
    assert end.lo - 1e-8 <= law.abscissa <= end.hi + 1e-8
    np.testing.assert_allclose(np.exp(D.normal_form(g, line.table(law.theta))), law.priced.probabilities.array,
                               rtol=1e-7, atol=1e-14)


# ------------------------------------------------------------------------------------------------ witnesses


def test_e_rows_safe_laws_are_not_convex_row_wise():
    """II.53(e), rows: two safe row tables of radius 0.9 whose row midpoint has radius 1.5."""
    W = W_II_53_e_rows
    g = W.grammar()
    radius = lambda rows: linear.spectral_radius(linear.mean_matrix(g, np.array([float(r) for r in rows])))  # noqa: E731
    for a, b in (W.FIRST, W.SECOND):
        assert radius(W.rows(a, b)) == pytest.approx(0.9, abs=1e-12)
        assert D.classify(g, rows=W.rows(a, b)).kind == "interior"
    first, second = W.rows(*W.FIRST), W.rows(*W.SECOND)
    assert [(x + y) / 2 for x, y in zip(first, second)] == W.rows(*W.MIDPOINT)
    assert radius(W.rows(*W.MIDPOINT)) == pytest.approx(1.5, abs=1e-12)
    mid = D.classify(g, rows=W.rows(*W.MIDPOINT))
    assert mid.conditioned is True  # not safe: supercritical, it names its conditioned law
    # in log-weights the midpoint of the two safe tables stays inside (II.53(a))
    t1 = np.log([float(x) for x in first])
    t2 = np.log([float(x) for x in second])
    assert D.classify(g, (t1 + t2) / 2).kind == "interior"


def test_e_partition_a_segment_point_is_partition_normalised():
    """II.53(e), partition: ½ ln P + ½ ln Q names the stay output 2/5; row-wise readings give 1/2; and the
    arithmetic mixture of the two derivation laws is named by no table (not geometric in the stays)."""
    W = W_II_53_e_partition
    g = W.grammar()
    theta = 0.5 * W.log_rows(W.P_STAY) + 0.5 * W.log_rows(W.Q_STAY)
    point = D.classify(g, theta)
    assert point.kind == "interior"
    np.testing.assert_allclose(np.exp(theta), [2 / 5, 2 / 5], rtol=1e-12)
    assert point.total == pytest.approx(2 / 3, rel=1e-12)
    assert point.rows.array[0] == pytest.approx(2 / 5, rel=1e-12)
    assert pytest.approx(1 / 2) == 0.5 * W.P_STAY + 0.5 * W.Q_STAY
    assert math.exp(theta[0]) / np.exp(theta).sum() == pytest.approx(1 / 2)
    mixture = [0.5 * (W.P_STAY ** k * (1 - W.P_STAY)) + 0.5 * (W.Q_STAY ** k * (1 - W.Q_STAY)) for k in range(3)]
    assert mixture[1] ** 2 < mixture[0] * mixture[2] - 1e-6  # every named law has P(1)² = P(0)P(2)


def test_W2_the_boundary_inside_the_domain():
    """W2: interior below x = 2/√3, outside above; at the exit point Z = √3, the named branching output 1/2, critical."""
    W = W_II_53_W2
    g = W.grammar()
    assert D.classify(g, W.table(1.0)).kind == "interior"
    for x in (0.5, 1.1, W.END * (1 - 1e-6)):
        point = D.classify(g, W.table(x))
        assert point.kind == "interior" and point.total == pytest.approx(W.total(x), rel=1e-9)
    assert D.classify(g, W.table(W.END * (1 + 1e-6))).kind == "outside"
    line = D.as_line("size_tilt", g.import_probabilities({"S": list(W.ROWS)}))
    end = line.end(1)
    assert end.lo <= W.END <= end.hi and line.exit().upper.kind == "critical"
    end_point = D.classify(g, W.table(W.END), rows=[Fraction(1, 2), Fraction(1, 2)])  # the exit point lies in the gauge orbit of (1/2, 1/2)
    assert end_point.kind == "boundary"
    assert end_point.total == pytest.approx(math.sqrt(3), rel=1e-12)
    np.testing.assert_allclose(end_point.rows.array, [0.5, 0.5])
    assert linear.spectral_radius(linear.mean_matrix(g, end_point.rows.array)) == pytest.approx(1.0)


def test_W3_the_boundary_outside_the_domain():
    """W3: Z = e^{θ_e}/(1 − e^{θ_stay}) on θ_stay < 0, infinite beyond; D_s is open (every end diverges)."""
    W = W_II_53_W3
    g = W.grammar()
    rng = np.random.default_rng(0)
    for _ in range(5):
        th = np.array([-rng.uniform(0.01, 3), rng.normal()])
        assert D.log_tree_total(g, th) == pytest.approx(math.log(W.total(*th)), rel=1e-12, abs=1e-12)
    assert D.classify(g, [0.01, 0.0]).kind == "outside"
    end = D.line_exit(g, [-0.5, 0.2], [1.0, 0.0]).upper
    assert end.bracket.lo <= 0.5 <= end.bracket.hi
    assert end.kind == "diverges" and end.certified


@pytest.mark.parametrize("t", [-1.5, 0.0, 0.7, 3.0])
def test_W4_a_whole_line_on_the_boundary(t):
    """W4: every point of the gauge line through the critical (1/2, 1/2) differs from ln Q by c ≡ t, lies on the
    boundary, has total e^t and names (1/2, 1/2); the line through it meets no interior point."""
    W = W_II_53_W4
    g = W.grammar()
    assert D.classify(g, rows=W.ROWS).kind == "boundary"
    c = D.gauge_potential(g, np.log([0.5, 0.5]), W.table(t))
    assert c is not None and c.array[0] == pytest.approx(t, abs=1e-12)
    point = D.classify(g, W.table(t), rows=W.ROWS)
    assert point.kind == "boundary"
    assert point.total == pytest.approx(math.exp(t), rel=1e-12)
    np.testing.assert_allclose(point.rows.array, [0.5, 0.5])
    with pytest.raises(scfg.Refused):
        D.line_exit(g, W.table(t), W.DIRECTION)


def test_W5_a_supercritical_table_inside_the_domain():
    """W5: ln P at (3/5, 2/5), radius 6/5, is interior with total 2/3 and names (2/5, 3/5), not P."""
    W = W_II_53_W5
    g = W.grammar()
    P = np.array([float(x) for x in W.ROWS])
    assert linear.spectral_radius(linear.mean_matrix(g, P)) == pytest.approx(6 / 5)
    for point in (D.classify(g, np.log(P)), D.classify(g, rows=W.ROWS)):
        assert point.kind == "interior" and point.conditioned is True
        assert point.total == pytest.approx(2 / 3, rel=1e-12)
        np.testing.assert_allclose(point.rows.array, [2 / 5, 3 / 5], rtol=1e-12)
