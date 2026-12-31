"""`scfg.measure.maxent` (in log-weight coordinates): the law of greatest entropy under a
whole-grammar radius target (II.37(f)), entering on its support by the chart: the book's illustration at `r = 1/2` and
its tie at `r* = 0.73426…`, the loss of positivity at `r = 0` (II.37(f)-not-positive, certified globally), a strictly
positive maximiser priced on the full grammar, the local certificate, and a competition against random laws of the same
radius, each the named law of a random log-weight table moved onto the target along its size tilt (NARROWER than
"greatest": the certificate at `r > 0` is local, the competitors finitely many)."""

import math

import numpy as np
import pytest
from witnesses import W_II_37_f

import scfg
from scfg import domain, measure, named
from scfg.errors import InvalidArgument
from scfg.systems import log_least_solution


def entropy_of(g, Q, s):
    M = np.zeros((len(g.rules), len(g.rules)))
    C = g.C_sparse.toarray()
    for p, R in enumerate(g.prod_rule):
        M[R] += Q[p] * C[p]
    with np.errstate(divide="ignore", invalid="ignore"):
        h = np.bincount(g.prod_rule, np.where(Q > 0, -Q * np.log(Q), 0.0), minlength=len(g.rules))
    return float(np.linalg.solve(np.eye(len(g.rules)) - M, h)[s]), float(max(abs(np.linalg.eigvals(M))))


def test_illustration_at_one_half():
    """II.37(f)'s illustration: `A: (1/2, 2/5, 1/10)`, `B: (1/2, 0, 1/2)`, entropy `ln 20`; the back-production is
    dropped and the law is priced on the masked grammar."""
    g = W_II_37_f.grammar()
    res = measure.max_entropy_at_radius(g, 0.5)
    assert res.dropped == (("B", 1),)
    assert res.entropy == pytest.approx(math.log(20), abs=1e-8)
    assert res.radius == pytest.approx(0.5, abs=1e-12)
    P = res.priced.probabilities
    assert [P[("A", i)] for i in range(3)] == pytest.approx([0.5, 0.4, 0.1], abs=1e-6)
    assert [P[("B", i)] for i in range(2)] == pytest.approx([0.5, 0.5], abs=1e-9)
    assert len(res.priced.grammar.productions) == 5  # the support skeleton: no zero share


def test_radius_zero_loses_positivity():
    """II.37(f)-not-positive: at `r = 0` the mean matrix is nilpotent and a production of a reachable rule is
    dropped; here the best acyclic support keeps `A → ⟨B⟩ | e`, `B → e` (entropy `ln 2`)."""
    g = W_II_37_f.grammar()
    res = measure.max_entropy_at_radius(g, 0.0)
    assert res.dropped and res.radius == 0.0
    assert res.entropy == pytest.approx(math.log(2), abs=1e-12)
    M = res.priced.mean_matrix()
    assert np.allclose(np.linalg.matrix_power(M, len(M)), 0.0)


def test_strictly_positive_maximiser_is_priced_on_the_full_grammar_at_a_charge():
    """At `r = 0.9` the law found keeps every production; priced at a fixed charge, its output is the law and its
    radius the target."""
    g = W_II_37_f.grammar()
    charge = np.array([1.0, 2.0, 0.5, 1.5, 3.0, 0.7])
    res = measure.max_entropy_at_radius(g, 0.9, charge=charge)
    assert res.dropped == ()
    assert res.priced.grammar is g or len(res.priced.grammar.productions) == 6
    assert np.allclose(res.priced.charge.array, charge)
    assert res.priced.spectral_radius() == pytest.approx(0.9, abs=1e-9)
    H, _ = entropy_of(g, res.priced.probabilities.array, g.start_index)
    assert pytest.approx(res.entropy, rel=1e-9) == H


def _named_law(g, theta):
    """The named law of a log-weight table (I.35): its rows, None outside the domain."""
    try:
        log_Z = log_least_solution(g, theta)
    except Exception:
        return None
    if not np.all(np.isfinite(log_Z)):
        return None
    return np.exp(named.log_named_rows(g, theta, log_Z))


def _competitor(g, theta, radius):
    """The named law of `θ + t·𝟙` at the `t` where its radius is `radius` (bisection), or None."""
    def rho(t):
        Q = _named_law(g, theta + t)
        return 1.0 if Q is None else entropy_of(g, Q, g.start_index)[1]

    lo, hi = -40.0, 10.0
    if not (rho(lo) < radius < rho(hi)):
        return None
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if rho(mid) < radius else (lo, mid)
    return _named_law(g, theta + lo)


@pytest.mark.parametrize("radius", [0.3, 0.6, 0.85])
def test_no_random_law_of_the_same_radius_has_more_entropy(radius):
    """Random log-weight tables moved onto the radius along their size tilt never beat the law found (`branching` and
    the illustration grammar; 15 competitors each). No row is edited: each competitor is a named law."""
    rng = np.random.default_rng([int(radius * 100), 37])
    for g in (W_II_37_f.grammar(), scfg.Grammar.from_text('S -> S S | "a" S | "b"')):
        res = measure.max_entropy_at_radius(g, radius)
        for _ in range(15):
            Q = _competitor(g, rng.normal(0.0, 1.5, len(g.productions)), radius)
            if Q is None:
                continue
            H, rho2 = entropy_of(g, Q, g.start_index)
            assert abs(rho2 - radius) < 1e-9
            assert res.entropy + 1e-9 >= H


def test_local_certificate_and_the_log_weights_name_the_law():
    """At `r = 1/2` and `r = 0.9` the certificate is local and holds: stationary, negative reduced Hessian, nonnegative
    multipliers, reopening the dropped back-production loses entropy; the table `log_weights` names the law."""
    g = W_II_37_f.grammar()
    for r in (0.5, 0.9):
        res = measure.max_entropy_at_radius(g, r)
        c = res.certificate
        assert c.kind == "local" and c.gradient < 1e-6 and c.curvature < 0 and c.multiplier >= 0
        assert c.reopen_gain < 0 if res.dropped else c.reopen_gain == -math.inf
        point = domain.classify(g, res.log_weights)
        assert point.kind == "interior"
        support = res.priced.probabilities.array
        assert np.allclose(np.exp(point.log_rows), support, atol=1e-9)


def test_the_two_laws_tie_near_r_star():
    """II.37(f)'s second illustration: below `r* = 0.73426…` the law with the back-production dropped wins, above it the
    strictly positive one."""
    g = W_II_37_f.grammar()
    assert measure.max_entropy_at_radius(g, 0.7340).dropped == (("B", 1),)
    assert measure.max_entropy_at_radius(g, 0.7345).dropped == ()


def test_radius_zero_is_certified_globally():
    """At `r = 0` the maximum is over the maximal acyclic productive supports, compared exhaustively."""
    res = measure.max_entropy_at_radius(W_II_37_f.grammar(), 0.0)
    assert res.certificate.kind == "global" and res.certificate.supports >= 1


def test_refusals():
    g = W_II_37_f.grammar()
    with pytest.raises(InvalidArgument):
        measure.max_entropy_at_radius(g, 1.0)
    with pytest.raises(InvalidArgument):
        measure.max_entropy_at_radius(scfg.Grammar.from_text('S -> "a" | "b"'), 0.5)
