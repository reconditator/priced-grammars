"""Every finite/infinite verdict as a Collatz–Wielandt vector checked under outward rounding (`scfg.certify`, `scfg.polycert`).

The certificates are re-verified from their vectors alone; forged ones are rejected; on near-critical
witnesses a verdict is either certified and right, or `Undecided` — never wrong.
"""

import dataclasses
import math
import pathlib

import numpy as np
import pytest
import scipy.sparse as sp

import scfg
from grammars import BATTERY, branching
from scfg import Refused, SolveFailed, Undecided, counting, flat, systems
from scfg.certify import ConvergenceBracket, bisect_convergence, certify_radius, verify

ROOT = pathlib.Path(__file__).resolve().parent.parent


# -- the linear certificate ------------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(30))
def test_radius_verdict_matches_the_eigenvalue_and_verifies(seed):
    rng = np.random.default_rng(seed)
    n = int(rng.integers(1, 9))
    B = rng.uniform(0, 1, (n, n)) * (rng.uniform(0, 1, (n, n)) < 0.5)
    rho = float(np.max(np.abs(np.linalg.eigvals(B)))) if n else 0.0
    for scale in (0.5, 1.0, 2.0):
        for M in (B, sp.csr_matrix(B)):
            cert = certify_radius(M, math.log(scale))
            if cert.finite:
                assert rho <= cert.bound < scale
            elif cert.infinite:
                assert scale < cert.bound <= rho * (1 + 1e-12)
            else:
                assert abs(rho - scale) <= 1e-9 * scale
            assert verify(M, cert) == (not cert.undecided)


def test_forged_certificates_are_rejected():
    B = np.array([[0.0, 1.0], [0.99, 0.0]])
    good = certify_radius(B)
    assert good.finite and verify(B, good)
    forged = [
        dataclasses.replace(good, bound=0.5),                         # a bound below what the vector shows
        dataclasses.replace(good, vector=np.array([1.0, 1.0])),       # a vector that does not satisfy Bu <= c u
        dataclasses.replace(good, vector=np.array([1.0, -1.0])),      # not positive
        dataclasses.replace(good, vector=np.array([1.0])),            # the wrong length
        dataclasses.replace(good, entry_error=-1.0),                  # a negative box
        dataclasses.replace(good, verdict="infinite"),                # the other side, same vector
    ]
    for f in forged:
        assert not verify(B, f)
    assert not verify(B * 1.02, good)  # a stale certificate: the matrix moved past one
    bad = certify_radius(B * 1.1)
    assert bad.infinite and verify(B * 1.1, bad)
    assert not verify(B * 1.1, dataclasses.replace(bad, bound=2.0))
    assert not verify(B * 1.1, dataclasses.replace(bad, rows=np.array([0])))
    # a block certificate needs an acyclic partition covering every row once
    T = np.array([[0.5, 0.0, 0.0], [1.0, 0.2, 0.0], [0.0, 3.0, 0.1]])
    blk = certify_radius(sp.csr_matrix(T), parts=[np.array([0]), np.array([1]), np.array([2])])
    assert blk.finite and verify(sp.csr_matrix(T), blk)


def test_a_block_certificate_needs_an_acyclic_partition_covering_every_row_once():
    """Each block of a partition is checked on its own, which bounds the radius of the whole only when no cycle runs
    across blocks: `[[1/2, 5], [5, 1/2]]` has blocks of radius 1/2 and radius 5.5."""
    single = certify_radius(np.array([[0.5]]))
    blocks = (np.array([0]), np.array([1]))
    by_blocks = dataclasses.replace(single, vector=np.ones(2), blocks=blocks)
    assert single.finite and by_blocks.bound < 0.75
    assert verify(np.array([[0.5, 0.0], [0.0, 0.5]]), by_blocks)
    assert verify(np.array([[0.5, 5.0], [0.0, 0.5]]), by_blocks)  # one way across the blocks: triangular, radius 1/2
    assert not verify(np.array([[0.5, 5.0], [5.0, 0.5]]), by_blocks)
    for wrong in ((np.array([0]),), (np.array([0]), np.array([0, 1]))):  # a row missing, a row twice
        assert not verify(np.array([[0.5, 0.0], [0.0, 0.5]]), dataclasses.replace(by_blocks, blocks=wrong))


def test_critical_is_undecided_and_near_critical_is_certified():
    for eps in (1e-15, 0.0):
        assert certify_radius(np.array([[0.0, 1.0], [1.0 - eps, 0.0]])).undecided
    assert certify_radius(np.array([[0.0, 1.0], [1.0 - 1e-12, 0.0]])).finite
    assert certify_radius(np.array([[0.0, 1.0], [1.0 + 1e-12, 0.0]])).infinite
    with pytest.raises(Undecided):
        systems.below_one(np.array([[1.0]]))


@pytest.mark.parametrize("make", BATTERY)
def test_every_battery_pricing_carries_a_checked_subcriticality_vector(make):
    g = make()
    p = g.price()
    cert = p.certificate().subcriticality
    assert cert.finite and cert.bound < 1
    M = systems.mean_matrix(g, p.probabilities.array, sparse=True)
    assert verify(M, cert)
    assert p.spectral_radius() <= cert.bound * (1 + 1e-12)


# -- IMPORT and pricings near the face: certified or refused, never wrong ----------------------------


def test_import_near_critical_is_certified_or_refused():
    g = branching()  # S -> S S | a: the law (q, 1 − q) has ρ = 2q
    for k in range(1, 17):
        for q in (0.5 - 10.0**-k, 0.5 + 10.0**-k):
            try:
                p = g.import_probabilities({"S": [q, 1 - q]})
            except Refused:  # Undecided is a Refused
                assert q > 0.5 or k > 9  # a safe law is refused only within rounding of the wall
                continue
            assert q < 0.5, f"a supercritical law was imported at q = {q!r}"
            assert p.imported.share_error < 1
            M = systems.mean_matrix(p.grammar, p.probabilities.array, sparse=True)
            assert verify(M, p.certificate().subcriticality)
    with pytest.raises(Refused):
        g.import_probabilities({"S": [0.5, 0.5]})


def test_import_reports_a_share_error_bound():
    g = branching()
    for q in (0.2, 0.4, 0.49, 0.4999):
        p = g.import_probabilities({"S": [q, 1 - q]})
        # the chart's read-off in closed form: Γ̄ = 1/(1 − 2q), m_SS = 2 q (1 + 2Γ̄)/Γ̄, m_a = 2 − m_SS
        gbar = 1 / (1 - 2 * q)
        m_ss = 2 * q * (1 + 2 * gbar) / gbar
        exact = np.array([m_ss, 2 - m_ss])
        err = np.max(np.abs(p.shares.array / exact - 1))
        assert err <= max(p.imported.share_error, 1e-15)
        assert p.imported.share_error < 1e-6


def test_pricing_at_shares_approaching_the_face():
    g = branching()
    for k in range(1, 17):
        delta = 10.0**-k
        try:
            p = g.price(shares={"S": [2 - delta, delta]})
        except SolveFailed:  # the floats cannot certify it (G7 still holds in exact arithmetic)
            assert k > 9
            continue
        cert = p.certificate().subcriticality
        M = systems.mean_matrix(g, p.probabilities.array, sparse=True)
        assert cert.finite and verify(M, cert)


# -- least solutions: certified brackets, monotone verdicts ------------------------------------------


def test_counting_series_verdict_is_certified_around_the_singular_point():
    g = branching()  # C = x(1 + C²): finite for x ≤ 1/2, critical at 1/2
    for x in (0.4, 0.5 - 1e-6, 0.5 - 1e-9, 0.5 - 1e-13, 0.5 - 1e-16, 0.5, 0.5 + 1e-15, 0.5 + 1e-9, 0.6):
        try:
            ls = systems.certified_least_solution(g, np.full(2, math.log(x)))
        except Undecided:
            assert abs(x - 0.5) < 1e-8
            continue
        C = ls.log[0]
        if np.isfinite(C):
            assert x <= 0.5
            exact = math.log((1 - math.sqrt(max(1 - 4 * x * x, 0.0))) / (2 * x))
            assert ls.lower[0] <= exact <= ls.upper[0]
        else:
            assert x > 0.5


@pytest.mark.parametrize("make", BATTERY)
def test_powered_brackets_contain_the_solution(make):
    g = make()
    p = g.price()
    for k in (0.5, 1.0, 2.0):
        ls = systems.certified_least_solution(g, k * p.probabilities.log)
        finite = np.isfinite(ls.log)
        assert np.all(ls.lower[finite] <= ls.log[finite]) and np.all(ls.log[finite] <= ls.upper[finite])
        if k == 1.0:  # Y_1 = 1: the bracket holds the exact value
            assert np.all(ls.lower <= 1e-300) and np.all(ls.upper >= -1e-300)


def test_strict_mode_certifies_the_margin():
    g = branching()
    ls = systems.certified_least_solution(g, np.full(2, math.log(0.4)), strict=True)
    assert ls.radius[0] < 1 and ls.radius[0] >= 0.4 * (1 - 1e-9)  # ρ(J) = 2xC = 0.4 at x = 0.4


def test_bisection_never_reads_an_undecided_probe():
    edge = 0.3

    def beyond(t):
        if abs(t - edge) < 1e-6:
            raise Undecided("within rounding")
        return t > edge

    b = bisect_convergence(beyond, 0.0, 1.0, lambda a, z: z - a <= 1e-12)
    assert isinstance(b, ConvergenceBracket) and b.lo <= edge <= b.hi
    assert b.undecided and b.hi - b.lo <= 4e-6
    assert all(abs(t - edge) < 1e-6 for t in b.undecided)


def test_escort_admits_certified_orders_only():
    from scfg import escort, measure

    p = branching().price()
    gamma_star = measure.discovery_exponent(p)
    assert escort(p, 1.0).grammar == p.grammar
    with pytest.raises(Refused):
        escort(p, gamma_star - 1e-3)
    escort(p, gamma_star + 1e-3)


# -- the certified decision (VI.13(i)) and EM's fit check ------------------------------------------


def test_decision_arms_carry_collatz_wielandt_vectors():
    from scfg.estimation import decide
    from scfg.estimation.decision import _corner_bound, _Corners

    g = scfg.Grammar.from_text('S -> S S | "a"')
    for q, verdict in ((0.3, "import"), (0.7, "refuse")):
        cnt = np.array([q, 1 - q]) * 4000
        d = decide(g, cnt, scfg.UnitCharge(), 0.05)
        assert d.verdict == verdict and d.certificate is not None
        corner = _Corners(g, np.ones(2), d.box, maximise=(verdict == "import"))
        assert verify(_corner_bound(corner, corner.matrix(), verdict == "import"), d.certificate)


def test_em_refuses_a_door_whose_fit_falls():
    from scfg.estimation import em
    from scfg.estimation.em import CompleteCounts

    g = scfg.Grammar.from_text('S -> S S | "a" | "b"')
    p = g.price()
    corpus = p.sample(40, seed=3)
    count_fn = CompleteCounts(corpus)
    em(p, count_fn, 3)  # complete data: the fit rises, no error

    other = p.with_shares({"S": [0.2, 2.6, 0.2]}).sample(40, seed=4)

    class Liar(CompleteCounts):
        """Counts the corpus at the first round, another corpus after: the second round leaves the
        corpus's own plug-in (its best fit) for another, so the corpus's fit falls."""

        calls = 0

        def __call__(self, priced):
            self.calls += 1
            return CompleteCounts(corpus if self.calls == 1 else other)(priced)

        def log_fit(self, pricing, original, kept):
            return CompleteCounts(corpus).log_fit(pricing, original, kept)

    with pytest.raises(SolveFailed, match="fit fell"):
        em(p, Liar(corpus), 2)


# -- the real grammars: the flat base at the singular point -----------------------------------------


@pytest.mark.slow
@pytest.mark.parametrize("name", ["c", "java"])
def test_flat_base_on_real_grammars_is_certified(name):
    g = scfg.Grammar.load(str(ROOT / "grammars" / "real" / f"{name}.json"))
    with pytest.raises(scfg.Unrepresentable) as info:  # x_U is beyond the doubles here
        flat.unit_parameter(g)
    x = info.value.parameter  # the largest parameter certified, which the refusal names
    # the parameter returned is certified below the singular point: the series finite with margin,
    # the flat law's sign check by a Collatz–Wielandt vector
    assert counting.log_least_fixed_point(g, np.full(len(g.productions), math.log(x))) is not None
    sizes = flat.expected_size(g, x)
    assert np.all(np.isfinite(sizes))
    b = flat.singular_bracket(g)
    assert b.lo <= b.hi and b.lo_certified and b.hi_certified
    assert x <= b.hi
    with pytest.raises((Refused, Undecided)):
        flat.log_counting_series(g, b.hi)


# -- the speed-ups keep every check (2026-10-07) ----------------------------------------------------


def _near_cycle(n: int, seed: int, scale: float) -> sp.csr_matrix:
    """A sparse irreducible nonnegative block: a cycle through every row plus a few chords."""
    rng = np.random.default_rng(seed)
    rows = np.concatenate([np.arange(n), rng.integers(0, n, n // 2)])
    cols = np.concatenate([(np.arange(n) + 1) % n, rng.integers(0, n, n // 2)])
    B = sp.csr_matrix((rng.uniform(0.2, 1.0, len(rows)), (rows, cols)), shape=(n, n))
    return B * (scale / float(np.max(np.abs(np.linalg.eigvals(B.toarray())))))


@pytest.mark.parametrize("n", [5, 80, 260])
def test_perron_is_reproducible(n):
    """The Perron candidate is a function of the matrix: ARPACK starts from `𝟙`, not a random vector,
    so a verdict at the edge of rounding cannot change from one call (or run) to the next."""
    from scfg.certify import perron

    B = _near_cycle(n, 1, 1.0)
    rho1, v1 = perron(B)
    rho2, v2 = perron(B)
    assert rho1 == rho2 and np.array_equal(v1, v2)


@pytest.mark.parametrize("n,scale", [(6, 0.9), (60, 1.0 - 1e-9), (60, 1.1), (260, 0.999), (260, 1.0 + 1e-9)])
def test_memo_and_sparse_input_give_the_fresh_certificate(n, scale):
    """`certify_radius` with a memo shared by checks of one matrix, and with a sparse matrix counted as
    dense (`dense=True`), returns exactly the certificate a fresh call on the dense array returns."""
    B = _near_cycle(n, 2, scale)
    for log_scale in (0.0, math.log1p(-1e-7), math.log(1.05)):
        fresh = certify_radius(B.toarray(), log_scale)
        memo: dict = {}
        for _ in range(2):  # the second call reads the memo
            got = certify_radius(B, log_scale, dense=True, memo=memo)
            assert got.verdict == fresh.verdict and got.bound == fresh.bound
            assert (got.vector is None) == (fresh.vector is None)
            if got.vector is not None:
                assert np.array_equal(got.vector, fresh.vector)


def test_identity_minus_is_the_doubles_of_eye_minus():
    from scfg.certify import identity_minus

    rng = np.random.default_rng(3)
    A = rng.normal(size=(40, 40)) * (rng.uniform(size=(40, 40)) < 0.2)
    A[0, 1], A[2, 2] = -0.0, -0.0
    for M in (A, sp.csr_matrix(A)):
        want = np.eye(40) - (M.toarray() if sp.issparse(M) else M)
        got = identity_minus(M)
        assert np.array_equal(got, want) and np.array_equal(np.signbit(got), np.signbit(want))


def _graded_path(n: int) -> sp.csr_matrix:
    """A tridiagonal block, `0.03` above the diagonal and `1/0.3` below: non-normal, its Perron vector
    falling geometrically (`1e-26 … 1` at 40 rows), its radius `2√0.1 cos(π/(n+1))` exactly."""
    up, down = [0.03] * (n - 1), [1 / 0.3] * (n - 1)
    rows = list(range(n - 1)) + list(range(1, n))
    cols = list(range(1, n)) + list(range(n - 1))
    return sp.csr_matrix((up + down, (rows, cols)), shape=(n, n))


@pytest.mark.parametrize("side", [-1, 1])
def test_a_perron_vector_over_many_decades_decides_after_rescaling(side, monkeypatch):
    """The plain Perron vector of a graded block is accurate only near its largest entry, so neither ratio
    check passes even 0.1 % from the radius; the candidate recomputed after a diagonal rescaling
    (`certify.rescaled_perron`) decides both sides, and its certificate verifies."""
    from scfg import certify

    n = 40
    B = _graded_path(n)
    rho = 2 * math.sqrt(0.1) * math.cos(math.pi / (n + 1))
    log_scale = math.log(rho * (1 - side * 1e-3))  # side −1: the threshold above the radius
    got = certify_radius(B, log_scale)
    assert got.verdict == ("infinite" if side > 0 else "finite")
    assert verify(B, got)
    monkeypatch.setattr(certify, "RESCALE_SPREAD", math.inf)  # the plain candidate alone
    assert certify_radius(B, log_scale).undecided


def test_the_kernels_hold_one_math_thread_and_restore_the_pools():
    """`one_math_thread` caps every BLAS pool at `MATH_THREADS` inside (nested entries share the cap) and
    restores the caller's counts when the last one leaves."""
    from threadpoolctl import threadpool_info

    from scfg import certify

    before = [p["num_threads"] for p in threadpool_info()]
    with certify.one_math_thread():
        with certify.one_math_thread():
            assert all(p["num_threads"] == certify.MATH_THREADS for p in threadpool_info())
        assert all(p["num_threads"] == certify.MATH_THREADS for p in threadpool_info())
    assert [p["num_threads"] for p in threadpool_info()] == before
