"""G88 -- fitting at a size target: the size tilt of the fit, and the size-constrained maximum likelihood it is not.

Guarantee G88 (quoted):

    "A fit at a size target is the closest derivation law at that size to the fitted grammar — the size tilt of the
    fit (VI.43)."

Chapter 11: VI.43(a) the program's answer: among all laws of expected size `L` exactly one is closest to the plug-in's
pricing output `P̂` in `KL_s(· ‖ P̂)`, the size tilt of `P̂` at the one `x` with `n̄_{P̂}(x) = L` — RECAST's reading of the
fitted grammar at `L`; with every production observed it is VI.31(b)'s closest pricing under "expected size `= L`", net
multiplier `−ln x`; otherwise that closest pricing on the observed support. (b) the size-constrained M-step minimises
`KL_s(μ̂ ‖ ·)` instead (the corpus likelihood orders share vectors as `KL_s(μ̂ ‖ ·)` does) and is another law: the witness.
(c) the program offers (a) only. Lean: `PricedGrammars.Book.ChapterVI.sizeTiltRows_plugInOutputAt_closest`,
`PricedGrammars.Book.ChapterVI.sizeTiltRows_plugInOutputAt_closest_pricing`,
`PricedGrammars.Book.ChapterVI.sizeTiltRows_plugInOutputAt_closest_on_support`,
`PricedGrammars.Book.ChapterVI.prod_prob_rpow_le_iff_discreteRelEntropy_le`,
`PricedGrammars.Book.ChapterVI.witness_sizeTargetFitGrammar_size_target_fit` (witness: `tests/witnesses/W_VI_43_b.py`).
Public entries: `scfg.estimate` (the plug-in), `scfg.recast(grammar, P̂, target=L)` (the tilt's rows, a reading),
`PricedGrammar.with_expected_size(L)` (`count_conditions`, the closest pricing, installed at its share vector).

Oracles (independent): my own size series `Z^x` (least solution by iteration from zero), my own tilt rows
`P̂(p|R)·x·Π_S Z_S^{c_p(S)}/Z_R`, my own visits `(I − Mᵀ)^{-1} 𝟙_s`, my own expected size and visit-weighted row
divergences, II.58's closed form `KL_s(tilt ‖ P̂) = L ln x − ln Z^x_s` (which reads no visits), my own count ratios of the
corpus, my own least size by dynamic programming, and on the acyclic shape SLSQP over EVERY law on its derivations.
Checked on every battery shape, at four charges through `charge.resolve` (unit, step, the Diversity family on its cut
arm, a random fixed charge), at a corpus that observes every production and at a small one that does not (when the
shape's draws leave one unobserved), at targets below and above the fit's own size inside I.38(c)'s range.
NOT CHECKED: VI.43(c)'s negative sentences (the program offers no size-constrained maximum-likelihood fit; existence,
uniqueness and computation of (b)'s maximiser on every grammar are not stated) — a statement of what is offered, not a
computable claim; the witness shows only that `with_expected_size` is not that maximiser. The closest-among-ALL-laws
clause is checked against every law only on the acyclic shape (finitely many derivations); on the other shapes it is
checked against the grammar laws of expected size `L` (an exact Pythagorean identity, which implies the inequality).
"""

import math

import moracle as X
import numpy as np
import oracle as O
import pytest
from scipy.optimize import minimize
from witnesses import W_VI_43_b

import scfg
from grammars import acyclic
from scfg.estimation import Corpus

CHARGES = ("unit", "step", "diversity", "random")


def charge_spec(name, g, rng):
    return {"unit": scfg.UnitCharge(), "step": None, "diversity": scfg.DiversityCharge(),
            "random": O.random_charge(g, rng, 1e-2, 1e2)}[name]


# ---------------------------------------------------------------------------------------------- my oracles
def visits_mine(g, P):
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    return np.linalg.solve(np.eye(len(g.n)) - O.mean_matrix(g, P).T, e)


def size_mine(g, P):
    return float(visits_mine(g, P).sum())


def Z_mine(g, P, x):
    """Least solution of `Z_R = Σ_p x P(p|R) Π_S Z_S^{c_p(S)}`, iterated from zero."""
    Z = np.zeros(len(g.n))
    for _ in range(400000):
        new = np.bincount(g.prod_rule, x * P * np.prod(np.where(g.C > 0, Z[None, :] ** g.C, 1.0), axis=1),
                          minlength=len(g.n))
        if np.max(np.abs(new - Z) / np.maximum(new, 1e-300)) < 1e-15:
            return new
        Z = new
    return Z


def tilt_mine(g, P, x):
    Z = Z_mine(g, P, x)
    with np.errstate(divide="ignore", invalid="ignore"):
        rows = np.where(P > 0, x * P * np.prod(np.where(g.C > 0, Z[None, :] ** g.C, 1.0), axis=1)
                        / Z[g.prod_rule], 0.0)
    return rows, Z


def kl_rows_mine(g, P, Q):
    """`KL_s(P ‖ Q) = Σ_R v^P(R) KL_R(P ‖ Q)` for two grammar laws (II.28(a)); inf when P uses what Q does not."""
    if np.any((P > 0) & (Q <= 0)):
        return math.inf
    v = visits_mine(g, P)
    used = P > 0
    terms = np.zeros(len(P))
    terms[used] = P[used] * np.log(P[used] / Q[used])
    return float(np.dot(v, np.bincount(g.prod_rule, terms, minlength=len(g.n))))


def least_size_mine(g, P):
    """The least size of a derivation from each rule through productions with P > 0."""
    least = np.full(len(g.n), np.inf)
    for _ in range(len(g.n) + 1):
        each = np.where(P > 0, 1.0 + g.C @ np.where(np.isinf(least), 1e300, least), np.inf)
        least = np.minimum(least, np.array([each[g.prod_rule == R].min() for R in range(len(g.n))]))
    return least


def count_ratios_mine(g, corpus, omega):
    pos = g.production_positions
    cnt = np.zeros(len(g.productions))
    for d, w in zip(corpus, omega):
        for node in d.nodes():
            cnt[pos[node.production.key]] += w
    tot = np.bincount(g.prod_rule, cnt, minlength=len(g.n))[g.prod_rule]
    return np.divide(cnt, tot, out=np.zeros_like(cnt), where=tot > 0), cnt


def fitted_rows(est, g):
    """`P̂` on the original skeleton: the estimate's output, zero at the masked productions and the pruned rules."""
    P = np.zeros(len(g.productions))
    P[est.kept] = est.priced.probabilities.array
    return P


def fit(g, family, seed, n):
    rng = np.random.default_rng([seed, 43, len(g.productions)])
    truth = X.make(g, seed, rho_max=0.7).priced()
    corpus = truth.sample(n, seed=np.random.default_rng([seed, 4301]))
    omega = rng.uniform(0.5, 2.0, n)
    base = g.price(charge=charge_spec(family, g, rng))
    est = scfg.estimate(base, Corpus(corpus, omega))
    return est, corpus, omega


def largest_size_mine(g, P):
    """The largest size of a derivation from the start through productions with P > 0 (inf on a cycle)."""
    big = np.zeros(len(g.n))
    for _ in range(len(g.n) + 2):
        each = np.where(P > 0, 1.0 + g.C @ big, 0.0)
        new = np.array([each[g.prod_rule == R].max() for R in range(len(g.n))])
        if np.array_equal(new, big):
            return float(big[g.start_index])
        big = new
    return math.inf


def targets(g, P):
    """Sizes strictly inside I.38(c)'s range (least size, largest size): below and above the fit's own."""
    own = size_mine(g, P)
    least, largest = least_size_mine(g, P)[g.start_index], largest_size_mine(g, P)
    out = [own * 0.8 if own * 0.8 > least + 1e-6 else 0.5 * (least + own)]
    out.append(own * 1.25 if own * 1.25 < largest - 1e-6 else 0.5 * (own + largest))
    return [L for L in out if least + 1e-9 < L < largest - 1e-9 and abs(L - own) > 1e-6 * own]


# ------------------------------------------------------------------------------------------------- (a)
@pytest.mark.parametrize("n", [400, 12], ids=["observed", "small"])
@pytest.mark.parametrize("family", CHARGES)
def test_the_fit_at_a_size_target_is_the_size_tilt_and_the_closest_pricing(grammar, family, n):
    """VI.43(a): RECAST's reading of the fit at `L` is my size tilt at the one `x` with `n̄(x) = L`; it has expected size
    `L`; it is the count-conditions answer under "expected size `= L`" with multiplier `−ln x` (on the observed support
    when a production is unobserved); its divergence from `P̂` is II.58's `L ln x − ln Z^x_s`; and every grammar law `μ` of
    expected size `L` on the support satisfies `KL(μ ‖ P̂) = KL(μ ‖ tilt) + KL(tilt ‖ P̂)`, so the tilt is the closest."""
    g = grammar
    est, corpus, omega = fit(g, family, 1, n)
    P = fitted_rows(est, g)
    ratios, cnt = count_ratios_mine(g, corpus, omega)
    visited = np.bincount(g.prod_rule, cnt, minlength=len(g.n))[g.prod_rule] > 0
    assert np.allclose(P[visited], ratios[visited], rtol=1e-9, atol=1e-12)  # P̂ is the corpus frequencies (VI.4(a))
    observed = bool(np.all(P > 0))
    assert observed == (est.masked == () and est.pruned == ())
    Ls = targets(g, P)
    if not Ls:
        assert least_size_mine(g, P)[g.start_index] == pytest.approx(size_mine(g, P))  # one size only: no range
        pytest.skip("every derivation on the observed support has one size: I.38(c)'s range is empty")
    for L in Ls:
        rows, rep = scfg.recast(g, g.production_map(P), target=L)
        x = rep.x
        mine, Z = tilt_mine(g, P, x)
        R = rows.array
        assert np.allclose(R, mine, rtol=1e-7, atol=1e-12)
        assert size_mine(g, mine) == pytest.approx(L, rel=1e-8)
        for factor in (0.9, 1.1):  # exactly one x: the expected size of the tilt is strictly increasing in x
            other = x * factor
            if other < rep.radius_bracket.lo:
                assert (size_mine(g, tilt_mine(g, P, other)[0]) - L) * (factor - 1) > 0
        kl_tilt = kl_rows_mine(g, mine, P)
        assert kl_tilt == pytest.approx(L * math.log(x) - math.log(Z[g.start_index]), rel=1e-7, abs=1e-10)
        closest = est.priced.with_expected_size(L)
        Gk = est.priced.grammar
        assert closest.priced.probabilities.array == pytest.approx(R[est.kept], rel=1e-6, abs=1e-10)
        assert closest.multipliers[0] == pytest.approx(-math.log(x), rel=1e-6, abs=1e-8)
        assert closest.divergence == pytest.approx(kl_tilt, rel=1e-6, abs=1e-10)
        rng = np.random.default_rng([7, n])
        for _ in range(3):  # other grammar laws of expected size L on the support
            q = Gk.price(charge=scfg.UnitCharge(), shares=O.random_shares(Gk, rng, 1.5)).with_expected_size(L)
            mu = np.zeros(len(P))
            mu[est.kept] = q.priced.probabilities.array
            assert size_mine(g, mu) == pytest.approx(L, rel=1e-7)
            lhs = kl_rows_mine(g, mu, P)
            assert lhs == pytest.approx(kl_rows_mine(g, mu, mine) + kl_tilt, rel=1e-7, abs=1e-9)
            assert lhs >= kl_tilt - 1e-10


def test_on_a_finite_language_the_tilt_is_the_closest_of_every_law_of_that_size():
    """VI.43(a) against EVERY law on derivations (context-free or not): on the acyclic shape, SLSQP over all probability
    vectors on the derivations of the observed support with expected size `L` finds the tilt's law and its divergence."""
    g = acyclic()
    est, corpus, omega = fit(g, "unit", 3, 200)
    P = fitted_rows(est, g)
    counts, sizes = X.all_derivations(g, g.start_index, 3)
    logp = counts @ np.log(np.where(P > 0, P, 1e-300))
    live = np.all((counts == 0) | (P[None, :] > 0), axis=1)
    lp, sz = logp[live], sizes[live]
    for L in targets(g, P):
        rows, rep = scfg.recast(g, g.production_map(P), target=L)
        tilt = np.exp(counts[live] @ np.log(np.where(rows.array > 0, rows.array, 1e-300)))
        assert tilt.sum() == pytest.approx(1.0, abs=1e-12) and tilt @ sz == pytest.approx(L, rel=1e-10)

        def kl(mu):
            mu = np.maximum(mu, 1e-300)
            return float(np.sum(mu * (np.log(mu) - lp)))

        start = np.full(len(lp), 1.0 / len(lp))
        found = minimize(kl, start, method="SLSQP", bounds=[(0, 1)] * len(lp),
                         constraints=[{"type": "eq", "fun": lambda m: m.sum() - 1},
                                      {"type": "eq", "fun": lambda m: m @ sz - L}],
                         options={"ftol": 1e-14, "maxiter": 500})
        assert found.success
        assert found.x == pytest.approx(tilt, abs=1e-5)
        assert kl(found.x) == pytest.approx(kl(tilt), abs=1e-8)


# ------------------------------------------------------------------------------------------------- (b)
@pytest.mark.parametrize("family", CHARGES)
def test_the_corpus_likelihood_orders_share_vectors_as_the_divergence_from_the_empirical_law(grammar, family):
    """VI.43(b), first sentence: `Π_i P_m(τ_i)^{ω_i} ≤ Π_i P_{m′}(τ_i)^{ω_i}` iff `KL_s(μ̂ ‖ P_{m′}) ≤ KL_s(μ̂ ‖ P_m)`, `μ̂` the
    weighted empirical law (repeated derivations merged), with `Σ_i ω_i ln P(τ_i) = −W (KL_s(μ̂ ‖ P) + H(μ̂))`."""
    g = grammar
    rng = np.random.default_rng([5, len(g.productions)])
    truth = X.make(g, 2, rho_max=0.7).priced()
    corpus = truth.sample(40, seed=np.random.default_rng(9))
    omega = rng.uniform(0.2, 3.0, len(corpus))
    W = omega.sum()
    mass = {}
    for d, w in zip(corpus, omega):
        mass[d] = mass.get(d, 0.0) + w / W
    trees, mu = list(mass), np.array(list(mass.values()))
    H = -float(np.sum(mu * np.log(mu)))
    pos = g.production_positions
    spec = charge_spec(family, g, rng)

    def logprob(P, d):
        return float(sum(math.log(P[pos[n.production.key]]) for n in d.nodes()))

    scores = []
    for _ in range(6):
        P = g.price(charge=spec, shares=O.random_shares(g, rng, 1.5)).probabilities.array
        ll = sum(w * logprob(P, d) for d, w in zip(corpus, omega))
        kl = float(sum(m * (math.log(m) - logprob(P, d)) for d, m in zip(trees, mu)))
        assert ll == pytest.approx(-W * (kl + H), rel=1e-10, abs=1e-9)
        scores.append((ll, kl))
    for a in scores:
        for b in scores:
            assert (a[0] <= b[0]) == (b[1] <= a[1]) or abs(a[0] - b[0]) < 1e-9 * (1 + abs(a[0]))


@pytest.mark.parametrize("family", ["unit", "step", "diversity"])
def test_witness_the_size_tilt_of_the_fit_is_not_the_size_constrained_likelihood_maximiser(family):
    """VI.43(b), witness: `S → ⟨S⟩ | ⟨A⟩`, `A → ⟨A⟩ | a`, the `n = 3` corpus: the fit's stays are `(1/2, 1/4)` at every charge
    on either arm, its expected size `10/3`; the size tilt at `x` has stays `(x/2, x/4)` (RECAST and `with_expected_size`), of
    size `10/3` only at `x = 1`; the Lagrange condition `∂_p LL / ∂_p n̄ = ∂_r LL / ∂_r n̄` at `(x/2, x/4)` holds only at `x = 1`
    (`2 − x = 4/3 − x/3`); at `L ≠ 10/3` the size-constrained maximiser (SLSQP) is another law, closer to `μ̂` in
    `KL(μ̂ ‖ ·)` and farther from `P̂` in `KL(· ‖ P̂)` than the tilt."""
    W = W_VI_43_b
    g = W.grammar()
    spec = {"unit": scfg.UnitCharge(), "step": None, "diversity": scfg.DiversityCharge()}[family]
    est = scfg.estimate(g.price(charge=spec), W.corpus())
    P = est.priced.probabilities.array
    fitted = P
    assert fitted == pytest.approx([0.5, 0.5, 0.25, 0.75], abs=1e-12)
    assert size_mine(g, P) == pytest.approx(W.FIT_SIZE, rel=1e-12)
    n = 3.0

    def LL(p, r):
        return n * math.log(p) + n * math.log(1 - p) + n / 3 * math.log(r) + n * math.log(1 - r)

    def lagrange_gap(x):  # ∂_p LL / ∂_p n̄ − ∂_r LL / ∂_r n̄ at (x/2, x/4); the two are one multiplier iff it is 0
        p, r = x / 2, x / 4
        return (n / p - n / (1 - p)) * (1 - p) ** 2 - (n / 3 / r - n / (1 - r)) * (1 - r) ** 2

    for x in (0.4, 0.8, 1.0, 1.3, 1.7):
        assert (abs(W.size(x / 2, x / 4) - W.FIT_SIZE) < 1e-12) == (x == 1.0)
        assert (abs(lagrange_gap(x)) < 1e-9) == (x == 1.0)
        # the book's equation `2 − x = 4/3 − x/3`, times the factor n(1 − x)/x the two quotients share
        assert lagrange_gap(x) == pytest.approx(n * (1 - x) / x * ((2 - x) - (4 / 3 - x / 3)), rel=1e-9, abs=1e-12)
    for L in (2.6, 5.0):
        rows, rep = scfg.recast(g, g.production_map(P), target=L)
        x = rep.x
        assert rows.array == pytest.approx([x / 2, 1 - x / 2, x / 4, 1 - x / 4], rel=1e-9)
        closest = est.priced.with_expected_size(L)
        assert closest.priced.probabilities.array == pytest.approx(rows.array, rel=1e-6)
        found = minimize(lambda v: -LL(*v), [x / 2, x / 4], method="SLSQP", bounds=[(1e-9, 1 - 1e-9)] * 2,
                         constraints=[{"type": "eq", "fun": lambda v: W.size(*v) - L}],
                         options={"ftol": 1e-14, "maxiter": 500})
        assert found.success
        p, r = found.x
        assert abs(p - x / 2) + abs(r - x / 4) > 1e-3  # another law
        mle = np.array([p, 1 - p, r, 1 - r])
        assert LL(p, r) > LL(x / 2, x / 4) + 1e-6  # closer to μ̂ in KL(μ̂ ‖ ·)
        assert kl_rows_mine(g, mle, P) > kl_rows_mine(g, rows.array, P) + 1e-6  # farther from P̂ in KL(· ‖ P̂)
