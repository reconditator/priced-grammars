"""G40 -- the distance of a corpus total to the normal law, read from the pricing before any draw.

Guarantee G40 (quoted):

    "… the centred, scaled corpus total of a statistic of positive variance is within `(21/4)·√(3 + cum_4/σ⁴)/√n` of
    the standard normal law in Kolmogorov distance at every corpus size `n`, its variance `σ²` and fourth cumulant
    `cum_4` read from the pricing of the law drawn from before any draw (VI.46)."

Chapter 10: VI.46, both bounds: the Kolmogorov distance of `(Σ_{i≤n} X^f(τ_i) − nφ^f(s))/(σ√n)` to the standard normal
law is at most (i) `(21/4)·𝔼|X^f_s − φ^f(s)|³/(σ³√n)` and (ii) `(21/4)·√(3 + cum^f_4(s)/σ⁴)/√n`, at every `n ≥ 1`,
under the data model at every charge (cut arm by (C)), with `φ`, `σ²`, `cum_4` read from the pricing of the law drawn from.
Lean: `PricedGrammars.Book.ChapterVI.kolmogorovDist_corpusTotal_le_and_cumulantVector`,
`PricedGrammars.Book.ChapterVI.isDataSample_kolmogorovDist_corpusTotal_le_shareLaw`. Public entry:
`scfg.measure.normal_bound.normal_bound(priced, statistic, start)` (a `NormalBound`: `.at(n)`, `.corpus_size(ε)`) and
`normal_distance_bound(priced, n, statistic, start)`: bound (ii), read before any draw.

Oracles (independent; no `scfg.measure` routine): the exact law of `X^f_s` for an integer statistic by my own
iteration of the probability generating function of the tree law, as a power series truncated where the lost mass is
below 1e-12 (`exact_law`); the exact law of the corpus total of `n` draws by my own `n`-fold convolution (FFT); its
exact Kolmogorov distance to `Φ` at every atom, from both sides (`kolmogorov`): no Monte Carlo, so the distance is
MEASURED, not estimated. From the same exact law: `φ`, `σ²`, the fourth cumulant `μ_4 − 3σ⁴` and the third absolute
moment `𝔼|X − φ|³` (bound (i)). Checked on every battery shape at four charges through `charge.resolve` (the step
charge, the unit charge, the Diversity family — a cut pricing, whose drawn law is its cut law — and a random fixed
charge), at random share vectors whose pricing has spectral radius at most 0.6 (thin tails, so the exact law is
enumerable: NARROWER than VI.46, which holds at every subcritical law), and three statistics: the size (`f ≡ 1`), a
random 0/1 indicator of productions, and random integers in 0..3.

POWER: the constant 21/4 is loose (the measured distance is a few per cent of the bound), so the bound is checked where
it says something: at the corpus size `n = corpus_size(0.8)` (bound at most 0.8) and at `4n`, where the measured
distance is positive and its `√n`-scaled value is reported. Wrong versions it rejects: the rate
`1/n` in place of `1/√n`; the constant 0.1 in place of 21/4; `𝔼|X − φ|³ ≤ σ³` in place of `≤ σ³√(3 + cum_4/σ⁴)`.
NOT CHECKED: a statistic that is not lattice (an integer statistic up to a common factor; the bound is scale-free, so
a lattice of any span is covered): no exact law of a non-lattice total is computed, and a Monte Carlo distance would
not reach below a loose bound at an affordable sample.
"""

from __future__ import annotations

import math

import moracle as X
import numpy as np
import oracle as O
import pytest
from scipy.stats import norm

import scfg
from scfg import charge
from scfg.errors import InvalidArgument, Refused
from scfg.measure.normal_bound import NormalBound, normal_bound, normal_distance_bound

FAMILIES = ("step", "unit", "diversity", "fixed")
STATISTICS = ("size", "indicator", "integers")
RHO_MAX = 0.6
LOST = 1e-12


def instance(g, family, seed):
    """A pricing at the family's charge (through `charge.resolve`) and random shares, spectral radius ≤ `RHO_MAX`."""
    rng = np.random.default_rng([seed, len(g.productions), FAMILIES.index(family)])
    spec = {"step": scfg.StepCharge(), "unit": scfg.UnitCharge(), "diversity": scfg.DiversityCharge(),
            "fixed": O.random_charge(g, rng, 0.2, 5.0)}[family]
    gamma = charge.resolve(spec, g)
    for _ in range(400):
        m = O.random_shares(g, rng, 1.0)
        p = g.price(charge=spec, shares=O.shares_dict(g, m))
        if O.rho(O.mean_matrix(g, p.probabilities.array)) <= RHO_MAX:
            return p, gamma
    raise AssertionError(f"no pricing with spectral radius ≤ {RHO_MAX} in 400 draws on {g.rules}")


def statistic(g, kind, seed):
    rng = np.random.default_rng([seed, 7, STATISTICS.index(kind)])
    if kind == "size":
        return np.ones(len(g.productions), dtype=int)
    if kind == "indicator":
        f = rng.integers(0, 2, len(g.productions))
        f[rng.integers(len(f))] = 1
        return f
    return rng.integers(0, 4, len(g.productions))


def exact_law(g, P, f, start):
    """The law of `X^f_start` (integer `f ≥ 0`) as an array over 0..K: my own iteration of the generating function
    `G_R(z) = Σ_p P(p|R) z^{f_p} Π_S G_S(z)^{c_p(S)}` truncated at degree K, K doubled until the lost mass < LOST."""
    ch = X.n_children(g)
    K = 64
    while True:
        d = np.zeros((len(g.n), K + 1))
        for _ in range(200_000):
            new = np.zeros_like(d)
            for p in range(len(g.productions)):
                q = np.zeros(K + 1)
                if f[p] <= K:
                    q[int(f[p])] = 1.0
                for S in ch[p]:
                    q = np.convolve(q, d[S])[: K + 1]
                new[g.prod_rule[p]] += P[p] * q
            done = np.max(np.abs(new - d)) < 1e-18
            d = new
            if done:
                break
        if 1.0 - d[start].sum() < LOST:
            return d[start]
        K *= 2
        assert K <= 1 << 14, "the law's tail is too heavy to enumerate"


def kolmogorov(law, n, mean, sd):
    """`sup_x |P(total ≤ x) − Φ((x − n·mean)/(sd√n))|` for the total of `n` independent draws of `law` (on 0..K):
    the total's law by FFT on 0..L−1, `L ≥ n·mean + 60·sd√n + K` (the mass past it, which the FFT would fold back,
    is beyond 60 standard deviations of a sum of thin-tailed draws), the gap read at every atom on both sides of its
    jump."""
    top = min(n * (len(law) - 1), int(n * mean + 60 * sd * math.sqrt(n)) + len(law))
    L = 1 << int(math.ceil(math.log2(top + 1)))
    total = np.clip(np.fft.irfft(np.fft.rfft(law, L) ** n, L)[: top + 1], 0.0, None)
    assert abs(total.sum() - 1) < 1e-7  # the FFT's rounding, summed over L atoms
    cdf = np.cumsum(total)
    before = np.concatenate([[0.0], cdf[:-1]])
    Phi = norm.cdf((np.arange(top + 1) - n * mean) / (sd * math.sqrt(n)))
    return float(max(np.max(np.abs(cdf - Phi)), np.max(np.abs(before - Phi))))


def moments(law):
    k = np.arange(len(law), dtype=float)
    mean = float(k @ law)
    c = k - mean
    var = float(c**2 @ law)
    return mean, var, float(c**4 @ law) - 3 * var**2, float(np.abs(c) ** 3 @ law)


def case(g, family, kind, seed=0):
    p, _ = instance(g, family, seed)
    f = statistic(g, kind, seed)
    law = exact_law(g, p.probabilities.array, f, g.start_index)
    return p, f, law, moments(law)


@pytest.mark.parametrize("family", FAMILIES)
def test_VI46_the_numbers_read_before_any_draw(grammar, family):
    """VI.46: `φ^f(s)`, `σ²` and `cum^f_4(s)` of `NormalBound` are the exact law's (to 1e-8 relative), and the bound is
    `(21/4)·√(3 + cum_4/σ⁴)/√n` at every `n` (`at`, `normal_distance_bound`)."""
    for kind in STATISTICS:
        p, f, law, (mean, var, cum4, _) = case(grammar, family, kind)
        if var == 0:  # only an acyclic shape can give a statistic of zero variance; refused there (below)
            assert all(c == "acyclic" for _, c in O.components(grammar))
            continue
        b = normal_bound(p, f.astype(float))
        assert b.mean == pytest.approx(mean, rel=1e-8, abs=1e-10)
        assert b.variance == pytest.approx(var, rel=1e-8)
        assert b.fourth_cumulant == pytest.approx(cum4, rel=1e-6, abs=1e-8 * var**2)
        assert b.standardised_fourth_moment >= 1 - 1e-9  # 𝔼(X − φ)⁴ ≥ σ⁴
        for n in (1, 10, 1000):
            want = 21 / 4 * math.sqrt(3 + cum4 / var**2) / math.sqrt(n)
            assert b.at(n) == pytest.approx(want, rel=1e-6)
            assert normal_distance_bound(p, n, f.astype(float)) == pytest.approx(b.at(n), rel=1e-15)


@pytest.mark.parametrize("family", FAMILIES)
def test_VI46_ii_the_distance_is_within_the_bound(grammar, family):
    """VI.46(ii): the MEASURED Kolmogorov distance of the exact corpus total is at most `(21/4)·√(3 + cum_4/σ⁴)/√n` at the
    corpus sizes `n = corpus_size(0.8)` and `4n` (the bound below one), and positive there (the distance measurable)."""
    for kind in STATISTICS:
        p, f, law, (mean, var, _, _) = case(grammar, family, kind)
        if var == 0:
            continue
        b = normal_bound(p, f.astype(float))
        n0 = b.corpus_size(0.8)
        for n in (n0, 4 * n0):
            D = kolmogorov(law, n, mean, math.sqrt(var))
            assert 0 < D <= b.at(n) < 1


@pytest.mark.parametrize("family", FAMILIES)
def test_VI46_i_the_third_moment_bound(grammar, family):
    """VI.46(i) and the step to (ii): `𝔼|X − φ|³ ≤ σ³√(3 + cum_4/σ⁴)` on the exact law, so bound (i)
    `(21/4)·𝔼|X − φ|³/(σ³√n)` is at most bound (ii); and the measured distance is within bound (i) at `n = 1, 2, 3`
    (where bound (ii) is above one) and at `corpus_size(0.8)`."""
    for kind in STATISTICS:
        p, f, law, (mean, var, _, abs3) = case(grammar, family, kind)
        if var == 0:
            continue
        b = normal_bound(p, f.astype(float))
        assert abs3 <= var**1.5 * math.sqrt(b.standardised_fourth_moment) * (1 + 1e-9)
        for n in (1, 2, 3, b.corpus_size(0.8)):
            first = 21 / 4 * abs3 / (var**1.5 * math.sqrt(n))
            assert first <= b.at(n) * (1 + 1e-9)
            assert kolmogorov(law, n, mean, math.sqrt(var)) <= first


def test_VI46_corpus_size_is_the_least_size():
    """`corpus_size(ε)` is the least `n` with `at(n) ≤ ε` (the planning reading of VI.46's second bound)."""
    b = NormalBound("S", 0.0, 1.0, 0.5, 3.5)
    for eps in (0.9, 0.5, 0.1, 0.0137):
        n = b.corpus_size(eps)
        assert b.at(n) <= eps and (n == 1 or b.at(n - 1) > eps)
    assert b.corpus_size(1e6) == 1
    with pytest.raises(InvalidArgument):
        b.corpus_size(0)
    with pytest.raises(InvalidArgument):
        b.at(0)


def test_VI46_refuses_a_statistic_of_zero_variance():
    """VI.46 assumes `σ² > 0`: on the acyclic shape the statistic zero on every production is refused."""
    g = scfg.Grammar.from_text('S -> A B | "c"\nA -> "a1" | "a2"\nB -> "b1" | "b2" | "b3"')
    p = g.price(charge=scfg.UnitCharge())
    with pytest.raises(Refused):
        normal_bound(p, np.zeros(len(g.productions)))
