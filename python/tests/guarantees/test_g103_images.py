"""G103 -- discovery for forgotten images (II.54).

Guarantee G103 (quoted):

    "Discovery for forgotten images: under any map of derivations onto images — a forgetting, a labelling, the yield
    — distinct images never outnumber distinct derivations and the image exponent is at most the discovery exponent;
    where the number of derivations of probability at least `1/x` sharing an image grows slower than every power of `x`
    — a bounded number per image, or polynomially many parses to a word — the two exponents agree and the discovery
    limits hold for images unchanged; a strict gap is witnessed; … (II.54)."

II.54: for a map `φ` of the derivations from `s` to images (a forgetting of labels, a labelling, the yield, any map):
(a) run by run `D^φ_N ≤ D_N`; the image exponent is at most `β*`, merging lowering every powered sum at the orders
`(0, 1]`; (b) `𝔼[D^φ_N] ≤ N^β Σ_y P^φ(y)^β` at `β ∈ [0, 1]`; (c) at fibres of at most `K` derivations of the support the
image exponent is `β*` and `D_N/K ≤ D^φ_N ≤ D_N`; (d) a size-keeping map has image size strata below the derivation size strata
up to order one and above beyond, so its pressure is below `𝒫` on `[0, 1]` and above it past one. Witnesses: W-II.18′
read with both stays yielding `a⟨A⟩` (string exponent `0` against `β* = 1/2`); a one-token alphabet (every string
exponent `0`). Lean: the theorems of II.54(a) count and exponent, (b) ceiling, (c) exponent and count, (d) pressure, W, W_oneToken.

Oracles (independent of the library's image readings): my own listing of every derivation to a size cap
(`spine_oracle`), grouped by image; closed forms of the witnesses (`2^{−j−1}` for the word `a^j e`; the Catalan masses
`C_{k−1} a^{k−1}(1 − a)^k` of `x^k`); seeded Monte Carlo (5 standard errors). NOT checked (limits, not computable at a
finite horizon): the almost-sure limits of (b) and (c), the counting-function sandwich of (c) as a limit, and the image
exponent of a general map (only its witnesses, by closed forms).
"""

import math
from collections import defaultdict

import moracle as X
import numpy as np
import pytest
import spine_oracle as B
from witnesses import W_II_18_prime, W_II_54_one_token

from scfg import measure

SMALL = ["acyclic", "right_linear", "middle_linear", "branching", "mutual_linear", "unit_chain"]


def small_grammars():
    import grammars as G
    return [getattr(G, n) for n in SMALL]


def rules_only(d):
    """Forget which production of a rule was applied: the rules in preorder (a size-keeping forgetting)."""
    return tuple(u.rule for u in d.nodes())


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
def test_distinct_images_are_at_most_distinct_derivations_run_by_run(make):
    """II.54(a), count: on every prefix of a seeded run, D^φ_N ≤ D_N for the yield and for the rule forgetting."""
    g = make()
    p = X.make(g, 0).priced()
    draws = p.sample(300, seed=4)
    for N in (1, 10, 50, 300):
        D = measure.distinct_images(draws[:N])
        assert len(set(draws[:N])) == D
        for phi in (lambda d: d.text, rules_only):
            assert measure.distinct_images(draws[:N], phi) <= D


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
@pytest.mark.parametrize("beta", [0.3, 0.6, 1.0])
def test_image_powered_sum_bracket_and_merging_lowers_powered_sums(make, beta):
    """II.54(a), exponent: the enumerated image powered sum lies below Y_β(s); it equals my own grouping of my own
    listing; at β = 1 it is the listed mass."""
    g = make()
    I = X.make(g, 0)
    p = I.priced()
    cap = 9
    for phi in (lambda d: d.text, rules_only):
        b = measure.image_powered_sum(p, phi, beta, cap)
        assert b.lower <= b.upper * (1 + 1e-12)
        masses = defaultdict(float)
        for d, prob, _ in B.listing(g, I.P, g.start_index, cap):
            masses[phi(B.to_library(g, d))] += prob
        assert b.lower == pytest.approx(sum(m ** beta for m in masses.values()), rel=1e-10)
        if beta == 1.0:
            assert b.lower == pytest.approx(b.covered, rel=1e-12)
        mine_Y = sum(prob ** beta for _, prob, _ in B.listing(g, I.P, g.start_index, cap))
        assert b.lower <= mine_Y * (1 + 1e-12)                    # merging lowers the powered sum on the listing too


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
def test_distinct_bound_holds_in_the_mean(make):
    """II.54(b): seeded Monte Carlo of 𝔼[D^φ_N] (the yield) lies below N^β·Y_β(s) at β ∈ {0.9, 1}, and below N^0
    times the number of images when they are finitely many."""
    g = make()
    p = X.make(g, 0).priced()
    N, runs = 40, 300
    rng = np.random.default_rng(9)
    counts = np.array([measure.distinct_images(p.sample(N, seed=rng), lambda d: d.text) for _ in range(runs)], float)
    se = counts.std(ddof=1) / math.sqrt(runs)
    for beta in (0.9, 1.0):
        bound = measure.distinct_bound(p, N, beta)
        assert counts.mean() <= bound + 5 * se
    assert measure.distinct_bound(p, N, 1.0) == pytest.approx(N, rel=1e-12)


def merge_root_stays(d):
    """On W-II.18′ with distinct bodies: forget whether the ROOT applied the a-stay or the b-stay (fibres of two)."""
    text = d.text
    return ("stay", text[1:]) if text[0] in "ab" else ("exit", text)


def test_bounded_fibres_witness_on_W_II_18_prime():
    """II.54(c): a map with fibres of at most two derivations (merge the root's stays) has a flat fibre profile at 2,
    D_N/2 ≤ D^φ_N ≤ D_N run by run, and on the listing Σ_fibre P^β ≤ 2·(Σ_fibre P)^β, so Y_β ≤ K·Σ_y P^φ(y)^β; the
    image exponent equals β* = 1/2 (its ceiling)."""
    p = W_II_18_prime.priced(same_word=False)
    profile = measure.fibre_bound(p, merge_root_stays, 10)
    assert profile.by_horizon == (1,) + (2,) * 9 and profile.largest == 2
    assert measure.fibre_bound(p, lambda d: d.text, 10).largest == 1       # the yield is one-to-one here
    draws = p.sample(500, seed=2)
    for N in (10, 100, 500):
        D = measure.distinct_images(draws[:N])
        Dphi = measure.distinct_images(draws[:N], merge_root_stays)
        assert D / 2 <= Dphi <= D
    for beta in (0.6, 0.8, 1.0):
        b = measure.image_powered_sum(p, merge_root_stays, beta, 12)
        derivation_partial = sum(prob ** beta for _, prob, _ in B.listing(p.grammar, p.probabilities.array, 0, 12))
        assert derivation_partial <= 2 * b.lower * (1 + 1e-12)
        assert b.lower <= b.upper
    assert measure.image_exponent_ceiling(p) == pytest.approx(0.5, abs=1e-9)


def test_witness_E_II_54_W_string_exponent_zero_against_one_half():
    """II.54, witness (W-II.18′ read with bodies): both stays yield a⟨A⟩. β* = 1/2; the word a^j e has mass
    2^{−j−1} exactly (its fibre: the 2^j derivations of size j + 1, each ½·4^{−j}); the string powered sum
    Σ_j 2^{−(j+1)β} = 2^{−β}/(1 − 2^{−β}) is finite at every β > 0 (string exponent 0) while Y_β(s) = ∞ below 1/2."""
    p = W_II_18_prime.priced(same_word=True)
    assert p.probabilities.array == pytest.approx([0.25, 0.25, 0.5], abs=1e-15)
    assert p.solved_charge["A"] == pytest.approx(2.0, abs=1e-14)
    assert measure.discovery_exponent(p) == pytest.approx(0.5, abs=1e-9)
    h = 12
    profile = measure.fibre_bound(p, lambda d: d.text, h)
    assert profile.by_horizon == tuple(2 ** j for j in range(h))           # unbounded fibres
    for beta in (0.05, 0.25, 0.45):
        b = measure.image_powered_sum(p, lambda d: d.text, beta, h)
        assert b.images == h
        assert b.lower == pytest.approx(sum(2 ** (-(j + 1) * beta) for j in range(h)), rel=1e-12)
        assert b.lower < 2 ** -beta / (1 - 2 ** -beta)
        assert b.upper == math.inf
    masses = defaultdict(float)
    for d, prob, n in B.listing(p.grammar, p.probabilities.array, 0, 10):
        masses[B.to_library(p.grammar, d).text] += prob
    for j in range(10):
        assert masses["a" * j + "e"] == pytest.approx(2.0 ** (-j - 1), rel=1e-12)


def test_witness_E_II_54_W_one_token():
    """II.54, witness: over a one-token alphabet the string exponent is 0. On S → S S | x at P(S S) = 0.3, β* > 0
    (≈ 0.888) and Y_β = ∞ at β = 0.1, while the word x^k has mass C_{k−1} a^{k−1}(1 − a)^k and Σ_k of its β-th powers is
    finite at β = 0.1 and 0.02 (the enumerated bracket meets the closed form's partial sums)."""
    a = W_II_54_one_token.BRANCH
    p = W_II_54_one_token.priced()
    assert measure.discovery_exponent(p) == pytest.approx(0.8882813964, abs=1e-8)
    catalan = [math.comb(2 * k, k) // (k + 1) for k in range(40)]
    mass = [catalan[k - 1] * a ** (k - 1) * (1 - a) ** k for k in range(1, 40)]
    h = 15                                                       # every derivation of x^k, k ≤ 8, has size 2k − 1 ≤ 15
    for beta in (0.1, 0.02):
        b = measure.image_powered_sum(p, lambda d: d.text, beta, h)
        assert b.upper == math.inf
        assert b.lower == pytest.approx(sum(m ** beta for m in mass[:8]), rel=1e-12)
        tail = sum(m ** beta for m in mass)
        assert math.isfinite(tail) and b.lower < tail
        assert mass[-1] / mass[-2] < 4 * a * (1 - a) < 1           # geometric decay of the masses: the sum is finite


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
def test_size_keeping_maps_have_size_strata_below_up_to_one_and_above_beyond(make):
    """II.54(d): for the rule forgetting (size-keeping) S^φ_n(β) ≤ S_n(β) at β ∈ (0, 1], ≥ at β ≥ 1, equal at β = 1,
    size stratum by size stratum to the horizon; the derivation size strata are my own listing's."""
    g = make()
    I = X.make(g, 0)
    p = I.priced()
    h = 9
    listed = B.listing(g, I.P, g.start_index, h)
    for beta in (0.4, 1.0, 1.7):
        r = measure.image_pressure(p, rules_only, beta, h, size=len)
        mine = [0.0] * h
        for _, prob, n in listed:
            mine[n - 1] += prob ** beta
        assert np.allclose(r.derivation_size_strata, mine, rtol=1e-10, atol=1e-300)
        for n in range(h):
            if beta < 1:
                assert r.size_strata[n] <= r.derivation_size_strata[n] * (1 + 1e-12)
            elif beta > 1:
                assert r.size_strata[n] >= r.derivation_size_strata[n] * (1 - 1e-12)
            else:
                assert r.size_strata[n] == pytest.approx(r.derivation_size_strata[n], rel=1e-12, abs=1e-300)


def test_image_pressure_on_the_witness_and_the_size_check():
    """II.54(d) on W-II.18′ (same word): at β = 1/2 the image size strata are 2^{−n/2} (rate −ln 2/2) below the derivation
    size strata 2^{−1/2} (𝒫(1/2) = 0); a map that does not keep the size is refused when its size is given."""
    p = W_II_18_prime.priced(same_word=True)
    r = measure.image_pressure(p, lambda d: d.text, 0.5, 12, size=len)
    assert r.size_strata == pytest.approx([2 ** (-n / 2) for n in range(1, 13)], rel=1e-12)
    assert r.derivation_size_strata == pytest.approx([2 ** -0.5] * 12, rel=1e-10)
    assert r.rate == pytest.approx(-math.log(2) / 2, rel=1e-12)
    assert r.derivation_pressure == pytest.approx(0.0, abs=1e-9)
    from scfg.errors import InvalidArgument
    with pytest.raises(InvalidArgument):
        measure.image_pressure(p, lambda d: d.text + "!", 0.5, 4, size=len)
