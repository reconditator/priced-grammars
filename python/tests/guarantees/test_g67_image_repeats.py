"""G67 -- repeats read on an image: images repeat at least as often as draws; the bound at `K` points per image.

Guarantee G67 (quoted):

    "… Read through a fixed map of the draws, at any stage laws on a countable set and any checkpoints, the images
    repeat at least as often as the draws, and where at most `K` points of positive mass under some stage law share
    an image a run repeat fraction at most `δ` bounds the image repeat fraction by `1 − (1 − δ)/K`; witnesses show the
    bound on the points sharing an image needed and the ceiling attained at `δ = 0`, `K = N`."

V.31(e). Lean: `PricedGrammars.Book.ChapterV.distinctCountUpto_comp_le`,
`PricedGrammars.Book.ChapterV.repeatFraction_le_one_sub_integral_distinctCountUpto_comp`,
`PricedGrammars.Book.ChapterV.integral_sub_distinctCountUpto_comp_le`,
`PricedGrammars.Book.ChapterV.distinctCountUpto_ceiling_of_boundedFibers`,
`PricedGrammars.Book.ChapterV.one_sub_integral_distinctCountUpto_comp_le_of_runReading_le`, and the witnesses
`PricedGrammars.Book.ChapterV.witness_imageRepeats_const_comp_distinctCountUpto`,
`PricedGrammars.Book.ChapterV.witness_diracLaw_ceiling_attained`. No public entry: V.31(e) is a statement about any
run read through any map; the package's runs are the sweep's, whose repeat bound G67's other tests read
(`test_g67_repeat_bound.py`). Everything here is my own arithmetic.

Oracles: for per-draw laws `μ_1, …, μ_N` of finite support (a stage with `n_j` draws contributes `n_j` copies of its
law), `𝔼 U(N) = Σ_τ [1 − Π_j (1 − μ_j(τ))]` (V.31(d), exact), `𝔼 D^φ_N` the same sum over images at the image
laws, `rep(N) = 1 − 𝔼 U(N)/N`, the collision reading `𝔼 coll_N/N = N^{-1} Σ_{i<j} ⟨μ_i, μ_j⟩` (V.31(a), a repeat
measure, V.31(c)); seeded simulated runs for the run-by-run clauses. Stage laws: on every battery shape, the pricing
law at random share vectors under three charge families through `charge.resolve` (step, unit, a data charge with
random costs), conditioned on the derivations of at most `n₀` nodes (a law on the countable set `Der(s)` of finite
support), a point mass and a uniform law on those derivations; maps: the yield, the size, the root production, a
random map into three images, and the identity; checkpoints: every prefix `1, …, N` of runs of `N = 10` draws in
three stages, and every pair `a ≤ b` of them.

  * run by run `D^φ_N ≤ U(N)` (800 simulated runs per instance) and, at `K` the most positive-mass points sharing
    an image, `U(N) ≤ K D^φ_N`;
  * at every checkpoint `1 − 𝔼 D^φ_N/N ≥ rep(N)`; over every stretch `𝔼 D^φ_b − 𝔼 D^φ_a ≤ 𝔼 U(b) − 𝔼 U(a)`;
  * the ceiling `1 − 𝔼 D^φ_N/N ≤ 1 − (1 − δ)/K` at `δ = rep(N)` and at `δ` the collision reading;
  * W-V.31(e): `rep(N) = 0`; the one-point map at `1 − 1/N` meets the fibre bound at no `K < N` and breaks the
    ceiling there; the map `⌊x/N⌋` attains `1 − 1/N` at `K = N`, `δ = 0`.

NOT CHECKED: stage laws of infinite support (the sums are infinite; every finite-support law on `Der(s)` is checked,
and the clause's arithmetic does not see the support's size).
"""

from __future__ import annotations

import itertools
import math
from collections import defaultdict

import numpy as np
import oracle as O
import pytest
from witnesses import W_V_31_e

import scfg
from scfg import Derivation, charge

FAMILIES = ("step", "unit", "data")
COUNTS = (3, 5, 2)  # draws per stage: N = 10


# ------------------------------------------------------------------------------------------------ my arithmetic
def expected_distinct(laws):
    """`𝔼 U(N) = Σ_x [1 − Π_j (1 − μ_j(x))]` over per-draw laws of finite support."""
    points = set().union(*laws)
    return sum(1.0 - math.prod(1.0 - mu.get(x, 0.0) for mu in laws) for x in points)


def image(mu, phi):
    out = defaultdict(float)
    for x, m in mu.items():
        out[phi(x)] += m
    return dict(out)


def collision_reading(laws):
    """`𝔼 coll_N / N`: the expected number of pairs of draws that coincide, per draw."""
    N = len(laws)
    return sum(sum(a.get(x, 0.0) * b.get(x, 0.0) for x in a) for a, b in itertools.combinations(laws, 2)) / N


def fibre_bound(laws, phi):
    """`K`: the most points of positive mass under some stage law that share an image."""
    support = {x for mu in laws for x, m in mu.items() if m > 0}
    fibres = defaultdict(int)
    for x in support:
        fibres[phi(x)] += 1
    return max(fibres.values())


def simulate(laws, rng, runs):
    """Simulated runs: one list of drawn points per run."""
    out = []
    tables = [(list(mu), np.array(list(mu.values()))) for mu in laws]
    for _ in range(runs):
        out.append([xs[rng.choice(len(xs), p=ps / ps.sum())] for xs, ps in tables])
    return out


def check_run(laws, phi):
    """Every clause of V.31(e) on one run (per-draw laws) and one map."""
    N = len(laws)
    U = [expected_distinct(laws[:n]) for n in range(N + 1)]
    D = [expected_distinct([image(mu, phi) for mu in laws[:n]]) for n in range(N + 1)]
    for n in range(1, N + 1):
        rep = 1.0 - U[n] / n
        assert 1.0 - D[n] / n >= rep - 1e-12
        K = fibre_bound(laws[:n], phi)
        assert 1.0 - D[n] / n <= 1.0 - (1.0 - rep) / K + 1e-12
        reading = collision_reading(laws[:n])
        assert reading >= rep - 1e-12  # the collision reading is a repeat measure (dominates rep)
        assert 1.0 - D[n] / n <= 1.0 - (1.0 - reading) / K + 1e-12
    for a in range(N + 1):
        for b in range(a, N + 1):
            assert D[b] - D[a] <= U[b] - U[a] + 1e-12
    return U, D


def with_costs(g, rng):
    rules = {r: [] for r in g.rules}
    for q in g.productions:
        rules[q.rule].append((list(q.body), {"cost": float(O.log_uniform(rng, 1, 1e-2, 1e2)[0])}))
    return scfg.Grammar(rules, start=g.rules[g.start_index])


def _compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(1, total - parts + 2):
        for rest in _compositions(total - first, parts - 1):
            yield (first,) + rest


def start_derivations(g, cap=400, nmax=8):
    by = {r: [[] for _ in range(nmax + 1)] for r in g.rules}
    start, out = g.rules[g.start_index], []
    for n in range(1, nmax + 1):
        for q in g.productions:
            for split in _compositions(n - 1, len(q.refs)):
                for kids in itertools.product(*(by[S][k] for S, k in zip(q.refs, split))):
                    by[q.rule][n].append(Derivation(q, tuple(kids)))
        if len(out) + len(by[start][n]) > cap:
            break
        out.extend(by[start][n])
    return out


def conditioned_law(p, derivs):
    """The pricing's law given at most `n₀` nodes (the enumerated derivations): a law of finite support."""
    P = {q.key: float(p.probabilities.array[k]) for k, q in enumerate(p.grammar.productions)}
    w = {t: math.prod(P[u.production.key] for u in t.nodes()) for t in derivs}
    total = sum(w.values())
    return {t: v / total for t, v in w.items() if v > 0}


def maps(rng):
    salt = int(rng.integers(1 << 30))
    return {
        "yield": lambda t: t.tokens,
        "size": lambda t: t.size,
        "root": lambda t: t.production.key,
        "random3": lambda t: O.seeded_class(t, salt, 3),
        "identity": lambda t: t,
    }


# ------------------------------------------------------------------------------------------------ the tests
@pytest.mark.parametrize("family", FAMILIES)
def test_images_repeat_at_least_as_often_as_draws(grammar, family):
    """V.31(e) on staged runs of derivations from the start: every checkpoint, every stretch, the `K` ceiling."""
    rng = np.random.default_rng([3, len(grammar.productions), FAMILIES.index(family)])
    g, spec = (with_costs(grammar, rng), scfg.StepCharge()) if family == "data" else \
        (grammar, {"step": scfg.StepCharge(), "unit": scfg.UnitCharge()}[family])
    assert np.all(np.asarray(charge.resolve(spec, g).values) > 0)
    derivs = start_derivations(g)
    stage = [conditioned_law(g.price(charge=spec, shares=O.random_shares(g, rng, 1.5)), derivs) for _ in range(2)]
    stage.append({t: 1.0 / len(derivs) for t in derivs})
    for law in stage:
        assert sum(law.values()) == pytest.approx(1.0, abs=1e-12)
    laws = [mu for mu, n in zip(stage, COUNTS) for _ in range(n)]
    for name, phi in maps(rng).items():
        U, D = check_run(laws, phi)
        if name == "identity":  # injective: the image repeats are the repeats
            assert np.allclose(U, D, atol=1e-12)
    point = {derivs[0]: 1.0}  # a point mass in the middle stage: repeats certain from its second draw
    check_run([stage[0]] * 3 + [point] * 5 + [stage[2]] * 2, maps(rng)["yield"])


@pytest.mark.parametrize("family", FAMILIES)
def test_run_by_run_counts(grammar, family):
    """Run by run `D^φ_N ≤ U(N) ≤ K D^φ_N` (800 seeded runs of 10 draws)."""
    rng = np.random.default_rng([4, len(grammar.productions), FAMILIES.index(family)])
    g, spec = (with_costs(grammar, rng), scfg.StepCharge()) if family == "data" else \
        (grammar, {"step": scfg.StepCharge(), "unit": scfg.UnitCharge()}[family])
    derivs = start_derivations(g, cap=120)
    stage = [conditioned_law(g.price(charge=spec, shares=O.random_shares(g, rng, 1.5)), derivs) for _ in range(3)]
    laws = [mu for mu, n in zip(stage, COUNTS) for _ in range(n)]
    for phi in maps(rng).values():
        K = fibre_bound(laws, phi)
        for run in simulate(laws, rng, 800):
            u, d = len(set(run)), len({phi(x) for x in run})
            assert d <= u <= K * d


def test_witness_bound_on_fibres_needed_and_ceiling_attained():
    """W-V.31(e) at N = 1, …, 12 (the witness's own arithmetic: no code of the package runs)."""
    for N in range(1, 13):
        laws = W_V_31_e.stage_laws(N)
        rep = 1.0 - expected_distinct(laws) / N
        assert rep == 0.0
        one = 1.0 - expected_distinct([image(mu, W_V_31_e.one_point) for mu in laws]) / N
        assert one == pytest.approx(1.0 - 1.0 / N, abs=1e-15)
        assert fibre_bound(laws, W_V_31_e.one_point) == N  # the fibre bound holds at no K < N
        for K in range(1, N):
            assert one > 1.0 - (1.0 - rep) / K  # the ceiling broken without the fibre bound
        floor = W_V_31_e.floor_map(N)
        assert fibre_bound(laws, floor) <= N
        attained = 1.0 - expected_distinct([image(mu, floor) for mu in laws]) / N
        assert attained == pytest.approx(1.0 - (1.0 - rep) / N, abs=1e-15)
        check_run(laws, floor)
