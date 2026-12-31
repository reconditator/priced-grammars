"""G103 -- collisions read on an image: two draws share an image at least as often as a derivation (II.54(e)).

Guarantee G103 (quoted):

    "… two independent draws share an image at least as often as they share a derivation, equally often iff the map
    is injective on the support (II.54)."

II.54(e): two independent draws from `P` have the same image with probability `Σ_y P^φ(y)²`, at least `Y_2(s)`, with
equality iff `φ` is injective on the support of `P`; the inequality, the identity and the equality case hold for every
finite law on a countable set and every map. Lean: `PricedGrammars.Book.ChapterII.prod_setOf_comp_eq_tsum_fiber_mul`
(the identity), `PricedGrammars.Book.ChapterII.collisionProbability_le_tsum_fiber_mul` (the inequality and its
equality case). Public entry: `scfg.measure.collision_probability` (`Y_2(s)`, II.D7); an image law of a general map is
not a grammar's, so `Σ_y P^φ(y)²` is my own sum.

Oracles: my sums over finite laws; my size law of the pricing (the power series of the size strata at order one,
`moracle.size_strata`, to `n = 160`, its tail bounded by `(1 − Σ_{n≤160} p_n)²`); my `Y_2` by the powered system's
iteration (`moracle.powered_sums_iter`), against the package's; seeded pairs of draws for the identity.

  * the identity: on finite laws the frequency with which two independent draws share an image is `Σ_y P^φ(y)²`
    (20000 pairs, 5 sigma);
  * the inequality and its equality case on random finite laws on the integers and random maps (fibres merged at
    random, some maps injective on the support but not everywhere), and on every battery shape's pricing law at three
    charge families (step, unit, a data charge with random costs; random share vectors) given at most `n₀` nodes,
    under the yield, the size, the root production, a random map and the identity: equality exactly when no two
    support points share an image (1e-15), else strictly above by the cross terms `Σ_{τ≠τ′, φτ=φτ′} P(τ)P(τ′)`;
  * on the whole pricing law (infinite support) at the size map: `Σ_n p_n² ≥ Y_2(s)`, equal (to the tail bound) on
    the shapes with at most one derivation of each size (the linear shapes, checked by my enumeration to 12 nodes),
    strictly above by more than the tail bound on the others.

NOT CHECKED: the equality case on an infinite support at a map other than the size (the cross terms of an infinite
fibre are read only as far as the enumeration).
"""

from __future__ import annotations

import itertools
import math
from collections import defaultdict

import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import Derivation, charge
from scfg.measure import collision_probability

FAMILIES = ("step", "unit", "data")


def image(mu, phi):
    out = defaultdict(float)
    for x, m in mu.items():
        out[phi(x)] += m
    return out


def check_collisions(mu, phi):
    """II.54(e) on one finite law: the inequality, the equality case, the cross terms; returns the two sides."""
    y2 = math.fsum(m * m for m in mu.values())
    img = math.fsum(v * v for v in image(mu, phi).values())
    support = [x for x, m in mu.items() if m > 0]
    fibres = defaultdict(list)
    for x in support:
        fibres[phi(x)].append(x)
    cross = math.fsum(mu[a] * mu[b] for xs in fibres.values() for a, b in itertools.permutations(xs, 2))
    assert img == pytest.approx(y2 + cross, abs=1e-14)
    injective = all(len(xs) == 1 for xs in fibres.values())
    if injective:
        assert img == pytest.approx(y2, abs=1e-15)
    else:
        assert img > y2
    return img, y2


@pytest.mark.parametrize("seed", range(20))
def test_every_finite_law_and_every_map(seed):
    """Random finite laws on the integers and random maps, some injective on the support only (a check of the statement
    on laws that are not a grammar's: no code of the package runs)."""
    rng = np.random.default_rng(seed)
    n = int(rng.integers(2, 40))
    mu = dict(enumerate(rng.dirichlet(np.ones(n) * rng.uniform(0.2, 2))))
    for x in list(mu)[: n // 4]:
        mu[x] = 0.0  # points of zero mass (outside the support)
    total = math.fsum(mu.values())
    mu = {x: m / total for x, m in mu.items()}
    labels = rng.integers(0, max(1, n // 3), n)
    check_collisions(mu, lambda x: int(labels[x]))
    support = [x for x, m in mu.items() if m > 0]
    off = [x for x, m in mu.items() if m == 0]
    # injective on the support, not everywhere: the zero-mass points merged into support fibres
    onto = {x: i for i, x in enumerate(support)}
    onto.update({x: int(rng.integers(len(support))) for x in off})
    img, y2 = check_collisions(mu, lambda x: onto[x])
    assert img == pytest.approx(y2, abs=1e-15)


def test_the_identity_by_drawing():
    """`Σ_y P^φ(y)²` is the chance that two independent draws share an image (20000 pairs, 5 sigma; the statement
    alone: no code of the package runs)."""
    rng = np.random.default_rng(1)
    for _ in range(3):
        n = 12
        p = rng.dirichlet(np.ones(n))
        labels = rng.integers(0, 4, n)
        want = math.fsum(v * v for v in image(dict(enumerate(p)), lambda x: int(labels[x])).values())
        a, b = rng.choice(n, 20000, p=p), rng.choice(n, 20000, p=p)
        freq = float(np.mean(labels[a] == labels[b]))
        assert abs(freq - want) <= 5 * math.sqrt(want * (1 - want) / 20000)


def _compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(1, total - parts + 2):
        for rest in _compositions(total - first, parts - 1):
            yield (first,) + rest


def start_derivations(g, cap=600, nmax=10):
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


def with_costs(g, rng):
    rules = {r: [] for r in g.rules}
    for q in g.productions:
        rules[q.rule].append((list(q.body), {"cost": float(O.log_uniform(rng, 1, 1e-2, 1e2)[0])}))
    return scfg.Grammar(rules, start=g.rules[g.start_index])


def priced(grammar, family, rng):
    g, spec = (with_costs(grammar, rng), scfg.StepCharge()) if family == "data" else \
        (grammar, {"step": scfg.StepCharge(), "unit": scfg.UnitCharge()}[family])
    assert np.all(np.asarray(charge.resolve(spec, g).values) > 0)
    for _ in range(60):
        p = g.price(charge=spec, shares=O.random_shares(g, rng, 1.0))
        if O.rho(O.mean_matrix(g, p.probabilities.array)) < 0.9:
            return p
    pytest.fail("no share vector with rho < 0.9")  # never met on the battery


@pytest.mark.parametrize("family", FAMILIES)
def test_battery_laws_under_five_maps(grammar, family):
    """II.54(e) at the pricing law given at most `n₀` nodes (a finite law on `Der(s)`), five maps."""
    rng = np.random.default_rng([5, len(grammar.productions), FAMILIES.index(family)])
    p = priced(grammar, family, rng)
    P = {q.key: float(p.probabilities.array[k]) for k, q in enumerate(p.grammar.productions)}
    derivs = start_derivations(p.grammar)
    w = {t: math.prod(P[u.production.key] for u in t.nodes()) for t in derivs}
    total = math.fsum(w.values())
    mu = {t: v / total for t, v in w.items()}
    salt = int(rng.integers(1 << 30))
    for phi in (lambda t: t.tokens, lambda t: t.size, lambda t: t.production.key, lambda t: O.seeded_class(t, salt, 3),
                lambda t: t):
        check_collisions(mu, phi)


@pytest.mark.parametrize("family", FAMILIES)
def test_whole_law_at_the_size_map(grammar, family):
    """The whole (infinite) pricing law at the size map: `Σ_n p_n² ≥ Y_2(s)`; equality on the shapes with at most one
    derivation per size, strict (beyond the tail bound) on the others."""
    rng = np.random.default_rng([6, len(grammar.productions), FAMILIES.index(family)])
    p = priced(grammar, family, rng)
    g, Parr = p.grammar, np.asarray(p.probabilities.array, dtype=float)
    s = g.start_index
    y2 = collision_probability(p)
    Y, status = X.powered_sums_iter(g, Parr, 2)
    assert status == "finite"
    assert y2 == pytest.approx(Y[s], rel=1e-10)
    N = 160
    sizes = X.size_strata(g, Parr, 1.0, N)[s, 1:]
    tail = max(0.0, 1.0 - float(sizes.sum()))
    lower, upper = float(np.sum(sizes**2)), float(np.sum(sizes**2)) + tail**2
    assert upper >= y2 - 1e-12  # the inequality, with my tail bound
    counts = X.enumerate_counts(g, 12)
    one_per_size = all(len(counts[s][n]) <= 1 for n in range(1, 13))
    if one_per_size:
        assert lower <= y2 + 1e-12 and y2 <= upper + 1e-12
        assert upper - lower < 1e-12  # the equality read to the tail
    else:
        assert lower > y2 + tail**2 + 1e-12
