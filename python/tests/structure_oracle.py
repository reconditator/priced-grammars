"""Shared oracles for the structure-change tests: random shares, the comparison of two priced grammars,
the derivations enumerated by size (canonical unranking), and the counts read off a derivation.

`derivations` lists every derivation of one size; `bounded_derivations` skips the test when a size
class holds more than `MAX_PER_SIZE` derivations (the larger battery shapes), and `upto` reads it.
"""

from collections import Counter

import numpy as np
import pytest

from grammars import BATTERY
from scfg import Grammar, Refused
from scfg.enumeration import Canonical

MAX_PER_SIZE = 3000
SMALL = [make for make in BATTERY if len(make().productions) < 12]


def random_shares(g: Grammar, seed: int) -> np.ndarray:
    m = np.random.default_rng(seed).uniform(0.5, 1.5, len(g.productions))
    r = g.prod_rule
    return m * g.n[r] / np.bincount(r, m)[r]


def assert_same(a, b, rtol=1e-9):
    """Two priced grammars agree: skeleton, charge, shares, solved charges, pricing output."""
    assert a.grammar == b.grammar
    for x, y in [(a.charge, b.charge), (a.shares, b.shares), (a.solved_charge, b.solved_charge),
                 (a.probabilities, b.probabilities)]:
        np.testing.assert_allclose(x.array, y.array, rtol=rtol, atol=0)


def derivations(g: Grammar, n: int, rule: str | None = None):
    c = Canonical(g)
    return [c.unrank(n, r, rule) for r in range(c.count(n, rule))]


def bounded_derivations(g: Grammar, n: int, rule: str | None = None):
    c = Canonical(g)
    count = c.count(n, rule)
    if count > MAX_PER_SIZE:
        pytest.skip(f"{count} derivations of size {n}")
    return [c.unrank(n, r, rule) for r in range(count)]


def upto(g: Grammar, N: int):
    return [d for n in range(1, N + 1) for d in bounded_derivations(g, n)]


def probability(p, d) -> float:
    return float(np.prod([p.probabilities[node.production.key] for node in d.nodes()]))


def uses(d, key) -> int:
    return sum(1 for node in d.nodes() if node.production.key == key)


def height(d) -> int:
    return 1 + max((height(c) for c in d.children), default=0)


def assert_sizes_shift(old_g, new_g, shift, N):
    """Every old derivation `τ` of size `n` has one image of size `n + shift(τ)` (shift ≥ 0), and these
    are all the new derivations: compared size class by size class up to `N`."""
    want = Counter(d.size + shift(d) for d in upto(old_g, N) if d.size + shift(d) <= N)
    got = Counter(d.size for d in upto(new_g, N))
    assert got == want


def productions_with_refs(g: Grammar):
    return [p for p in g.productions if p.refs]


def attempt(f):
    """`f()`, or None when the change is refused."""
    try:
        return f()
    except Refused:
        return None
