"""The law of the root production given a node at a small depth (I.52(e)), against explicit derivations.

The limit of this law as the depth grows is tested in `tests/guarantees/test_g105_limit_laws.py`; a limit does not see
which depth the row conditions on, so the first depths are read here.
"""

import math
from fractions import Fraction as Q
from itertools import product

import numpy as np
import pytest

import scfg
from scfg import phases

CASES = [
    # (grammar, law, the probability that a derivation from each rule finishes)
    ('S -> S S | "a"', [Q(1, 2), Q(1, 2)], [Q(1)]),
    ('S -> S S | "a"', [Q(7, 10), Q(3, 10)], [Q(3, 7)]),  # supercritical: q = 7/10 q² + 3/10
    ('S -> S S | T | "a"\nT -> T S | "b"', [Q(1, 4), Q(1, 4), Q(1, 2), Q(1, 8), Q(7, 8)], [Q(1), Q(1)]),
]


def finished_below(g, law, R, height):
    """The probabilities of the derivations from `R` with no node deeper than `height` (the root at depth 0), listed one
    by one, by root production."""
    out = {}
    for p in np.flatnonzero(g.prod_rule == R).tolist():
        children = [S for S, count in enumerate(g.C[p].tolist()) for _ in range(count)]
        if children and height == 0:
            out[p] = []
            continue
        below = [[x for xs in finished_below(g, law, S, height - 1).values() for x in xs] for S in children]
        out[p] = [law[p] * math.prod(choice) for choice in product(*below)]
    return out


@pytest.mark.parametrize("text, law, finishing", CASES, ids=["critical", "supercritical", "two rules"])
@pytest.mark.parametrize("n", [0, 1, 2])
def test_the_root_law_given_a_node_at_depth_n_plus_one(text, law, finishing, n):
    """`P(root p, finite, deeper than n)` is `P(root p, finite)` less the listed derivations of height at most `n`."""
    g = scfg.Grammar.from_text(text)
    got = phases.deep_root_law(g, np.array([float(x) for x in law]), n)
    for R in range(len(g.rules)):
        joint = {p: law[p] * math.prod(finishing[S] ** int(c) for S, c in enumerate(g.C[p])) - sum(listed)
                 for p, listed in finished_below(g, law, R, n).items()}
        for p, mass in joint.items():
            assert got[p] == pytest.approx(float(mass / sum(joint.values())), abs=1e-12)
    assert np.bincount(g.prod_rule, got) == pytest.approx(np.ones(len(g.rules)), abs=1e-12)
