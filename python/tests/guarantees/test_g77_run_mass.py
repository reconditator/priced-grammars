"""G49, G58, G77 — the run-mass size bound of the synchronised grammars (VII.43(c); Lean: PricedGrammars.Book.ChapterVII.sizeTotal_carry_mul_door,
PricedGrammars.Book.ChapterVII.tsum_synced_chart_prob_le_one, PricedGrammars.Book.ChapterVII.transitionMask_runMass_le_one, PricedGrammars.Book.ChapterVII.depthMask_runMass_le_one, PricedGrammars.Book.ChapterVII.fullMask_runMass_le_one).

Guarantee G77 (quoted):

    "PRODUCT: the product of two admissible grammars along a synchronisation of their productions is refused exactly
    when no synchronised pair of derivations exists, and is otherwise admissible, its derivations the synchronised
    pairs; its charge is the sum of the factors' charges under every pair of data-charge families (a
    component-supplied family re-bases on the product, VII.D3), and the product of a grammar with itself along the
    identity prices exactly as the grammar under every data-charge family, at twice the charge, and under every
    component-supplied family that reads no production data; the independent pair of the factors' laws conditioned on
    synchronisation, the product of experts, is the pricing at exactly one share vector, reported and installable;
    re-rooting at the first factor's start undoes it."

Guarantee G77 (quoted, first sentence): "PRODUCT: the product of two admissible grammars along a synchronisation of
their productions is refused exactly when no synchronised pair of derivations exists, and is otherwise admissible, its
derivations the synchronised pairs". G49 (CONSTRAIN) and G58 (the depth limits) are the state synchroniser's instances.
VII.43(c): with label weights `v` whose products along the runs on any derivation sum to at most one, the size-weighted
total of `P(p)·v(l)` from a copy is at most the expected size of `P` — `v ≡ 1` at CONSTRAIN's and the depth masks (a
run is unique), `v = P₂` for the product synchroniser. Public entry: `structure.Weighting.of_synchroniser` (the run
weighting) and its `product(priced).size_total()`. Oracle: `𝔼|τ|` of the pricing, and the run weights read on
enumerated derivations (≤ 1). NARROWER than the clause: from the start copy, on battery shapes.
"""

import numpy as np
import pytest

import scfg
from grammars import branching, chain, expression, mutual, right_linear
from scfg.structure import Weighting
from scfg.structure.automaton import SizeWindow
from scfg.structure.automaton_product import product_skeleton, synchronised_skeleton
from scfg.structure.product import Synchronisation

SHAPES = [right_linear, branching, mutual, chain, expression]


def _depth(g, K, mode):
    def kept(copy, p, label):
        if copy[1] == K - 1:
            return len(p.refs) == 0
        return len(p.refs) > 0 or mode == "grow"

    return synchronised_skeleton(
        g, labels=lambda copy: ((p, None) for p in g.rule(copy[0])),
        next=lambda copy, p, label: (copy[1] + 1,) * len(p.refs), kept=kept, start=(g.start, 0),
        copies=[(R, d) for d in range(K) for R in g.rules], name=lambda copy: f"{copy[0]}_d{copy[1]}")


def _self_product(g):
    sync = Synchronisation.identity(g)
    at = {}
    for a, b, _ in sync.pairs:
        p1, p2 = g.production(*a), g.production(*b)
        at.setdefault((p1.rule, p2.rule), []).append((p1, (p2, tuple(range(len(p1.refs))))))
    return synchronised_skeleton(
        g, labels=at.__getitem__, next=lambda copy, p1, label: tuple(label[0].refs[k] for k in label[1]), kept=None,
        start=(g.start, g.start), copies=list(at), name=lambda copy: f"{copy[0]}_x_{copy[1]}")


@pytest.mark.parametrize("make", SHAPES)
def test_run_mass_bound_at_every_instance(make):
    g = make()
    rng = np.random.default_rng(43)
    m = rng.uniform(0.3, 1.7, len(g.productions))
    shares = {R: list(m[g.prod_rule == k] * g.n[k] / m[g.prod_rule == k].sum()) for k, R in enumerate(g.rules)}
    p = g.price(shares=shares)
    size = p.expected_size()
    weightings = []
    for K in (2, 3):
        for mode in ("grow", "full"):
            try:
                weightings.append(Weighting.of_synchroniser(_depth(g, K, mode), g))
            except scfg.errors.Refused:
                pass  # no derivation meets this bound (the refusal of VII.43(b))
    weightings.append(Weighting.of_synchroniser(product_skeleton(g, SizeWindow(2, 6))))
    q = g.price().probabilities
    weightings.append(Weighting.of_synchroniser(_self_product(g), g, label_weight=lambda c, prod, l: q[l[0].key]))
    for w in weightings:
        assert w.product(p).size_total() <= size * (1 + 1e-12)
        for d in scfg.enumerate(p, count=40):
            assert w.run_weight(d) <= 1 + 1e-12
