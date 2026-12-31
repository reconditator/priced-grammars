"""`structure.Weighting.of_synchroniser`, the run weighting of a synchronised grammar, and the run-mass size
bound of VII.43(c) at its four instances (Lean PricedGrammars.Book.ChapterVII.sizeTotal_carry_mul_door, PricedGrammars.Book.ChapterVII.transitionMask_runMass_le_one, PricedGrammars.Book.ChapterVII.depthMask_runMass_le_one,
PricedGrammars.Book.ChapterVII.fullMask_runMass_le_one, PricedGrammars.Book.ChapterVII.tsum_synced_chart_prob_le_one).

Each instance builds its synchronised grammar with the package's one construction (`synchronised_skeleton`, or
CONSTRAIN's `product_skeleton`); the run weight `W(τ)` is the sum over the runs on `τ` of the label weights' products,
checked against the run mass read directly (the derivation evaluated, its height, its synchronised partners), and the
size-weighted total of `P·v` from the start copy is at most `P`'s expected size.
"""

import itertools

import pytest

import scfg
from scfg import measure
from scfg.derivation import Derivation
from scfg.errors import InvalidArgument, WrongType
from scfg.structure import Weighting
from scfg.structure.automaton import SizeWindow
from scfg.structure.automaton_product import product_skeleton, synchronised_skeleton
from scfg.structure.product import Synchronisation

GRAMMAR = scfg.Grammar.from_text('S -> S S | "a" S | "b"')


def _upto(g, rule, h):
    """Every derivation from `rule` of height at most `h`."""
    if h <= 0:
        return []
    out = []
    for prod in g.rule(rule):
        kids = [_upto(g, r, h - 1) for r in prod.refs]
        for choice in itertools.product(*kids):
            out.append(Derivation(prod, tuple(choice)))
    return out


def _height(d) -> int:
    return 1 + max((_height(c) for c in d.children), default=0)


def _leaf_depths(d, depth=0):
    if not d.children:
        yield depth
    for c in d.children:
        yield from _leaf_depths(c, depth + 1)


def _depth_synchroniser(g, K, mode):
    """The state synchroniser over the depths `d < K` at the depth mask (`grow`) or the full mask, from `(s, 0)`, as
    `DepthLimit.skeleton` builds it."""
    def kept(copy, p, label):
        if copy[1] == K - 1:
            return len(p.refs) == 0
        return len(p.refs) > 0 or mode == "grow"

    return synchronised_skeleton(
        g, labels=lambda copy: ((p, None) for p in g.rule(copy[0])),
        next=lambda copy, p, label: (copy[1] + 1,) * len(p.refs), kept=kept, start=(g.start, 0),
        copies=[(R, d) for d in range(K) for R in g.rules], name=lambda copy: f"{copy[0]}_d{copy[1]}")


@pytest.mark.parametrize("K", [2, 3, 4])
def test_depth_grow_runs_are_unique(K):
    """VII.43(c), the depth limit: `W(τ) = [height(τ) ≤ K]` (one run at most), and the size-weighted total from `(s, 0)`
    is `Σ_{height ≤ K} |τ| P(τ) ≤ 𝔼|τ|`."""
    p = GRAMMAR.price(shares={"S": [0.6, 0.9, 1.5]})
    w = Weighting.of_synchroniser(_depth_synchroniser(GRAMMAR, K, "grow"), GRAMMAR)
    assert not w.offered
    for d in scfg.enumerate(p, count=200):
        assert w.run_weight(d) == (1.0 if _height(d) <= K else 0.0)
    total = 0.0
    for d in _upto(GRAMMAR, "S", K):
        assert w.run_weight(d) == 1.0
        total += d.size * measure.derivation_probability(p, d)
    size = w.product(p).size_total()
    assert size == pytest.approx(total, rel=1e-10)
    assert size <= p.expected_size()


@pytest.mark.parametrize("K", [2, 3, 4])
def test_depth_full_runs_are_unique(K):
    """VII.43(c), the full depth limit: `W(τ) = [every leaf at depth K − 1]` (one run at most), size total below
    `𝔼|τ|`."""
    p = GRAMMAR.price(shares={"S": [0.6, 0.9, 1.5]})
    w = Weighting.of_synchroniser(_depth_synchroniser(GRAMMAR, K, "full"), GRAMMAR)
    for d in scfg.enumerate(p, count=200):
        assert w.run_weight(d) == (1.0 if set(_leaf_depths(d)) == {K - 1} else 0.0)
    total = 0.0
    for d in _upto(GRAMMAR, "S", K):
        full = set(_leaf_depths(d)) == {K - 1}
        assert w.run_weight(d) == (1.0 if full else 0.0)
        total += d.size * measure.derivation_probability(p, d) * full
    size = w.product(p).size_total()
    assert size == pytest.approx(total, rel=1e-10) and size <= p.expected_size()


@pytest.mark.parametrize("window", [(1, 1), (2, 5), (3, 7)])
def test_constrain_runs_are_unique(window):
    """VII.43(c), CONSTRAIN: on CONSTRAIN's synchronised grammar (the state synchroniser at its transition kept set,
    under the fresh start) `W(τ) = [τ accepted]`; the size total equals the 0/1 weighting's and is below `𝔼|τ|`."""
    p = GRAMMAR.price(shares={"S": [0.4, 0.8, 1.8]})
    automaton = SizeWindow(*window)
    w = Weighting.of_synchroniser(product_skeleton(GRAMMAR, automaton))
    for d in scfg.enumerate(p, count=200):
        assert w.run_weight(d) == (1.0 if window[0] <= d.size <= window[1] else 0.0)
    size = w.product(p).size_total()
    assert size == pytest.approx(Weighting.of_automaton(automaton).product(p).size_total(), rel=1e-12)
    assert size <= p.expected_size()


G1 = scfg.Grammar.from_text('S -> "a" S | S S | "b"')
G2 = scfg.Grammar.from_text('T -> "c" T | T T | "d" | "e"')
SYNC = Synchronisation([(("S", 0), ("T", 0)), (("S", 1), ("T", 1), (1, 0)), (("S", 2), ("T", 2)), (("S", 2), ("T", 3))])


def _product_synchroniser():
    """The product synchroniser of `SYNC` (labels `(p₂, σ)` of `p₁` at `(R₁, R₂)`), as `GrammarProduct.built` builds it."""
    at = {}
    for a, b, sigma in SYNC.pairs:
        p1, p2 = G1.production(*a), G2.production(*b)
        sigma = tuple(range(len(p1.refs))) if sigma is None else sigma
        at.setdefault((p1.rule, p2.rule), []).append((p1, (p2, sigma)))
    return synchronised_skeleton(
        G1, labels=at.__getitem__, next=lambda copy, p1, label: tuple(label[0].refs[k] for k in label[1]), kept=None,
        start=(G1.start, G2.start), copies=list(at), name=lambda copy: f"{copy[0]}_x_{copy[1]}")


@pytest.mark.parametrize("shares2", [[0.7, 1.1, 1.6, 0.6], [1.0, 1.0, 1.0, 1.0], [0.2, 0.3, 3.0, 0.5]])
def test_product_run_mass_at_the_second_law(shares2):
    """VII.43(c), PRODUCT: at `v = P₂(p₂|R₂)` the run mass on `τ₁` is `Σ_{τ₂ synced} P₂(τ₂)
    = P₂(cT)^{#a} P₂(TT)^{#SS} (P₂(d) + P₂(e))^{#b} ≤ 1`, and the size total of `P₁·v` is below `𝔼_{P₁}|τ|`."""
    p1 = G1.price(shares={"S": [1.2, 0.5, 1.3]})
    p2 = G2.price(shares={"T": shares2})
    q = p2.probabilities
    w = Weighting.of_synchroniser(_product_synchroniser(), G1,
                                  label_weight=lambda copy, p, label: q[label[0].key])
    for d in scfg.enumerate(p1, count=150):
        uses = [n.production.index for n in d.nodes()]
        expected = q[("T", 0)] ** uses.count(0) * q[("T", 1)] ** uses.count(1) * (q[("T", 2)] + q[("T", 3)]) ** uses.count(2)
        assert w.run_weight(d) == pytest.approx(expected, rel=1e-12)
        assert w.run_weight(d) <= 1
    prod = w.product(p1)
    assert prod.size_total() <= p1.expected_size()
    assert prod.total <= 1 + 1e-12


def test_refusals():
    with pytest.raises(WrongType):
        Weighting.of_synchroniser(GRAMMAR)
    with pytest.raises(InvalidArgument):
        Weighting.of_synchroniser(_depth_synchroniser(GRAMMAR, 2, "grow"))  # the source grammar is needed
    with pytest.raises(InvalidArgument):
        Weighting.of_synchroniser(_depth_synchroniser(GRAMMAR, 2, "grow"), GRAMMAR, start=7)
