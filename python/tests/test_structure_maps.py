"""The derivation maps of the structure changes (VII.D2(iii)): forward and back for every change, the bijections
of VII.25(b), VII.26(a), VII.27(a), VII.32(a), VII.33(a), the projections of VII.34(a), the expand
map of VII.7(e), and carrying a corpus."""

import pytest
from structure_oracle import SMALL, attempt, height, productions_with_refs, uses

import scfg
from scfg import Grammar
from scfg.errors import Refused
from scfg.estimation.corpus import Corpus
from scfg.structure import Annotate, Block, HeightAutomaton, Lift, carry_corpus, embed, expand


def _sample(p, n=60, seed=11):
    return p.sample(n, seed=seed)


def _round_trip(change, ds, **options):
    ran = 0
    for d in ds:
        try:
            f = change.forward(d, **options)
        except Refused:
            continue
        assert f.rule == change.priced.grammar.start
        assert change.back(f) == d
        ran += 1
    return ran


@pytest.mark.parametrize("make", SMALL, ids=lambda m: m.__name__)
def test_factor_group_inline_bijections(make):
    """VII.27(a), VII.32(a), VII.33(a): the tree maps are bijections (back ∘ forward = id on `G`, and on
    `G′` forward ∘ back = id); a factoring adds one node per use of `p`, a grouping one per grouped use, an
    inlining (`X ≠ R`) removes one per use of `p`."""
    p = make().price()
    ds = _sample(p)
    for q in productions_with_refs(p.grammar)[:3]:
        f = p.factor(q.key, [0])
        g_ = attempt(lambda: p.group(q.rule, [0, 1])) if len(p.grammar.rule(q.rule)) >= 2 else None
        i = p.inline(q.key, 0)
        for d in ds:
            assert f.back(f.forward(d)) == d and i.back(i.forward(d)) == d
            assert f.forward(d).size == d.size + uses(d, q.key)
            if q.refs[0] != q.rule:
                assert i.forward(d).size == d.size - uses(d, q.key)
            if g_ is not None:
                assert g_.back(g_.forward(d)) == d
                assert g_.forward(d).size == d.size + uses(d, (q.rule, 0)) + uses(d, (q.rule, 1))
        for change in (f, i) + ((g_,) if g_ is not None else ()):
            for t in _sample(change.priced, 30, seed=2):
                assert change.forward(change.back(t)) == t


@pytest.mark.parametrize("make", SMALL, ids=lambda m: m.__name__)
def test_relabelling_maps(make):
    """Forgetting copies, values, depths and masks (VII.4(a),(b), VII.26(a), the mask's inclusion): back ∘
    forward is the identity wherever forward is defined, node counts kept."""
    p = make().price()
    ds = _sample(p)
    g = p.grammar
    for A in g.rules[1:]:
        dup = p.duplicate(A, "parent")
        assert _round_trip(dup, ds) == len(ds)
        ann = Annotate({A: 2}).apply(p)
        assert _round_trip(ann, ds, label=lambda n: 1 + n.size % 2) == len(ds)
    for K in (2, 4):
        change = attempt(lambda: p.depth_limit(K))
        if change is None:
            continue
        ran = _round_trip(change, ds)
        assert ran == sum(1 for d in ds if height(d) <= K)
        for t in _sample(change.priced, 30, seed=4):
            assert height(change.back(t)) <= K and change.back(t).size == t.size
    for q in g.productions:
        change = attempt(lambda: p.mask([q.key]))
        if change is not None:
            assert _round_trip(change, ds) == sum(1 for d in ds if not uses(d, q.key))


@pytest.mark.parametrize("make", SMALL, ids=lambda m: m.__name__)
def test_constrain_bijection(make):
    """VII.25(b): forgetting states below the fresh root is a bijection onto the accepted derivations,
    adding one node; the forward map is the run of states."""
    p = make().price()
    change = attempt(lambda: p.constrain(HeightAutomaton(4)))
    if change is None:
        pytest.skip("refused")
    ds = _sample(p)
    assert _round_trip(change, ds) == sum(1 for d in ds if height(d) <= 4)
    for t in _sample(change.priced, 30, seed=6):
        d = change.back(t)
        assert d.size == t.size - 1 and change.forward(d) == t


def test_product_projections():
    """VII.34(a): the two projections of a product derivation are a synchronised pair, and the pair maps back."""
    g = Grammar.from_text('s -> A s | "x"\nA -> "a" | "b"')
    p = g.price()
    change = scfg.product(p, p)
    for t in _sample(change.priced, 30, seed=8):
        d1, d2 = change.back(t)
        assert d1.size == d2.size == t.size
        assert change.forward((d1, d2)) == t
    d = p.sample(seed=1)
    other = next(e for e in p.sample(50, seed=2) if e != d)
    with pytest.raises(Refused):
        change.forward((d, other))


def test_union_and_merge_maps():
    """A union prepends its root (VII.24(c)); a merge's tree map is a bijection node for node (VII.12(b))."""
    p = Grammar.from_text('s -> A B\nA -> "a" A | "b"\nB -> "a" B | "b"').price()
    second = Grammar.from_text('T -> "c" T | "d"').price()
    u = scfg.union(p, second)
    for d in _sample(p, 30):
        t = u.forward(d)
        assert t.size == d.size + 1 and u.back(t) == d
    for t in _sample(u.priced, 30, seed=3):
        assert u.back(t).size == t.size - 1
    m = p.merge()
    assert m.priced.grammar.rules != p.grammar.rules
    for d in _sample(p, 40):
        t = m.forward(d)
        assert t.size == d.size and m.back(t) == d
    undo = m.undo()
    for t in _sample(m.priced, 20, seed=5):
        assert undo.back(undo.forward(t)) == t


def test_lift_expand_and_embed():
    """VII.7(e): `ex_ℬ` is onto (`expand ∘ embed = id`), a bijection on block-free derivations, and
    many-to-one once a lifted production is used; a chain lift expands to base fragments."""
    p = Grammar.from_text('expr -> expr "+" term | term\nterm -> "x" | "(" expr ")"').price()
    d = next(d for d in p.sample(200, seed=4) if d.size >= 5)
    first = Lift(Block.from_derivation(d, depth=1)).apply(p)
    for e in _sample(p, 40):
        assert expand(first, embed(first, e)) == e
    seen = {}
    for t in _sample(first.priced, 200, seed=9):
        seen.setdefault(expand(first, t), set()).add(t)
    assert any(len(v) > 1 for v in seen.values())
    chained = Lift(Block.from_derivation(first.priced.sample(seed=1), depth=1), through=first).apply(first.priced)
    for t in _sample(chained.priced, 40, seed=12):
        base = chained.back(t)
        assert all(n.production.key in {q.key for q in p.grammar.productions} for n in base.nodes())


def test_steps_and_corpus():
    """A composite's map is its steps' (VII.D23); a corpus is carried along the forward map, weights kept
    (VII.D2(iii)); binarization's chain carries every derivation to one with at most two children per node."""
    p = Grammar.from_text('s -> A B "k" A | "x"\nA -> "a" | "b"\nB -> "c" | "d"').price()
    chain = scfg.structure.binarize(p)
    corpus = Corpus(_sample(p, 25), [1.0 + k % 3 for k in range(25)])
    carried = carry_corpus(chain, corpus)
    assert carried.omega == corpus.omega
    for d, t in zip(corpus.derivations, carried.derivations):
        assert chain.back(t) == d
    assert all(len(q.refs) <= 2 for q in chain.priced.grammar.productions)
    assert carry_corpus(chain, list(corpus.derivations)) == carried.derivations
