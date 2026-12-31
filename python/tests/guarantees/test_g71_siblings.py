"""G71 -- siblings are independent under every priced grammar.

Guarantee G71 (quoted):

    "Siblings are independent under every priced grammar: a probability law with positive sibling mutual information is
    the law of no charge and no share vector on the skeleton — a structural obstruction annotation can remove (witness
    VII.31)."

Chapter 4: II.D18 (MI_mu(p; i, j; f, g): the mutual information between f of the sub-derivation at reference i and g of the
sub-derivation at reference j of the first node applying p in an order that visits every node before its descendants -- preorder
or breadth-first -- under mu conditioned on such a node existing; an order that visits children first is excluded),
II.32 (given that a node so selected applies p, the sub-derivations at references i and j are independent, each distributed as
the law from the rule it references; hence MI = 0).

Oracles (independent): (1) EXACT: on finite (acyclic) grammars I build every derivation myself from the skeleton and weight
it by its probability P(tau) = prod_nodes P(p_u|R_u) from my own pricing output; the weighted-corpus MI must be 0 to
roundoff. (2) STATISTICAL: seeded corpora drawn with `PricedGrammar.sample` from every battery shape and EVERY production
with >= 2 references; the plug-in MI of a contingency table with a x b cells has 2 n MI ~ chi^2_{(a-1)(b-1)} under
independence, so the test is `2 n MI < chi2 quantile at 1 - 1e-4`, with n the number of selected nodes and a, b the
observed numbers of distinct values (my own selection of the first preorder / breadth-first node and of the child
values, not the library's). (3) NEGATIVE CONTROLS (the instrument is not blind): a corpus conditioned on equal child
sizes, and a weighted corpus, have MI far above the chi^2 band and equal to the entropy of the child size computed by me.

"Under every priced grammar" is a universal clause: checked on all battery shapes, every production with two or more references, two
orders, three child statistics, several seeded pricings. The VII.31 witness (an annotation removes the deficit) is
`test_vii31_witness_an_annotation_buys_a_dependence_the_skeleton_cannot_express`. The finite-sample test has a false-alarm rate 1e-4 per check
(seeded, hence deterministic). The cut law of a cut pricing (II.27(b)) is checked exactly (finite grammars) and statistically.
"""

import itertools
import math
from collections import Counter, deque

import moracle as X
import numpy as np
import oracle as O
import pytest
from scipy.stats import chi2

import scfg
from scfg import Derivation, Ref, measure


def multi_ref_productions(g):
    """[(rule, index, i, j)] for every production with >= 2 references: the first two references and the first/last pair."""
    out = []
    for pr in g.productions:
        refs = [k for k, s in enumerate(pr.body) if isinstance(s, Ref)]
        if len(refs) >= 2:
            pairs = {(0, 1), (0, len(refs) - 1)}
            for (i, j) in sorted(pairs):
                out.append((pr.rule, pr.index, i, j))
    return out


def first_node(d, rule, index, order):
    if order == "preorder":
        it = d.nodes()
    else:
        def bfs(root):
            q = deque([root])
            while q:
                u = q.popleft()
                yield u
                q.extend(u.children)
        it = bfs(d)
    for u in it:
        if u.production.rule == rule and u.production.index == index:
            return u
    return None


def default_f(c):
    return (c.production.rule, c.production.index)


def mi_plugin(pairs, weights=None):
    w = np.ones(len(pairs)) if weights is None else np.asarray(weights, float)
    tab = Counter()
    for (a, b), x in zip(pairs, w):
        tab[(a, b)] += x
    tot = sum(tab.values())
    pa, pb = Counter(), Counter()
    for (a, b), x in tab.items():
        pa[a] += x
        pb[b] += x
    return sum(x / tot * math.log(x * tot / (pa[a] * pb[b])) for (a, b), x in tab.items())


STATS = {
    "production": (None, None, default_f, default_f),
    "size": (lambda d: min(d.size, 4), lambda d: min(d.size, 4), lambda c: min(c.size, 4), lambda c: min(c.size, 4)),
    "depth_parity": (lambda d: d.size % 2, lambda d: (d.size // 2) % 2, lambda c: c.size % 2, lambda c: (c.size // 2) % 2),
}


# ------------------------------------------------------------------------------- (1) exact on finite grammars
def all_derivations_acyclic(g, rule):
    """Every derivation from `rule` of an acyclic grammar, as library Derivation objects."""
    out = []
    for pr in g.rule(rule):
        kids = [s.name if hasattr(s, "name") else s.rule for s in pr.body if isinstance(s, Ref)]
        pools = [all_derivations_acyclic(g, k) for k in kids]
        for combo in itertools.product(*pools):
            out.append(Derivation(pr, tuple(combo)))
    return out


def my_prob(g, P, d, idx):
    c = np.zeros(len(g.productions))
    for u in d.nodes():
        c[idx[(u.production.rule, u.production.index)]] += 1
    return float(np.exp(c @ np.log(P)))


FINITE = [
    '''S -> A B | "c"
       A -> "a1" | "a2"
       B -> "b1" | "b2" | "b3"''',
    '''S -> A B A | "c" | A A
       A -> "a" | "b" | B
       B -> "x" | "y"''',
    '''S -> T U
       T -> A A | A
       U -> A | A A A
       A -> "a" | "b"''',
]


@pytest.mark.parametrize("text", FINITE)
@pytest.mark.parametrize("seed", range(4))
@pytest.mark.parametrize("order", ["preorder", "breadth-first"])
def test_exact_independence_on_the_full_weighted_law_of_a_finite_grammar(text, seed, order):
    """II.32 exactly: the corpus of ALL derivations weighted by P(tau) (my product formula) has sibling MI = 0 to
    roundoff, at every production with two or more references, every pair of references, for the identity statistic (the whole sub-derivation) and
    the default (the production applied)."""
    g = scfg.Grammar.from_text(text)
    I = X.make(g, seed, equal_shares=bool(seed % 2))
    idx = {(pr.rule, pr.index): i for i, pr in enumerate(g.productions)}
    corpus = all_derivations_acyclic(g, g.rules[g.start_index])
    w = [my_prob(g, I.P, d, idx) for d in corpus]
    assert sum(w) == pytest.approx(1.0, abs=1e-12)
    n_checked = 0
    for rule, index, i, j in multi_ref_productions(g):
        mi_default = measure.sibling_mutual_information(corpus, (rule, index), i, j, weights=w, order=order)
        mi_ident = measure.sibling_mutual_information(corpus, (rule, index), i, j, f=lambda d: d, g=lambda d: d,
                                                      weights=w, order=order)
        mi_text = measure.sibling_mutual_information(corpus, (rule, index), i, j, f=lambda d: d.text,
                                                     g=lambda d: d.size, weights=w, order=order)
        for mi in (mi_default, mi_ident, mi_text):
            assert abs(mi) < 1e-12
        n_checked += 1
    assert n_checked >= 1


def test_exact_independence_also_holds_when_two_references_name_the_same_rule():
    """S -> A A (two references, one rule): the two sub-derivations are i.i.d. from the law of A, so the joint law is a
    product measure and MI is 0 exactly (the references are not exchangeable-confounded)."""
    g = scfg.Grammar.from_text('S -> A A\nA -> "a" | "b" | "c"')
    I = X.make(g, 1)
    idx = {(pr.rule, pr.index): i for i, pr in enumerate(g.productions)}
    corpus = all_derivations_acyclic(g, "S")
    w = [my_prob(g, I.P, d, idx) for d in corpus]
    assert measure.sibling_mutual_information(corpus, ("S", 0), 0, 1, weights=w) == pytest.approx(0.0, abs=1e-13)
    # swapping the roles and the statistics is the same number (symmetry), and it is also 0
    assert measure.sibling_mutual_information(corpus, ("S", 0), 1, 0, f=lambda d: d.text, g=lambda d: d.text,
                                              weights=w) == pytest.approx(0.0, abs=1e-13)


# --------------------------------------------------------------------------- (2) statistical on every shape
@pytest.mark.parametrize("seed", [0, 1])
def test_sibling_independence_in_sampled_corpora_of_every_shape(grammar, seed):
    """II.32: in corpora drawn from priced grammars of every battery shape, the sibling MI of every production with two or more
    references is within the chi^2 null band (2 n MI <= chi2_{dof}(1 - 1e-4)), for three child statistics and both selection
    orders."""
    g = grammar
    prods = multi_ref_productions(g)
    if not prods:
        pytest.skip("no production with two references")
    I = X.make(g, seed, rho_max=0.8, equal_shares=bool(seed))
    p = I.priced()
    corpus = p.sample(15000, seed=np.random.default_rng(1000 + seed))
    checked = 0
    for rule, index, i, j in prods:
        for order in ("preorder", "breadth-first"):
            sel = [(d, first_node(d, rule, index, order)) for d in corpus]
            sel = [(d, u) for d, u in sel if u is not None]
            n = len(sel)
            if n < 200:
                continue
            for name, (fd, gd, fc, gc) in STATS.items():
                pairs = []
                for d, u in sel:
                    # the library reads the i-th / j-th CHILD of the selected node: children are in body order
                    ci, cj = u.children[i], u.children[j]
                    pairs.append((fc(ci), gc(cj)))
                a, b = len({x for x, _ in pairs}), len({y for _, y in pairs})
                got = measure.sibling_mutual_information(corpus, (rule, index), i, j,
                                                         f=fd if fd else None, g=gd if gd else None, order=order)
                mine = mi_plugin(pairs)
                assert got == pytest.approx(mine, abs=1e-9, rel=1e-6)          # the library computes the plug-in MI
                if a > 1 and b > 1:
                    assert 2 * n * got <= chi2.ppf(1 - 1e-4, (a - 1) * (b - 1)), (rule, index, i, j, name, order, n, got)
                checked += 1
    if checked == 0:
        pytest.skip("every production with two or more references was drawn fewer than 200 times")


# ------------------------------------------------------------------------ (3) the instrument is not blind
def test_dependent_corpora_have_positive_mutual_information():
    """Negative control: take derivations from S -> S S | a and keep only those whose root (first preorder S -> S S
    node) has two children of EQUAL size. The conditional law is the law of no priced grammar; the sibling MI of
    (size, size) is then the entropy of the child size, far above the chi^2 band."""
    import grammars as G
    g = G.branching()
    p = g.price()
    corpus = p.sample(30000, seed=np.random.default_rng(5))
    eq = [d for d in corpus if d.rule == "S" and d.production.index == 0 and d.children[0].size == d.children[1].size]
    assert len(eq) > 300
    def f(d):
        return min(d.size, 6)
    got = measure.sibling_mutual_information(eq, ("S", 0), 0, 1, f=f, g=f)
    pairs = [(f(d.children[0]), f(d.children[1])) for d in eq]
    ent = -sum(c / len(eq) * math.log(c / len(eq)) for c in Counter(a for a, _ in pairs).values())
    assert got == pytest.approx(ent, rel=1e-9)               # X = Y: MI = H(X)
    assert got > 0.1
    a = len({x for x, _ in pairs})
    assert 2 * len(eq) * got > 5 * chi2.ppf(1 - 1e-4, (a - 1) ** 2)
    # the same law as a weighted corpus: weight 1 on equal sizes, 1e-6 elsewhere: essentially the same dependent law, the same MI
    w = [1.0 if (d.production.index == 0 and d.children[0].size == d.children[1].size) else 1e-6 for d in corpus
         if d.production.index == 0]
    sub = [d for d in corpus if d.production.index == 0]
    assert measure.sibling_mutual_information(sub, ("S", 0), 0, 1, f=f, g=f, weights=w) == pytest.approx(got, rel=1e-3)


def test_weights_scale_invariance_symmetry_nonnegativity_and_constants():
    import grammars as G
    g = G.ternary()
    p = g.price()
    corpus = p.sample(4000, seed=3)
    def f(d):
        return min(d.size, 3)
    base = measure.sibling_mutual_information(corpus, ("S", 0), 0, 2, f=f, g=f)
    assert base >= 0
    # uniform weights, any scale: the same number
    for c in (1.0, 0.003, 250.0):
        assert measure.sibling_mutual_information(corpus, ("S", 0), 0, 2, f=f, g=f, weights=[c] * len(corpus)) == pytest.approx(base, rel=1e-9, abs=1e-14)
    # symmetric under swapping the references and the statistics
    def g2(d):
        return d.size % 3
    a = measure.sibling_mutual_information(corpus, ("S", 0), 0, 2, f=f, g=g2)
    b = measure.sibling_mutual_information(corpus, ("S", 0), 2, 0, f=g2, g=f)
    assert a == pytest.approx(b, rel=1e-9, abs=1e-14)
    # a constant statistic carries no information
    assert measure.sibling_mutual_information(corpus, ("S", 0), 0, 1, f=lambda d: 0, g=f) == pytest.approx(0.0, abs=1e-14)


def test_the_selection_rule_and_input_errors():
    """II.D18: the order must visit a node before its descendants (preorder, breadth-first); a children-first order is
    excluded; the production must have two references; the references must differ."""
    import grammars as G
    g = G.branching()
    corpus = g.price().sample(50, seed=1)
    with pytest.raises(scfg.InvalidArgument):
        measure.sibling_mutual_information(corpus, ("S", 0), 0, 1, order="postorder")
    with pytest.raises(scfg.InvalidArgument):
        measure.sibling_mutual_information(corpus, ("S", 1), 0, 1)             # S -> a has no references
    with pytest.raises(scfg.InvalidArgument):
        measure.sibling_mutual_information(corpus, ("S", 0), 1, 1)
    with pytest.raises(scfg.ScfgError):
        measure.sibling_mutual_information(corpus, ("nope", 0), 0, 1)


# ------------------------------------------------------------------ the cut law of a cut pricing (II.27(b))
@pytest.mark.parametrize("text", FINITE)
@pytest.mark.parametrize("fam", ["below", "diversity"])
@pytest.mark.parametrize("order", ["preorder", "breadth-first"])
def test_exact_independence_at_the_drawn_law_of_a_cut_pricing(text, fam, order):
    """The corpus of ALL derivations weighted by the cut law of a cut pricing (rows P^cut on the full grammar, my
    product formula) has sibling MI = 0 to roundoff."""
    import l4families as F
    g = scfg.Grammar.from_text(text)
    rng = np.random.default_rng(4)
    p = g.price(charge=F.BelowCharge() if fam == "below" else scfg.DiversityCharge(), shares=O.random_shares(g, rng, 0.7))
    assert p.cut
    P = p.probabilities.array
    idx = {(pr.rule, pr.index): i for i, pr in enumerate(g.productions)}
    corpus = all_derivations_acyclic(g, g.rules[g.start_index])
    w = [my_prob(g, P, d, idx) for d in corpus]
    assert sum(w) == pytest.approx(1.0, abs=1e-12)
    n_checked = 0
    for rule, index, i, j in multi_ref_productions(g):
        for kw in ({}, {"f": lambda d: d, "g": lambda d: d}, {"f": lambda d: d.text, "g": lambda d: d.size}):
            assert abs(measure.sibling_mutual_information(corpus, (rule, index), i, j, weights=w, order=order, **kw)) < 1e-12
        n_checked += 1
    assert n_checked >= 1


@pytest.mark.slow
@pytest.mark.parametrize("fam", ["below", "diversity"])
def test_sibling_independence_in_sampled_corpora_of_a_cut_pricing_of_every_shape(grammar, fam):
    """The statistical arm of II.32 at the cut law of a cut pricing: sampled corpora, every production with two or more references,
    the chi^2 null band, both orders, three statistics."""
    import l4families as F
    g = grammar
    prods = multi_ref_productions(g)
    if not prods:
        pytest.skip("no production with two references")
    p = g.price(charge=F.BelowCharge() if fam == "below" else scfg.DiversityCharge())
    assert p.cut
    corpus = p.sample(15000, seed=np.random.default_rng(2024))
    checked = 0
    for rule, index, i, j in prods:
        for order in ("preorder", "breadth-first"):
            sel = [(d, first_node(d, rule, index, order)) for d in corpus]
            sel = [(d, u) for d, u in sel if u is not None]
            n = len(sel)
            if n < 200:
                continue
            for name, (fd, gd, fc, gc) in STATS.items():
                pairs = [(fc(u.children[i]), gc(u.children[j])) for d, u in sel]
                a, b = len({x for x, _ in pairs}), len({y for _, y in pairs})
                got = measure.sibling_mutual_information(corpus, (rule, index), i, j, f=fd if fd else None,
                                                         g=gd if gd else None, order=order)
                assert got == pytest.approx(mi_plugin(pairs), abs=1e-9, rel=1e-6)
                if a > 1 and b > 1:
                    assert 2 * n * got <= chi2.ppf(1 - 1e-4, (a - 1) * (b - 1)), (rule, index, i, j, name, order, n, got)
                checked += 1
    if checked == 0:
        pytest.skip("every production with two or more references was drawn fewer than 200 times")


def test_vii31_witness_an_annotation_buys_a_dependence_the_skeleton_cannot_express():
    """VII.31 (`PricedGrammars.Book.ChapterVII.witness_annotatedSiblingGrammar_forget_ne_derivationMeasure`): G = `s -> <R><R>`, `R -> a | a'`, annotated by two values at R (the library's `Annotate`).
    The strictly positive law with start row (.45, .05, .05, .45) on (1,1), (1,2), (2,1), (2,2), `R_1` at (.9, .1) and
    `R_2` at (.1, .9) is the pricing of G^V at one share vector at several random charges (my chart read-off, installed
    through the library); forgetting the values (the change's correspondence) gives a law on G's derivations whose
    sibling mutual information at `s`'s production, between the productions at the two children, lies in
    (0.1374, 0.1376) (my own sum and the library's `sibling_mutual_information` on the forgotten weighted corpus), with
    P(a, a) = P(a', a') = .378 and marginals 1/2; every priced grammar on G puts P(a)^2 on (a, a) (II.32), which at the
    marginal 1/2 is .25, so the forgotten law is the pricing of no share vector on G."""
    from scfg.structure import Annotate

    g = scfg.Grammar.from_text('s -> R R\nR -> "a" | "a2"')
    c = Annotate({"R": 2}).apply(g.price())
    gv = c.priced.grammar
    start = {("R_1", "R_1"): 0.45, ("R_1", "R_2"): 0.05, ("R_2", "R_1"): 0.05, ("R_2", "R_2"): 0.45}
    row = {"R_1": (0.9, 0.1), "R_2": (0.1, 0.9)}
    mu = np.array([start[tuple(x.name for x in q.body)] if q.rule == "s" else row[q.rule][q.index]
                   for q in gv.productions])
    rng = np.random.default_rng(31)
    for _ in range(3):
        gamma = O.random_charge(gv, rng, 0.2, 5.0)
        m = O.read_off(gv, gamma, mu)
        assert m is not None
        assert gv.price(charge=gamma, shares=m).probabilities.array == pytest.approx(mu, rel=1e-9)
    # forget the values: (production at child 0, production at child 1) of G, summed over the annotated derivations
    corr = dict(c.correspondence)
    joint = Counter()
    for k, q in enumerate(gv.productions):
        if q.rule != "s":
            continue
        left, right = (x.name for x in q.body)
        for x in range(2):
            for y in range(2):
                joint[(corr[(left, x)][0][1], corr[(right, y)][0][1])] += mu[k] * row[left][x] * row[right][y]
    assert joint[(0, 0)] == pytest.approx(0.378, abs=1e-12) and joint[(1, 1)] == pytest.approx(0.378, abs=1e-12)
    marg = [joint[(0, 0)] + joint[(0, 1)], joint[(1, 0)] + joint[(1, 1)]]
    assert marg == pytest.approx([0.5, 0.5], abs=1e-12)
    mi = sum(v * math.log(v / (marg[a] * marg[b])) for (a, b), v in joint.items())
    assert 0.1374 < mi < 0.1376
    # the library's reading on the forgotten law as a weighted corpus of G's four derivations
    s0 = g.production("s", 0)
    leaf = [g.production("R", 0), g.production("R", 1)]
    keys = list(joint)
    corpus = [Derivation(s0, (Derivation(leaf[a], ()), Derivation(leaf[b], ()))) for (a, b) in keys]
    got = measure.sibling_mutual_information(corpus, ("s", 0), 0, 1, weights=[joint[k] for k in keys])
    assert got == pytest.approx(mi, rel=1e-9)
    # no priced grammar on G has it: every one puts P(a)^2 on (a, a); with the marginal 1/2 that is .25, not .378
    # (II.32 at every priced grammar on G is the rest of this file)
    assert joint[(0, 0)] - marg[0] ** 2 > 0.1
