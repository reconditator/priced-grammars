"""G33 -- the program's merge: bisimulation merge of twin rules, derivation set preserved node for node, pricing transported.

Guarantee G33 (quoted):

    "The program's merge identifies rules that have the same productions up to the relabelling (a bisimulation
    merge, with the production map the program supplies); it preserves the derivation set, node for node, and the
    pricing transports exactly at share-consistent shares (equal shares included) wherever the charge pulls back:
    under the carried charge at every merge; under the re-based charge the charge carries when the merge fuses no
    components (merge invariance), and otherwise the re-based charge is solved anew."

(VII.12(a)-(d), VII.8(a),(b), VII.D6, VII.D21.)

Oracles: my enumerator of the derivations of both grammars; my own fixed point and pricing output; the node map
read from the change's production correspondence (old production -> its image) used ONLY to relabel nodes, all
claims about it (injective, onto, node count, law) checked by me; my own SCC shape and component radii.
Hand-built twin grammars (`l4twins.py`) with random shared costs and share-consistent random shares: acyclic twins,
cyclic twins that fuse two components, VII.8(b)'s `A -> A B | a`, `B -> B B | a`, two classes merged at once, three
twins, a mutual pair of classes; plus duplicate-then-merge on every battery shape.

Checked:
  * Γ̄ = Γ̄' o pi, Γ̄(·) = Γ̄'(·) o pi, P(p|R) = P'(pi p | pi R) at share-consistent shares (random and equal);
  * the derivation map is a bijection preserving node counts and the law derivation by derivation;
  * the program's `tree_map` carries sampled derivations into the merged grammar with the same size and probability;
  * REFUSED: rules that are not twins (different data, or no relabelled equal), and VII.12(d)'s witness
    (A -> D, B -> E E: Γ̄ = 12/5 and row (3/5, 2/5) would be wrong, the merge is refused; bijectivity is load-bearing);
  * VII.8: a merge never lowers the shape, a fusing merge can raise linear to branching (witness), the mean matrix
    is the lumping: rho(M'|C') = the largest fine radius; a merge fusing no components preserves every shape;
  * the re-based charge: a merge fusing no components carries the pricing under a generic component-supplied family;
    a merge that fuses components re-solves (safe, no carry claimed).
"""

import l4families as F
import l4oracle as L
import l4twins as T
import numpy as np
import oracle as O
import pytest
from l1oracle import sig

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import tree_map

NAMES = list(T.CASES)
ids = [f.__name__ for f in BATTERY]


def image_map(change):
    """old production key -> new production key (the production map pi), from the correspondence."""
    out = {}
    for new, olds in dict(change.correspondence).items():
        for o in olds:
            out[o] = new
    return out


def relabel(d, im):
    k = im[(d[0], d[1])]
    return (k[0], k[1], tuple(relabel(c, im) for c in d[2]))


@pytest.mark.parametrize("name", NAMES)
@pytest.mark.parametrize("equal", [True, False], ids=["equal", "random"])
def test_merge_preserves_derivations_and_transports_pricing(name, equal):
    for seed in (1, 2, 3):
        g, shares, classes = T.build(name, seed, equal=equal, spread=1.4)
        p = g.price(shares=shares)
        c = p.merge(classes)
        r = c.priced
        L.check_pricing(r)
        gm = r.grammar
        im = image_map(c)
        gam, m, gbar, gbar_prod, P = L.arrays(p)
        gam2, m2, gbar2, gbar_prod2, P2 = L.arrays(r)
        pold, pnew = L.pindex(g), L.pindex(gm)
        for o, n in im.items():
            assert gam2[pnew[n]] == pytest.approx(gam[pold[o]], rel=1e-12), "the family charges an image as each preimage"
            assert gbar_prod2[pnew[n]] == pytest.approx(gbar_prod[pold[o]], rel=1e-9), "Γ̄(·) = Γ̄'(·) o pi"
            assert P2[pnew[n]] == pytest.approx(P[pold[o]], rel=1e-9), "P(p|R) = P'(pi p | pi R)"
            assert gbar2[gm.rules.index(n[0])] == pytest.approx(gbar[g.rules.index(o[0])], rel=1e-9), "Γ̄ = Γ̄' o pi"
        N = L.choose_N(g, cap=1500, nmax=11)
        old_ds = L.derivations(g, N)
        imgs = [relabel(d, im) for d in old_ds]
        new_ds = L.derivations(gm, N)
        assert len(set(imgs)) == len(imgs), "the tree map must be injective"
        assert set(imgs) == set(new_ds), "the derivation set is preserved, node for node"
        for d, i in zip(old_ds, imgs):
            assert L.size_of(d) == L.size_of(i)
            assert L.prob(i, P2, pnew) == pytest.approx(L.prob(d, P, pold), rel=1e-9)


@pytest.mark.parametrize("name", NAMES)
def test_program_tree_map_carries_sampled_derivations(name):
    g, shares, classes = T.build(name, 4, spread=1.2)
    p = g.price(shares=shares)
    c = p.merge(classes)
    pold, pnew = L.pindex(g), L.pindex(c.priced.grammar)
    P, P2 = p.probabilities.array, c.priced.probabilities.array
    for d in p.sample(40, seed=3):
        e = tree_map(c, d)
        sd, se = sig(d), sig(e)
        assert L.valid(c.priced.grammar, se)
        assert L.size_of(sd) == L.size_of(se)
        assert L.prob(se, P2, pnew) == pytest.approx(L.prob(sd, P, pold), rel=1e-9)
        assert se == relabel(sd, image_map(c))  # the tree map is the relabelling through the image map


@pytest.mark.parametrize("name", NAMES)
def test_differing_rows_take_equal_shares_and_pricing_need_not_transport(name):
    """VII.D20: a class whose members' rows differ takes equal shares; there the pricing does not transport (the
    share-consistency hypothesis cannot be dropped): some probability moves."""
    g, shares, classes = T.build(name, 5, spread=1.0)
    rng = np.random.default_rng(9)
    # perturb the second member's row of every class
    sh = {r: list(v) for r, v in shares.items()}
    for cl in classes:
        r = cl[1]
        n = len(sh[r])
        w = np.exp(rng.normal(0, 1.0, n))
        sh[r] = list(w * n / w.sum())
    p = g.price(shares=sh)
    c = p.merge(classes)
    L.check_pricing(c.priced)
    gm = c.priced.grammar
    for cl in classes:
        rows = c.priced.shares.array[[k for k, q in enumerate(gm.productions) if q.rule == image_map(c)[(cl[0], 0)][0]]]
        assert rows == pytest.approx(np.ones(len(rows)), rel=1e-9), "differing rows -> equal shares"
    # and the undo from the record returns the original shares (VII.38(d))
    L.same_priced(p, c.undo().priced)


def test_not_twins_are_refused_and_bijectivity_witness():
    """VII.D6: only twins merge. Different production data, different class profile: refused. VII.12(d): at the unit
    charge and equal shares on `s -> A B, A -> D, B -> E E, D -> d, E -> e` merging {A, B} would give
    `[A] -> D | E E` with Γ̄ = 12/5 and row (3/5, 2/5) while Γ̄(A) = 2, Γ̄(B) = 3: A and B are not twins, so the program
    refuses (bijectivity of the production map is load-bearing); I check the hand-built coarse grammar's numbers."""
    g = scfg.Grammar.from_text('s -> A B\nA -> D\nB -> E E\nD -> "d"\nE -> "e"')
    p = g.price(charge=scfg.UnitCharge())
    assert p.solved_charge.array[g.rules.index("A")] == pytest.approx(2.0)
    assert p.solved_charge.array[g.rules.index("B")] == pytest.approx(3.0)
    with pytest.raises(Refused):
        p.merge([("A", "B")])
    coarse = scfg.Grammar.from_text('s -> A A\nA -> D | E E\nD -> "d"\nE -> "e"').price(charge=scfg.UnitCharge())
    assert coarse.solved_charge.array[1] == pytest.approx(12 / 5, rel=1e-12)
    assert coarse.probabilities.array[1:3] == pytest.approx([3 / 5, 2 / 5], rel=1e-12)
    g2 = scfg.Grammar.from_text('s -> A B\nA -> "x" | "y" [cost=1]\nB -> "x" | "y" [cost=2]')
    with pytest.raises(Refused):
        g2.price().merge([("A", "B")])  # same shape, different production data
    with pytest.raises(Refused):
        g2.price().merge([("A", "B")], ordered=False)
    g3 = scfg.Grammar.from_text('s -> A B\nA -> "x" | "y"\nB -> "x"')
    with pytest.raises(Refused):
        g3.price().merge([("A", "B")])  # different production counts


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_duplicate_then_merge_returns_the_skeleton(make):
    """Merge of the copies undoes a duplication (VII.13(a)): on every battery shape, duplicate a non-start rule by
    `"ref"`, merge the coarsest twins of the result's copies, and the merged grammar's derivations and law are the
    original's (the coarsest merge of the duplicated grammar is the original's coarsest merge)."""
    p = L.priced_random(make(), 3, spread=1.0)
    g = p.grammar
    nonstart = [R for R in g.rules if g.rules[g.start_index] != R]
    if not nonstart:
        pytest.skip("single-rule grammar")
    d = p.duplicate(nonstart[0], "ref")
    m = d.priced.merge()
    ref = p.merge()
    L.same_priced(ref.priced, m.priced)
    # derivation-level: merged-from-duplicate derivations carry the base law
    gm = m.priced.grammar
    N = L.choose_N(gm, cap=1000, nmax=9)
    Pm, Pb = m.priced.probabilities.array, ref.priced.probabilities.array
    t1 = sorted(round(L.prob(x, Pm, L.pindex(gm)), 12) for x in L.derivations(gm, N))
    t2 = sorted(round(L.prob(x, Pb, L.pindex(ref.priced.grammar)), 12) for x in L.derivations(ref.priced.grammar, N))
    assert t1 == t2


KIND = {"acyclic": 0, "linear": 1, "branching": 2}


def kinds(g):
    out = {}
    for c, k in O.components(g):
        for r in c:
            out[g.rules[r]] = KIND[k]
    return out


def comp_radii(g, P):
    M = O.mean_matrix(g, P)
    res = {}
    for c, k in O.components(g):
        res[tuple(g.rules[i] for i in c)] = O.rho(M[np.ix_(c, c)])
    return res


@pytest.mark.parametrize("name", NAMES)
def test_merge_shape_and_radii(name):
    """VII.8(a): never lowers the shape (the image rule's shape is at least each member's); VII.12(b): the mean matrix
    of G' is the lumping, so rho(M'|C') is the largest fine radius over pi^-1(C')."""
    g, shares, classes = T.build(name, 6, spread=1.0)
    p = g.price(shares=shares)
    c = p.merge(classes)
    im = image_map(c)
    k0, k1 = kinds(g), kinds(c.priced.grammar)
    for R in g.rules:
        n = im[(R, 0)][0]
        assert k1[n] >= k0[R], f"{R}: shape lowered by a merge"
    r0 = comp_radii(g, p.probabilities.array)
    r1 = comp_radii(c.priced.grammar, c.priced.probabilities.array)
    for comp, rho in r1.items():
        fine = [v for cc, v in r0.items() if any(im[(R, 0)][0] in comp for R in cc)]
        assert rho == pytest.approx(max(fine), rel=1e-8, abs=1e-12)  # 0 only when every fine radius is 0


def test_fusing_merge_can_raise_linear_to_branching():
    """VII.8(b): `A -> A B | a`, `B -> B B | a` are bisimilar; A's component is linear, the merged rule is branching; the
    pricing is carried under the carried (data) law whether or not components fuse."""
    g = scfg.Grammar.from_text('s -> A\nA -> A B | "a"\nB -> B B | "a"')
    kk = kinds(g)
    assert kk["A"] == 1 and kk["B"] == 2
    p = g.price()
    c = p.merge([("A", "B")])
    assert kinds(c.priced.grammar)[image_map(c)[("A", 0)][0]] == 2
    L.check_pricing(c.priced)
    assert c.priced.solved_charge.array[c.priced.grammar.rules.index("A")] == pytest.approx(p.solved_charge.array[1])


def test_no_fusing_merge_keeps_every_shape_and_carries_rebased_charge():
    """VII.12(c): a merge that fuses no components carries a re-based charge (merge invariance). The two copies of a
    self-looping rule that reference each other form ONE component; merging them fuses none; under a generic
    component-supplied family the pricing at equal shares is carried; the shape of every rule is kept."""
    g = scfg.Grammar.from_text('s -> A | "b"\nA -> A | "a"')
    pf = g.price(charge=F.BelowCharge())
    d = pf.duplicate("A", lambda o: 0 if o.within is None else 1 - o.within)
    assert len(d.priced.grammar.rules) == 3
    m = d.priced.merge()
    assert len(m.priced.grammar.rules) == 2
    assert sorted(kinds(m.priced.grammar).values()) == sorted(kinds(g).values())
    L.same_priced(pf, m.priced)


def test_merge_fusing_components_resolves_under_rebased_family():
    """VII.12(c): a merge that fuses components re-solves a re-based charge: the result
    is a safe priced grammar. Here two cyclic twins under s, charged by the component-reading
    witness family."""
    g = scfg.Grammar.from_text('s -> A B\nA -> A "c" | "t"\nB -> B "c" | "t"')
    p = g.price(charge=F.KComp())
    c = p.merge([("A", "B")])
    L.check_pricing(c.priced)


DIV_MERGES = [
    ('s -> A | "b"\nA -> B | "a"\nB -> A | "a"', [("A", "B")]),
    ('s -> A | "b"\nA -> B B | "a"\nB -> A A | "a"', [("A", "B")]),
    ('s -> A C | "b"\nA -> B | "a"\nB -> A | "a"\nC -> "x" | "y"', [("A", "B")]),
    ('s -> A | "b"\nA -> A "c" | "a" | B\nB -> B "c" | "a" | A', [("A", "B")]),
]


def _fuses_components(g, gm, im):
    """My own check: the rule map pi is a bijection of components (the merge fuses none) or not."""
    comp = lambda gg: {gg.rules[r]: ci for ci, (cc, _) in enumerate(O.components(gg)) for r in cc}  # noqa: E731
    c0, c1 = comp(g), comp(gm)
    img = {}
    for r, ci in c0.items():
        img.setdefault(ci, set()).add(c1[im[(r, 0)][0]])
    onto = {cj for v in img.values() for cj in v}
    injective = len({next(iter(v)) for v in img.values()}) == len(img)
    return not (all(len(v) == 1 for v in img.values()) and injective and len(onto) == len(set(c1.values())))


@pytest.mark.parametrize("text,classes", DIV_MERGES)
def test_rebased_diversity_merge_invariance(text, classes):
    """VII.12(c) at the Diversity instance (IV.2(f): gamma_D = gamma'_D o pi): a merge that fuses no components carries
    the pricing at equal shares -- Γ̄ = Γ̄' o pi, Γ̄(·) = Γ̄'(·) o pi, P(p|R) = P'(pi p | pi R), the charge pulls back; a merge that
    fuses components re-solves (safe)."""
    g = scfg.Grammar.from_text(text)
    p = g.price(charge=scfg.DiversityCharge())
    c = p.merge(classes)
    r = c.priced
    L.check_pricing(r)
    im = image_map(c)
    fuse = _fuses_components(g, r.grammar, im)
    if fuse:
        return
    gamma, m, gbar, gbar_prod, P = L.arrays(p)
    gamma2, m2, gbar2, gbar_prod2, P2 = L.arrays(r)
    gm, pnew = r.grammar, L.pindex(r.grammar)
    for k, q in enumerate(g.productions):
        new = im[(q.rule, q.index)]
        j = pnew[new]
        assert gamma[k] == pytest.approx(gamma2[j], rel=1e-9), "gamma_D = gamma'_D o pi"
        assert P[k] == pytest.approx(P2[j], rel=1e-8)
        assert gbar_prod[k] == pytest.approx(gbar_prod2[j], rel=1e-8)
        assert gbar[g.rules.index(q.rule)] == pytest.approx(gbar2[gm.rules.index(new[0])], rel=1e-8)


def test_diversity_merge_fusing_components_is_safe_and_may_move():
    """A merge that fuses components re-solves the re-based charge: safe (G32); the numbers need not
    be carried. Two cyclic twins under s."""
    g = scfg.Grammar.from_text('s -> A B\nA -> A "c" | "t"\nB -> B "c" | "t"')
    c = g.price(charge=scfg.DiversityCharge()).merge([("A", "B")])
    L.check_pricing(c.priced)
    assert len(c.priced.grammar.rules) == 2
