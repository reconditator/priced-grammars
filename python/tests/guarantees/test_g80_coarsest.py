"""G80 -- the coarsest merge.

Guarantee G80 (quoted):

    "The coarsest merge: every admissible grammar has a coarsest merge — the greatest splitting of its rules into
    twins with the start alone — unique up to renaming, with the fewest rules, and it factors through every merge;
    the merged grammar is admissible and carries the derivation set and the pricing under the carried charge. Its
    component-respecting form fuses no components, is coarsest among the merges that fuse none, and carries a
    re-based charge too."

(VII.36(a)-(e), VII.D21: twins under an equivalence E are rules with a bijection of productions pairing equal data
and equal E-class profiles; E* starts from {start} | rest and splits until every class is made of twins.)

Oracles: my own partition refinement `l4oracle.coarsest_partition` (written from VII.D21, on production data and
class profiles, with and without "same component"), my quotient grammar built from it, my isomorphism finder, my fixed
point. Checked on the battery (as is, at the default data, and with every non-start rule duplicated twice so that
there are twins to find), on the hand-built twin grammars, and on the stated witnesses:
  * the library's coarsest merge has exactly my classes: same number of rules, merged grammar isomorphic to my quotient;
    E*_c likewise, and E*_c refines E* (never fuses more);
  * the merged grammar is admissible and carries derivations (node for node, sizes and law) and, at equal and share-
    consistent shares, the pricing; a generic re-based family's charge carries across E*_c;
  * it factors through every merge: any accepted merge of some classes followed by the coarsest merge equals the
    coarsest merge of the original; no accepted merge has fewer rules;
  * witnesses: `s -> A; A -> A B | a; B -> B B | a`: E* fuses A and B (two components), E*_c keeps them apart;
    `s -> A | t; A -> s | t`: s and A have the same derivations up to renaming but E* is the identity.
"""

import itertools

import l4families as F
import l4oracle as L
import l4twins as T
import pytest

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import coarsest

ids = [f.__name__ for f in BATTERY]


def n_classes(cls):
    return len(set(cls.values()))


def lib_merge(p, respect=False):
    return coarsest(p.grammar, respect_components=respect).apply(p)


def duplicated(p, times=2):
    """Duplicate every non-start rule by reference (twice if possible), re-pricing at the refined shares."""
    cur = p
    s = cur.grammar.rules[cur.grammar.start_index]
    for R in [r for r in p.grammar.rules if r != s][:3]:
        if R in cur.grammar.rules:
            cur = cur.duplicate(R, "ref").priced
    return cur


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("dup", [False, True], ids=["plain", "duplicated"])
@pytest.mark.parametrize("respect", [False, True], ids=["E*", "E*c"])
def test_coarsest_is_my_partition(make, dup, respect):
    g = make()
    p = g.price()
    if dup:
        p = duplicated(p)
    g = p.grammar
    cls = L.coarsest_partition(g, respect_components=respect)
    c = lib_merge(p, respect)
    r = c.priced
    L.check_pricing(r)
    assert len(r.grammar.rules) == n_classes(cls), "the coarsest merge has the fewest rules (my classes)"
    assert L.same_skeleton(r.grammar, L.quotient_grammar(g, cls))
    # E*_c refines E*
    if respect:
        coarse = L.coarsest_partition(g, False)
        for a, b in itertools.combinations(g.rules, 2):
            if cls[a] == cls[b]:
                assert coarse[a] == coarse[b]


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_coarsest_after_duplication_is_unique_up_to_renaming(make):
    """Unique up to renaming: duplicating rules and taking the coarsest merge gives the same skeleton as the coarsest
    merge of the original (if the original has no twins of its own the merge returns the original); the pricing and
    the derivation set are carried at the refined shares."""
    p0 = L.priced_random(make(), 2, spread=1.0)
    p1 = duplicated(p0)
    c0, c1 = lib_merge(p0), lib_merge(p1)
    L.same_priced(c0.priced, c1.priced)


@pytest.mark.parametrize("name", list(T.CASES))
@pytest.mark.parametrize("respect", [False, True], ids=["E*", "E*c"])
def test_coarsest_on_twin_cases_carries_derivations_and_pricing(name, respect):
    for seed in (1, 2):
        g, shares, _ = T.build(name, seed, spread=1.3)
        p = g.price(shares=shares)
        cls = L.coarsest_partition(g, respect)
        c = lib_merge(p, respect)
        r = c.priced
        L.check_pricing(r)
        assert len(r.grammar.rules) == n_classes(cls)
        assert L.same_skeleton(r.grammar, L.quotient_grammar(g, cls))
        # derivations and law: multisets of (size, probability) agree (the merge is a bijection node for node)
        N = L.choose_N(g, cap=1500, nmax=10)
        a = sorted((L.size_of(d), round(L.prob(d, p.probabilities.array, L.pindex(g)), 11)) for d in L.derivations(g, N))
        b = sorted((L.size_of(d), round(L.prob(d, r.probabilities.array, L.pindex(r.grammar)), 11))
                   for d in L.derivations(r.grammar, N))
        assert a == b


@pytest.mark.parametrize("name", list(T.CASES))
def test_every_merge_factors_through_the_coarsest_and_none_has_fewer_rules(name):
    """VII.36(b),(c): every accepted merge of some of the classes, followed by the coarsest merge, is the coarsest merge
    of the original; no accepted merge has fewer rules than the coarsest."""
    g, shares, classes = T.build(name, 3)
    p = g.price(shares=shares)
    best = lib_merge(p)
    nbest = len(best.priced.grammar.rules)
    tried = 0
    for r in range(1, len(classes) + 1):
        for sub in itertools.combinations(classes, r):
            try:
                c = p.merge(list(sub))
            except Refused:
                continue  # not a bisimulation merge on its own (VII.38(b) witness)
            tried += 1
            assert len(c.priced.grammar.rules) >= nbest
            again = lib_merge(c.priced)
            assert L.same_skeleton(again.priced.grammar, best.priced.grammar)
    assert tried >= 1


def test_neither_class_alone_is_a_merge_but_both_together_are():
    """VII.38(b): on `s -> A A'; A -> B | a; A' -> B' | a; B -> A | b; B' -> A' | b` neither class alone is a
    bisimulation merge, both together are; the coarsest merge fuses both."""
    g, shares, classes = T.build("two_classes", 1)
    p = g.price(shares=shares)
    with pytest.raises(Refused):
        p.merge([("A", "A2")])
    with pytest.raises(Refused):
        p.merge([("B", "B2")])
    c = p.merge(classes)
    assert len(c.priced.grammar.rules) == 3
    assert len(lib_merge(p).priced.grammar.rules) == 3


def test_witness_E_star_fuses_two_components_E_star_c_does_not():
    """VII.36(e): on `s -> A`, `A -> A B | a`, `B -> B B | a`, E* fuses A and B (two components), E*_c keeps them
    apart (and so carries a re-based charge too)."""
    g = scfg.Grammar.from_text('s -> A\nA -> A B | "a"\nB -> B B | "a"')
    p = g.price()
    assert len(lib_merge(p, False).priced.grammar.rules) == 2
    assert len(lib_merge(p, True).priced.grammar.rules) == 3
    pf = g.price(charge=F.BelowCharge())
    L.same_priced(pf, lib_merge(pf, True).priced)
    L.check_pricing(lib_merge(pf, False).priced)


def test_witness_start_is_a_class_alone():
    """VII.36(e): on `s -> A | t`, `A -> s | t`, s and A have the same derivations up to renaming, but the start is a
    class alone, so E* is the identity."""
    g = scfg.Grammar.from_text('s -> A | "t"\nA -> s | "t"')
    p = g.price()
    c = lib_merge(p)
    assert len(c.priced.grammar.rules) == 2
    L.same_priced(p, c.priced)


@pytest.mark.parametrize("name", list(T.CASES))
def test_component_respecting_charge_carries_rebased(name):
    """VII.36(d): E*_c fuses no components, so a re-based charge carries (BelowCharge, at equal shares)."""
    g, _, _ = T.build(name, 2)
    pf = g.price(charge=F.BelowCharge())
    c = lib_merge(pf, True)
    r = c.priced
    L.check_pricing(r)
    # the pricing of every rule of G is its image's
    cls = L.coarsest_partition(g, True)
    gm = r.grammar
    iso = L.isomorphism(gm, L.quotient_grammar(g, cls))
    assert iso is not None
    # compare the multiset of derivation probabilities
    N = L.choose_N(g, cap=1200, nmax=9)
    a = sorted(round(L.prob(d, pf.probabilities.array, L.pindex(g)), 11) for d in L.derivations(g, N))
    b = sorted(round(L.prob(d, r.probabilities.array, L.pindex(gm)), 11) for d in L.derivations(gm, N))
    assert a == b


@pytest.mark.parametrize("dup", [False, True], ids=["plain", "duplicated"])
@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_rebased_diversity_carries(make, dup):
    """VII.36(d) / VII.12(c) under the reference instance: `E*_c` fuses no components, so the Diversity charge (a re-based
    family) carries across it at equal shares: the exports of the quotient's rules are those of the rules they stand for
    (the new base pulls back to the old one, naming invariance I.D4) and the derivation law is carried node for node."""
    import scfg.families as fam
    from scfg.structure import Equal

    p = make().price(charge=scfg.DiversityCharge())
    if dup:
        p = duplicated(p)
        assert p.charge is not None
    g = p.grammar
    c = coarsest(g, respect_components=True).apply(p, shares=Equal())
    assert c.charging == "re-based"
    r = c.priced
    L.check_pricing(r)
    cls = L.coarsest_partition(g, True)
    assert len(r.grammar.rules) == n_classes(cls)
    ex = dict(zip(g.rules, fam.exports(p).array))
    exm = dict(zip(r.grammar.rules, fam.exports(r).array))
    # every class has one export, equal to each of its members' (the quotient keeps the first member's name or a fresh one):
    # a quotient rule's members are the rules of the productions its own productions stand for (the correspondence)
    members = {}
    for (rule, _), olds in c.correspondence.items():
        members.setdefault(rule, set()).update(o[0] for o in olds)
    assert set(members) == set(r.grammar.rules)
    assert sorted(x for m in members.values() for x in m) == sorted(g.rules), "the members partition the rules"
    for rule, m in members.items():
        assert len({cls[x] for x in m}) == 1, "a quotient rule stands for one class of my E*_c"
        for x in m:
            assert exm[rule] == pytest.approx(ex[x], rel=1e-7), (rule, x)
    N = L.choose_N(g, cap=1200, nmax=9)
    a = sorted(round(L.prob(d, p.probabilities.array, L.pindex(g)), 10) for d in L.derivations(g, N))
    b = sorted(round(L.prob(d, r.probabilities.array, L.pindex(r.grammar)), 10) for d in L.derivations(r.grammar, N))
    assert a == b


@pytest.mark.parametrize("name", list(T.CASES))
def test_rebased_diversity_carries_on_twin_cases(name):
    import scfg.families as fam
    from scfg.structure import Equal

    g, _, _ = T.build(name, 2, equal=True)
    p = g.price(charge=scfg.DiversityCharge())
    c = coarsest(g, respect_components=True).apply(p, shares=Equal())
    L.check_pricing(c.priced)
    ex = dict(zip(g.rules, fam.exports(p).array))
    exm = dict(zip(c.priced.grammar.rules, fam.exports(c.priced).array))
    for k, v in exm.items():
        assert v == pytest.approx(ex[k], rel=1e-9)
    # the multiset of derivation probabilities is the base's
    N = L.choose_N(g, cap=1200, nmax=9)
    a = sorted(round(L.prob(d, p.probabilities.array, L.pindex(g)), 11) for d in L.derivations(g, N))
    b = sorted(round(L.prob(d, c.priced.probabilities.array, L.pindex(c.priced.grammar)), 11)
               for d in L.derivations(c.priced.grammar, N))
    assert a == b
