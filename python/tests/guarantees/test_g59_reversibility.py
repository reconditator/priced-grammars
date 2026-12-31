"""G59 -- reversibility: every change has an inverse that restores the original.

Guarantee G59 (quoted):

    "Reversibility: every split, duplication, annotation, merge, lift, mask, restriction, factoring (G60), grouping
    (G75), inlining (G76), product (G77), union, composition, constraint and depth limit has an inverse skeleton
    change that restores the original skeleton up to renaming; every inverse returns the skeleton with its
    production data, so the original charge, and at every share vector handed back (at equal shares with no record)
    the original priced grammar exactly, are restored for every change under every family (naming invariance;
    VII.38); every primitive has an inverse with its record, and a composite is inverted by the reversed composite;
    merge and duplication are mutual inverses on skeletons, hence on priced grammars at equal shares, and at kept
    shares from the merge's shares record at every share vector (without the record, whenever the merged members'
    shares agree: a merged rule holds one row; G78). Every change returns its record — the data its inverse reads
    beyond the changed grammar — and the round trips that return the priced grammar exactly (at kept shares for the
    pairs whose keep rules undo each other; at law-keeping shares for the three pairs whose law-keeping vectors exist
    on both legs; an annotation forgotten; a union's summand selected; a merge duplicated from its record) are stated
    in Part VII (VII.37, VII.38)."

(VII.13, VII.37(a)-(e), VII.38(a)-(e), VII.38′.)

Oracle: my isomorphism finder and `same_priced`, which compares the original and the undone priced grammar FIELD BY FIELD
along a start-to-start isomorphism that carries every production's data (cost, label, references): charge, shares,
solved charge Γ̄(·) and the pricing output production by production. Everything is checked on every battery shape:
  * every change of the suite (mask, duplicate, split, annotate, merge, lift, factor, group, inline, union, composition,
    product, constraint, depth limits) at equal shares under every family (step charge with random costs, a data charge
    reading the number of references, a component-supplied family): `undo()` returns the original priced grammar exactly;
  * at KEEP at RANDOM shares: the same for every change (VII.37(a),(c),(d), VII.38(a),(c),(e), VII.38′); `change.inverse()` applied
    to the result is the same undo;
  * at LAW on both legs: duplicate/merge, factor/inline, group/inline, annotate/forget (VII.37(b),(c));
  * a composite is inverted by the reversed composite (duplicate, factor, group, mask in sequence);
  * the merge witnesses: members' rows (3/2,1/2) and (1/2,3/2): the merge hands (1,1) and a duplication performed as
    a change gives both copies (1,1), the original shares are lost, while the undo from the record returns them
    (VII.37(e), VII.38(d)); a merge of two classes at once is undone by the joint duplication from its record
    (VII.38(b)); the depth limit's witness (VII.38(e)): `s -> <s> | a`, K = 2, shares (3/2,1/2): the copies carry
    (3/2,1/2) and (1), and the undo returns (3/2,1/2).
Not exercised here: a restriction as a change of its own (the library reads a restriction through a mask, which the
suite covers; VII.38(a), (e) at a restriction are the Lean's: `PricedGrammars.Book.ChapterVII.reinstate_restriction_data`,
`PricedGrammars.Book.ChapterVII.reinstate_restriction_keep_pricing`); a product of two DIFFERENT grammars (the suite has
`product_self` only); composites other than the one word duplicate, factor, group, mask.
"""

import l4changes as C
import l4families as F
import l4oracle as L
import l4twins as T
import numpy as np
import pytest

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import Annotate, Equal, Law

ids = [f.__name__ for f in BATTERY]
REF_COUNT = F.RefCountCharge()
BELOW = F.BelowCharge()


def applicable(name, fn, shares=None):
    try:
        return fn(shares)
    except Refused:
        assert name == "depth_full", name
        return None


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("family", ["step", "ref_count", "below", "diversity"])
def test_every_change_undoes_at_equal_shares_under_every_family(make, family):
    g = L.randomized(make(), 1)
    fam = {"step": None, "ref_count": REF_COUNT, "below": BELOW, "diversity": scfg.DiversityCharge()}[family]
    p = g.price() if fam is None else g.price(charge=fam)
    second = None if fam is None else scfg.Grammar.from_text(C.SECOND).price(charge=fam)
    for name, fn in C.suite(p, second=second):
        for pol in (None, Equal()):
            c = applicable(name, fn, pol)
            if c is None:
                continue
            u = c.undo() if pol is None else c.undo(shares=Equal())  # KEEP/KEEP or EQUAL/EQUAL on equal shares
            L.same_priced(p, u.priced)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_every_change_undoes_at_kept_random_shares(make):
    """VII.37(a),(c),(d), VII.38(a),(c),(e), VII.38′: at KEEP the inverse returns the skeleton with its production data, the
    charge, the original shares and the pricing, at random shares; `inverse()` applied to the result is the same."""
    for seed in (1, 2):
        p = L.priced_random(make(), seed, spread=1.5)
        for name, fn in C.suite(p):
            c = applicable(name, fn)
            if c is None:
                continue
            u = c.undo()
            L.same_priced(p, u.priced)
            u2 = c.inverse().apply(c.priced)
            L.same_priced(p, u2.priced)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_law_round_trips(make):
    """VII.37(b),(c): at LAW on both legs a duplication and its merge, a factoring and its inlining, a grouping and its
    inlining, an annotation and its forgetting return the shares and the pricing."""
    p = L.priced_random(make(), 3, spread=1.4)
    g = p.grammar
    s = g.rules[g.start_index]
    for R in [r for r in g.rules if r != s][:2]:
        c = p.duplicate(R, "ref", shares=Law())
        L.same_priced(p, c.undo(shares=Law()).priced)
        c = Annotate({R: 2}).apply(p, Law())
        L.same_priced(p, c.undo(shares=Law()).priced)
    for pr in g.productions:
        nk = len(L.kids(pr))
        if nk:
            c = p.factor((pr.rule, pr.index), [0], shares=Law())
            L.same_priced(p, c.undo(shares=Law()).priced)
            break
    for R in g.rules:
        if len([q for q in g.productions if q.rule == R]) >= 2:
            c = p.group(R, [0, 1], shares=Law())
            L.same_priced(p, c.undo(shares=Law()).priced)
            break


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_a_composite_is_inverted_by_the_reversed_composite(make):
    """VII.13: a word is inverted by the reversed word of inverses (duplicate, then factor, then group, then mask),
    at equal shares and at KEEP at random shares."""
    for equal in (True, False):
        p = L.priced_random(make(), 4, equal=equal, spread=1.3)
        g = p.grammar
        s = g.rules[g.start_index]
        steps = []
        cur = p
        nonstart = [r for r in g.rules if r != s]
        if nonstart:
            c = cur.duplicate(nonstart[0], "ref")
            steps.append(c)
            cur = c.priced
        for pr in cur.grammar.productions:
            if L.kids(pr):
                c = cur.factor((pr.rule, pr.index), [0])
                steps.append(c)
                cur = c.priced
                break
        for R in cur.grammar.rules:
            if len([q for q in cur.grammar.productions if q.rule == R]) >= 2:
                c = cur.group(R, [0, 1])
                steps.append(c)
                cur = c.priced
                break
        for pr in cur.grammar.productions:
            key = (pr.rule, pr.index)
            if L.gate_after_mask(cur.grammar, {key}) is not None and len(
                    [q for q in cur.grammar.productions if q.rule == pr.rule]) > 1:
                c = cur.mask([key])
                steps.append(c)
                cur = c.priced
                break
        back = cur
        for c in reversed(steps):
            back = c.undo().priced
        L.same_priced(p, back)


def test_merge_without_the_record_loses_unequal_shares_with_it_they_return():
    """VII.37(e) witness: twins `A -> <A> c | t`, `B -> <B> c | t` under `s -> <A><B>` at shares (3/2,1/2) on A and
    (1/2,3/2) on B: the merge hands (1,1) at the fused rule and a duplication performed as a change (no record) hands (1,1)
    to both copies: the original shares are lost; the undo from the merge's record returns them (VII.38(d))."""
    g = scfg.Grammar.from_text('s -> A B\nA -> A "c" | "t"\nB -> B "c" | "t"')
    p = g.price(shares={"s": [1.0], "A": [1.5, 0.5], "B": [0.5, 1.5]})
    c = p.merge([("A", "B")])
    assert c.priced.shares.array == pytest.approx([1.0, 1.0, 1.0])
    d = c.priced.duplicate("A", lambda o: o.ref if o.within is None else o.within)
    assert d.priced.shares.array == pytest.approx(np.ones(5))
    u = c.undo()
    L.same_priced(p, u.priced)
    assert sorted(u.priced.shares.array) == pytest.approx(sorted([1.0, 1.5, 0.5, 0.5, 1.5]))


def test_two_classes_merge_is_undone_by_the_joint_duplication():
    """VII.38(b): on `s -> A A'; A -> B | a; A' -> B' | a; B -> A | b; B' -> A' | b`, merging {A,A'} and {B,B'} at once is
    undone from the record (the joint duplication) at random shares; neither class alone is a merge."""
    for seed in (1, 2, 3):
        g, shares, classes = T.build("two_classes", seed, spread=1.5)
        rng = np.random.default_rng(seed)
        sh = {r: list(v) for r, v in shares.items()}
        n = len(sh["A2"])
        w = np.exp(rng.normal(0, 1.2, n))
        sh["A2"] = list(w * n / w.sum())  # members' rows differ
        p = g.price(shares=sh)
        c = p.merge(classes)
        assert len(c.priced.grammar.rules) == 3
        L.same_priced(p, c.undo().priced)
        for one in classes:
            with pytest.raises(Refused):
                p.merge([one])


def test_depth_limit_keep_rule_does_not_sum_back_witness():
    """VII.38(e) witness: on `s -> <s> | a` with K = 2 at shares (3/2,1/2) the copies (s,0) and (s,1) carry (3/2,1/2) and
    (1); the undo from the record returns (3/2,1/2)."""
    g = scfg.Grammar.from_text('s -> s | "a"')
    p = g.price(shares={"s": [1.5, 0.5]})
    c = p.depth_limit(2)
    rows = sorted(map(float, c.priced.shares.array))
    assert rows == pytest.approx(sorted([1.5, 0.5, 1.0]))
    u = c.undo()
    assert u.priced.shares.array == pytest.approx([1.5, 0.5])
    L.same_priced(p, u.priced)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_duplication_and_merge_are_mutual_inverses_on_skeletons(make):
    """VII.13(c): duplicate then the merge of the copies, and merge then duplicate from the record, return the skeleton."""
    p = L.priced_random(make(), 6, spread=1.0)
    g = p.grammar
    nonstart = [R for R in g.rules if g.rules[g.start_index] != R]
    if not nonstart:
        pytest.skip("single-rule grammar")
    d = p.duplicate(nonstart[0], "ref")
    L.same_priced(p, d.undo().priced)
    # the merge of the copies (the coarsest of the duplicated skeleton) is the original's coarsest merge
    assert L.same_skeleton(d.priced.merge().priced.grammar, p.merge().priced.grammar)
    # merge then duplicate from the record (the merge's undo) returns the skeleton, and at kept shares the priced grammar
    m = p.merge()
    back = m.undo().priced
    assert L.same_skeleton(back.grammar, g)
    L.same_priced(p, back)


def test_annotation_equal_then_keep_forgetting_hands_back_replica_weighted_shares():
    """VII.37(c) parenthesis: EQUAL on G^Phi followed by KEEP on the forgetting hands G the shares m_p ~ n^𝒱_p, not equal
    shares: on `s -> R R | b`, `R -> a | a'` annotated by two values the shares (1,1) at s come back as (8/5, 2/5); the
    skeleton and charge do return, and the equal-share clause of VII.13(b) is EQUAL on G with the refined shares on G^Phi."""
    g = scfg.Grammar.from_text('s -> R R | "b"\nR -> "a" | "a2"')
    p = g.price(charge=scfg.UnitCharge())
    c = Annotate({"R": 2}).apply(p, Equal())
    back = c.undo().priced
    assert L.isomorphism(p.grammar, back.grammar) is not None
    srow = [k for k, q in enumerate(back.grammar.productions) if q.rule == "s"]
    assert sorted(back.shares.array[srow]) == pytest.approx([2 / 5, 8 / 5])
    # EQUAL on G with the refined shares on G^Phi returns at equal shares
    c2 = Annotate({"R": 2}).apply(p)
    L.same_priced(p, c2.undo().priced)
