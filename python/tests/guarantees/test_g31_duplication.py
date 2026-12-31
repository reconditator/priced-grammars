"""G31 -- pricing under duplication, by change and law.

Guarantee G31 (quoted):

    "Pricing under duplication, by change and law: under the carried charge an occurrence-wise duplication carries the
    pricing unchanged at every share vector, each copy taking the shares of the rule it copies; an annotation at equal
    shares can move it (stated witness), and reproduces it exactly at one share vector (the refined shares, a
    statement object); under the re-based charge a cut-preserving duplication whose copies lie in one component carries
    the pricing (merge invariance), and every cut-preserving duplication does at the reference instance; a
    cut-preserving duplication whose copies lie in distinct components can move it under a component-supplied family
    that meets every clause of the contract (stated witness: a family whose charge on a production reads how many
    components its children lie in), so the program promises no copy invariance to a general family and its answer is
    the re-based charge — the new base is solved on the new grammar, safe by G32; a duplication that is not
    cut-preserving can move it at the reference instance, and so can an annotation (stated witnesses)."

(Chapters 7 and 8: VII.1 duplication x data charge; VII.2 duplication x the re-based charge, witnesses (a) and (b);
VII.3 annotation x charge, witnesses (b), (c), the MEASURE (d); VII.4(a),(b) the derivation bijections; VII.31 the sibling
witness; VII.D4/VII.D5 the refined shares.)

Oracles: my enumerator of derivations of both grammars by size; my own fixed point and pricing output; my own
n^𝒱_p = prod |Phi(S)|^{c_p(S)}, n'_R, and the refined-share formula m'_{(p,c)} = m_p n'_R / (n_R n^𝒱_p); my inverse
chart for the sibling witness. Run on every battery shape, at random data charges (random costs) and random
shares, and at equal shares.

Clauses checked:
  * VII.1 (data charge, refined shares): Γ̄'(A_j) = Γ̄(A), Γ̄' = Γ̄ elsewhere, every production keeps its solved
    charge, P'(p|A_j) = P(p|A); the copies take A's shares; at equal shares the pricing is carried exactly;
    LAW hands on the same vector;
  * VII.4(a): forgetting copy indices is a bijection from the derivations of G' onto those of G, node for node,
    and the law is carried derivation by derivation;
  * VII.3(a): annotation at the refined shares: Γ̄'((R,j)) = Γ̄(R), Γ̄'(·) = Γ̄(·), P'((p,c)|(R,j)) = P(p|R)/n^𝒱_p; the
    refined-share formula; forgetting values carries the law of G' onto the law of G with the non-root values
    independent and uniform: P'(tau') = P(tau) k^{-a(tau)}, k^{a(tau)} preimages;
  * VII.3(b): the equal-share witness (3/4 before, 3/7 after; the replica-weighted shares);
  * VII.3(d): `annotation_measure` reports the divergence of the policy's law from the law-keeping law (zero at
    KEEP under a data charge; at EQUAL my enumerated divergence, positive exactly when the rows moved) and hands
    back no share vector (the law-keeping vector is what `Annotate(...).apply(p, Law())` installs);
  * VII.2(a),(b), VII.2(a)′ at a component-supplied family: the copies in distinct components witness (a) with its
    numbers; a duplication whose reached copies all lie in one component carries the pricing under a generic
    re-based family; clauses at the Diversity instance (every cut-preserving duplication carries, the witness of (b), the annotation witness of VII.3(c));
  * VII.31: the sibling-dependence witness (MI 0.1375 nats), the law installed as the shares my chart reads off it.
"""

import dataclasses
import math

import l4families as F
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg.structure import Annotate, Equal, Keep, Law

ids = [f.__name__ for f in BATTERY]


def dup_cases(g, limit=3):
    """(rule, how) for non-start rules: parent and `"ref"` splits, and a copy-permuting assignment on a rule that
    references itself."""
    s = g.rules[g.start_index]
    out = []
    for R in g.rules:
        if s == R:
            continue
        out.append((R, "parent"))
        out.append((R, "ref"))
        if any(R in L.kids(p) for p in g.productions if p.rule == R):
            out.append((R, "perm"))
        if len(out) >= 2 * limit:
            break
    return out


def run_dup(p, R, how, shares=None):
    if how == "perm":
        how = lambda o: 0 if o.within is None else 1 - o.within  # noqa: E731  A_0 -> A_1 -> A_0
    return p.duplicate(R, how) if shares is None else p.duplicate(R, how, shares=shares)


# ------------------------------------------------------------------------------------------ VII.1
@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("equal", [True, False], ids=["equal", "random"])
def test_duplication_carries_the_pricing_at_refined_shares(make, equal):
    """VII.1: under a data charge, at the refined shares (KEEP; equal shares among them) the carried solved
    charges are the fixed point of G': Γ̄'(A_j) = Γ̄(A), every production keeps its solved charge and its
    probability; the copies take A's row of shares."""
    for seed in (1, 2):
        p = L.priced_random(make(), seed, equal=equal, spread=1.5)
        g = p.grammar
        gamma, m, gbar, gbar_prod, P = L.arrays(p)
        pold = L.pindex(g)
        for R, how in dup_cases(g):
            c = run_dup(p, R, how)
            r = c.priced
            L.check_pricing(r)
            gr = r.grammar
            corr = dict(c.correspondence)
            gm2, m2, gbar2, gbar_prod2, P2 = L.arrays(r)
            for k, q in enumerate(gr.productions):
                (old,) = corr[(q.rule, q.index)]
                o = pold[old]
                assert gm2[k] == pytest.approx(gamma[o], rel=1e-12), "a copy has its original's charge"
                assert m2[k] == pytest.approx(m[o], rel=1e-9), "a copy takes its original's shares"
                assert P2[k] == pytest.approx(P[o], rel=1e-8)
                assert gbar_prod2[k] == pytest.approx(gbar_prod[o], rel=1e-8)
                # Γ̄'(rule) = Γ̄(original rule)
                assert gbar2[gr.rules.index(q.rule)] == pytest.approx(gbar[g.rules.index(old[0])], rel=1e-8)
            # LAW hands on the same vector under a data charge (VII.D20)
            c2 = run_dup(p, R, how, shares=Law())
            assert c2.priced.shares.array == pytest.approx(m2, rel=1e-8)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_duplication_derivations_forgetting_copies_is_a_bijection(make):
    """VII.4(a): forgetting copy indices is a bijection from the derivations of G' onto those of G, keeping shape,
    node count and every node's production; the carried law is exact derivation by derivation."""
    p = L.priced_random(make(), 3, spread=1.0)
    g = p.grammar
    P = p.probabilities.array
    pold = L.pindex(g)
    for R, how in dup_cases(g, 2):
        c = run_dup(p, R, how)
        r = c.priced
        gr = r.grammar
        N = L.choose_N(gr, cap=1500, nmax=10)
        f = L.corr_map(c)
        new_ds = L.derivations(gr, N)
        images = [f(d) for d in new_ds]
        assert len(set(images)) == len(images), "forgetting copies is not injective"
        old_ds = L.derivations(g, N)
        assert set(images) == set(old_ds), "forgetting copies is not onto the base derivations"
        assert all(L.size_of(d) == L.size_of(i) for d, i in zip(new_ds, images))
        pn = L.pindex(gr)
        for d, i in zip(new_ds, images):
            assert L.prob(d, r.probabilities.array, pn) == pytest.approx(L.prob(i, P, pold), rel=1e-8)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_copies_receiving_no_occurrence_are_pruned(make):
    """VII.1: a copy that receives no occurrence is not among the rules: they are exactly those the start reaches."""
    p = L.priced_random(make(), 4)
    g = p.grammar
    for R, how in dup_cases(g, 2):
        c = run_dup(p, R, how)
        rules = set(c.priced.grammar.rules)
        reach = L.reachable_rules([(q.rule, L.kids(q)) for q in c.priced.grammar.productions], c.priced.grammar.rules[0])
        assert rules == reach and c.pruned == ()
        one = p.duplicate(R, lambda occurrence: 0).priced.grammar  # every occurrence to one copy: no second one
        assert len(one.rules) == len(g.rules) and len(one.productions) == len(g.productions)


# ------------------------------------------------------------------------------------------ VII.3
def annotate_oracle_shares(g, m, values):
    """My refined shares (VII.D5) for the replicas, keyed by (rule-copy-free) old production position: returns
    n^𝒱_p per old production and n'_R per old rule."""
    q = np.ones(len(g.productions))
    for k, p in enumerate(g.productions):
        for S in L.kids(p):
            q[k] *= values.get(S, 1)
    nprime = np.bincount(g.prod_rule, q, minlength=len(g.n))
    return q, nprime


def annotate_cases(g):
    s = g.rules[g.start_index]
    rs = [R for R in g.rules if s != R]
    out = []
    for R in rs[:2]:
        out.append({R: 2})
    if len(rs) >= 2:
        out.append({rs[0]: 2, rs[1]: 3})
    return out


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("equal", [True, False], ids=["equal", "random"])
def test_annotation_refined_shares_carry_the_law(make, equal):
    """VII.3(a): at the refined shares under a data charge Γ̄'((R,j)) = Γ̄(R), Γ̄'((p,c)) = Γ̄(p),
    P'((p,c)|(R,j)) = P(p|R)/n^𝒱_p; the shares are m'_{(p,c)} = m_p n'_R / (n_R n^𝒱_p); forgetting values carries
    the law of G' onto G, the values of non-root nodes independent and uniform (P'(tau') = P(tau) k^{-a});
    LAW hands on the same vector."""
    for seed in (1, 2):
        p = L.priced_random(make(), seed, equal=equal, spread=1.4)
        g = p.grammar
        gamma, m, gbar, gbar_prod, P = L.arrays(p)
        pold = L.pindex(g)
        for values in annotate_cases(g):
            c = Annotate(values).apply(p)
            r = c.priced
            L.check_pricing(r)
            gr = r.grammar
            corr = dict(c.correspondence)
            q, nprime = annotate_oracle_shares(g, m, values)
            gm2, m2, gbar2, gbar_prod2, P2 = L.arrays(r)
            replicas = {}
            for k, qq in enumerate(gr.productions):
                (old,) = corr[(qq.rule, qq.index)]
                o = pold[old]
                replicas.setdefault(o, []).append(k)
                expect_m = m[o] * nprime[g.prod_rule[o]] / (g.n[g.prod_rule[o]] * q[o])
                assert m2[k] == pytest.approx(expect_m, rel=1e-9), "refined-share formula"
                assert gm2[k] == pytest.approx(gamma[o], rel=1e-12)
                assert gbar_prod2[k] == pytest.approx(gbar_prod[o], rel=1e-8)
                assert P2[k] == pytest.approx(P[o] / q[o], rel=1e-8)
                assert gbar2[gr.rules.index(qq.rule)] == pytest.approx(gbar[g.rules.index(old[0])], rel=1e-8)
            for o, ks in replicas.items():
                # the copies of the rule each carry n^𝒱_p replicas of p
                assert len(ks) == q[o] * values.get(g.productions[o].rule, 1)
            # LAW is the same vector under a data charge
            c2 = Annotate(values).apply(p, Law())
            assert c2.priced.shares.array == pytest.approx(m2, rel=1e-8)
            # derivation level: forgetting values
            N = L.choose_N(gr, cap=1500, nmax=9)
            f = L.corr_map(c)
            pn = L.pindex(gr)
            groups = {}
            for d in L.derivations(gr, N):
                groups.setdefault(f(d), []).append(L.prob(d, P2, pn))

            def annotated_nodes(d, root=True):
                n = 0 if root else (1 if d[0] in values else 0)
                return n + sum(annotated_nodes(x, False) for x in d[2])

            old_ds = L.derivations(g, N)
            assert set(groups) == set(old_ds)  # onto: every derivation of G up to size N is an image
            for tau, ps in groups.items():
                annotated_nodes(tau)
                # all annotated rules have the same count only for a single annotated rule; use the product
                kk = 1
                for node_rule in _nodes(tau, root=True):
                    kk *= values.get(node_rule, 1)
                assert len(ps) == kk, "number of value assignments"
                for x in ps:
                    assert x == pytest.approx(L.prob(tau, P, pold) / kk, rel=1e-8)
                assert sum(ps) == pytest.approx(L.prob(tau, P, pold), rel=1e-8)


def _nodes(d, root):
    """The rule names of the non-root nodes of a derivation."""
    out = []
    for c in d[2]:
        out.append(c[0])
        out.extend(_nodes(c, False))
    return out


def test_annotation_equal_shares_witness():
    """VII.3(b): at the unit charge on `s -> R R | b`, `R -> a | a'`, annotating R by two values: equal shares on
    G^Phi give P(b) = 3/4 before and 3/7 after (the four replicas of RR carry 4/7); equal shares on G^Phi are the
    base priced at replica-weighted shares m_p ~ n^𝒱_p; the refined shares (KEEP, LAW) carry P(b) = 3/4."""
    g = scfg.Grammar.from_text('s -> R R | "b"\nR -> "a" | "a2"')
    p = g.price(charge=scfg.UnitCharge())
    assert p.probability("s", 1) == pytest.approx(3 / 4, rel=1e-12)
    c = Annotate({"R": 2}).apply(p, Equal())
    after = c.priced
    pb = [after.probabilities.array[k] for k, q in enumerate(after.grammar.productions) if q.rule == "s" and not L.kids(q)]
    assert pb == [pytest.approx(3 / 7, rel=1e-12)]
    # the replicas of RR carry 4/7
    prr = sum(after.probabilities.array[k] for k, q in enumerate(after.grammar.productions) if q.rule == "s" and L.kids(q))
    assert prr == pytest.approx(4 / 7, rel=1e-12)
    # equal shares on G^Phi = the base priced at m_p proportional to n^𝒱_p = (4, 1), summing to n_s = 2
    mq = np.array([8 / 5, 2 / 5, 1.0, 1.0])
    pq = g.price(charge=scfg.UnitCharge(), shares=mq)
    assert pq.probability("s", 1) == pytest.approx(3 / 7, rel=1e-12)
    for pol in (Keep(), Law()):
        cm = Annotate({"R": 2}).apply(p, pol)
        pbm = [cm.priced.probabilities.array[k] for k, q in enumerate(cm.priced.grammar.productions)
               if q.rule == "s" and not L.kids(q)]
        assert pbm == [pytest.approx(3 / 4, rel=1e-12)]


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_annotation_measure_reports_the_divergence_and_no_share_vector(make):
    """VII.3(d): "MEASURE reports, for an annotation, the share vector at which G^𝒱 reproduces the law of G ... beside
    the share vector of the policy the caller chose (VII.D20), and the divergence of the law at that vector from the
    law-keeping law; the divergence is zero exactly when the policy moved nothing (at KEEP under a data charge it is
    zero, (a)); the EQUAL policy is one row of this report. Nothing is installed." My oracle: the divergence by
    enumeration of the derivations of G^𝒱 (truncated at a captured mass), the law vector reproducing P(tau) k^-a."""
    from scfg.structure import annotation_measure
    p = L.priced_random(make(), 8)
    g = p.grammar
    s = g.rules[g.start_index]
    R = next((r for r in g.rules if r != s), None)
    if R is None:
        pytest.skip("no rule to annotate")
    keep = annotation_measure(p, {R: 2})
    assert keep.divergence == pytest.approx(0.0, abs=1e-10)
    assert [f.name for f in dataclasses.fields(keep)] == ["divergence"]  # a measurement: no share vector
    law = Annotate({R: 2}).apply(p, Law())            # the law-keeping pricing: the caller's own annotate
    kept = Annotate({R: 2}).apply(p, Keep())
    np.testing.assert_allclose(kept.priced.shares.array, law.priced.shares.array, rtol=1e-8)
    eq = annotation_measure(p, {R: 2}, scfg.structure.Equal())
    equal = Annotate({R: 2}).apply(p, scfg.structure.Equal())
    np.testing.assert_allclose(equal.priced.shares.array, 1.0)
    ga = law.priced.grammar
    N = L.choose_N(ga, cap=3000, nmax=12)
    pa = L.pindex(ga)
    Pl, Pe = law.priced.probabilities.array, equal.priced.probabilities.array
    ds = L.derivations(ga, N)
    if sum(L.prob(d, Pe, pa) for d in ds) > 1 - 1e-9:
        kl = sum(L.prob(d, Pe, pa) * math.log(L.prob(d, Pe, pa) / L.prob(d, Pl, pa)) for d in ds)
        assert eq.divergence == pytest.approx(kl, abs=1e-8)
    moved = not np.allclose(Pe, Pl, rtol=1e-9)
    assert (eq.divergence > 1e-12) == moved
    assert p.shares.array == pytest.approx(L.priced_random(make(), 8).shares.array), "nothing installed"


def forgotten_law_joint(P_start_row, row1, row2):
    """Joint of the two siblings' productions (a, a') after forgetting the values (VII.31)."""
    joint = np.zeros((2, 2))
    rows = {1: row1, 2: row2}
    for (j, k), pr in P_start_row.items():
        for x in range(2):
            for y in range(2):
                joint[x, y] += pr * rows[j][x] * rows[k][y]
    return joint


def test_annotation_buys_sibling_dependence_witness():
    """VII.31: on `s -> R R`, `R -> a | a'` annotated by two values, the law with start row (.45,.05,.05,.45), R_1
    at (.9, .1) and R_2 at (.1, .9) is the pricing of G^Phi at exactly one share vector (installed as read off by my
    chart); forgetting the values gives P(a,a) = P(a',a') = .378, marginals 1/2, sibling mutual
    information ~ 0.1375 nats, while every priced grammar on G has zero."""
    g = scfg.Grammar.from_text('s -> R R\nR -> "a" | "a2"')
    p = g.price()
    c = Annotate({"R": 2}).apply(p)
    gr = c.priced.grammar
    # the target law on the rows of G^Phi, located by names
    start_row = {(1, 1): .45, (1, 2): .05, (2, 1): .05, (2, 2): .45}
    rows = {1: [.9, .1], 2: [.1, .9]}
    Q = np.zeros(len(gr.productions))
    for k, q in enumerate(gr.productions):
        if q.rule == "s":
            ks = L.kids(q)
            j, l = (int(x.split("_")[-1]) for x in ks)
            Q[k] = start_row[(j, l)]
        else:
            j = int(q.rule.split("_")[-1])
            Q[k] = rows[j][q.index]
    assert np.allclose(np.bincount(gr.prod_rule, Q), 1.0)
    gamma = c.priced.charge.array
    m = O.read_off(gr, gamma, Q)
    assert m is not None and np.all(m > 0)
    tot = np.bincount(gr.prod_rule, m)
    assert np.allclose(tot, gr.n)
    priced = gr.price(charge=gamma, shares=m)
    assert priced.probabilities.array == pytest.approx(Q, rel=1e-9), "one share vector prices to the law"
    joint = forgotten_law_joint(start_row, rows[1], rows[2])
    assert joint[0, 0] == pytest.approx(.378, abs=1e-12) and joint[1, 1] == pytest.approx(.378, abs=1e-12)
    assert joint.sum(axis=0) == pytest.approx([.5, .5]) and joint.sum(axis=1) == pytest.approx([.5, .5])
    mi = sum(joint[x, y] * math.log(joint[x, y] / (joint.sum(1)[x] * joint.sum(0)[y])) for x in range(2) for y in range(2))
    assert mi == pytest.approx(0.1375, abs=5e-4)
    # every priced grammar on G has independent siblings: P(x, y) = P(x) P(y)
    rng = np.random.default_rng(3)
    for _ in range(5):
        pg = g.price(charge=O.random_charge(g, rng, 0.2, 5), shares=O.random_shares(g, rng))
        row = pg.probabilities.array[1:]
        joint0 = np.outer(row, row)
        mi0 = sum(joint0[x, y] * math.log(joint0[x, y] / (joint0.sum(1)[x] * joint0.sum(0)[y])) for x in range(2) for y in range(2))
        assert abs(mi0) < 1e-12


# ------------------------------------------------------------------------------------------ VII.2
def test_duplication_distinct_components_moves_a_component_supplied_pricing():
    """VII.2(a)′ witness, with its numbers: the family charging 1/(1 + k(p)), k the number of distinct components
    other than its own that hold a child, on `s -> A A | b`, `A -> a | a'`, split A by `"ref"`. Before: gamma =
    (1/2, 1, 1, 1), Γ̄(A) = 1, Γ̄(s) = 2/3, row of s (2/3, 1/3). After: gamma'(s -> A_1 A_2) = 1/3, Γ̄'(s) = 1/2, the
    row of s (3/4, 1/4); the copies keep A's row (1/2, 1/2). The duplication is cut-preserving (A is acyclic)."""
    g = scfg.Grammar.from_text('s -> A A | "b"\nA -> "a" | "a2"')
    p = g.price(charge=F.KComp())
    assert p.charge.array == pytest.approx([1 / 2, 1, 1, 1])
    assert p.solved_charge.array == pytest.approx([2 / 3, 1.0])
    assert p.probabilities.array[:2] == pytest.approx([2 / 3, 1 / 3])
    c = p.duplicate("A", "ref")
    r = c.priced
    assert r.charge.array[0] == pytest.approx(1 / 3)
    assert r.charge.array[1:] == pytest.approx(1.0)
    assert r.solved_charge.array == pytest.approx([1 / 2, 1.0, 1.0])
    assert r.probabilities.array[:2] == pytest.approx([3 / 4, 1 / 4])
    assert r.probabilities.array[2:] == pytest.approx(0.5)
    L.check_pricing(r)


def test_kcomp_meets_the_contract_but_is_no_data_charge():
    """The witness family is component-supplied: `check_family` accepts its positivity condition (positivity), and its law at a
    change is the re-based one."""
    assert F.KComp.law_at_change == "re-based"
    assert scfg.StepCharge.law_at_change == "carried"
    g = scfg.Grammar.from_text('s -> A A | "b"\nA -> "a" | "a2"')
    rep = scfg.check_family(F.KComp(), [g])
    assert rep.ok is True


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("equal", [True, False], ids=["equal", "kept-random"])
def test_cut_preserving_one_component_duplication_carries_under_a_generic_rebased_family(make, equal):
    """VII.2(a): under a component-supplied family, a duplication whose reached copies all lie in one component of
    G' carries the pricing (merge invariance) "at the refined shares of every share vector m of G — share-consistent,
    so under KEEP — the solved charges and the rows are carried ...; the base readout at equal shares is the m = 𝟙
    instance" (equal shares, and KEEP from random m), and the result is safe (G32). Cases whose copies reach distinct
    components are not asserted to carry (that is the witness above)."""
    g = make()
    p = g.price(charge=F.BelowCharge()) if equal else \
        g.price(charge=F.BelowCharge(), shares=O.random_shares(g, np.random.default_rng(len(g.productions)), 1.2))
    checked = 0
    for R, how in dup_cases(g):
        c = run_dup(p, R, how)
        r = c.priced
        L.check_pricing(r)
        gr = r.grammar
        copies = {}
        for k, q in enumerate(gr.productions):
            (old,) = dict(c.correspondence)[(q.rule, q.index)]
            if old[0] == R:
                copies.setdefault(q.rule, []).append(k)
        comp_of = {}
        for ci, (cc, _) in enumerate(O.components(gr)):
            for ri in cc:
                comp_of[gr.rules[ri]] = ci
        one_component = len({comp_of[x] for x in copies}) == 1
        if not one_component:
            continue
        # forgetting copies is a merge fusing no components (a single reached copy, or copies in a cycle)
        gm, m, gbar, gbar_prod, P = L.arrays(p)
        gm2, m2, gbar2, gbar_prod2, P2 = L.arrays(r)
        pold = L.pindex(g)
        for k, q in enumerate(gr.productions):
            (old,) = dict(c.correspondence)[(q.rule, q.index)]
            assert P2[k] == pytest.approx(P[pold[old]], rel=1e-8)
            assert gm2[k] == pytest.approx(gm[pold[old]], rel=1e-8)
            assert gbar2[gr.prod_rule[k]] == pytest.approx(gbar[g.prod_rule[pold[old]]], rel=1e-8)
        checked += 1
    if checked == 0:
        pytest.skip("no one-component duplication on this shape")


def test_duplication_not_cut_preserving_can_move_a_rebased_pricing_generic_family():
    """VII.2(b)'s mechanism with a generic re-based family (BelowCharge; the Diversity witnesses are tested below): on
    `s -> A | b`, `A -> A | a` the duplication by parent rule gives `A_u` acyclic above the cyclic `A_v`; the pricing
    of the (acyclic) A_u is no longer the pricing of A: the solved charge of the root changes under the
    family that reads what lies below."""
    g = scfg.Grammar.from_text('s -> A | "b"\nA -> A | "a"')
    p = g.price(charge=F.BelowCharge())
    c = p.duplicate("A", "parent")
    r = c.priced
    L.check_pricing(r)
    gr = r.grammar
    assert len(gr.rules) == 3
    assert abs(r.solved_charge.array[0] - p.solved_charge.array[0]) > 1e-9, "the pricing should move"


def _forget_map(c):
    """new rule name -> the original rule it is a copy of (by the change's correspondence)."""
    out = {}
    for (rule, _), olds in c.correspondence.items():
        for old in olds:
            out.setdefault(rule, set()).add(old[0])
    assert all(len(v) == 1 for v in out.values())
    return {k: next(iter(v)) for k, v in out.items()}


def _is_cut_preserving(g, gr, fm):
    """VII.D4, by my own components: forgetting copies maps every component of G' into a component of G, and a
    reference of G' lies inside a component iff its image does."""
    comp = lambda gg: {gg.rules[r]: ci for ci, (cc, _) in enumerate(O.components(gg)) for r in cc}  # noqa: E731
    c0, c1 = comp(g), comp(gr)
    into = {}
    for r, ci in c1.items():
        if into.setdefault(ci, c0[fm[r]]) != c0[fm[r]]:
            return False
    for q in gr.productions:
        for kid in L.kids(q):
            if (c1[kid] == c1[q.rule]) != (c0[fm[kid]] == c0[fm[q.rule]]):
                return False
    return True


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_every_cut_preserving_duplication_carries_at_the_diversity_instance(make):
    """VII.2(a): under the Diversity family EVERY cut-preserving duplication carries at equal shares: the copies'
    charges equal their original's (the new base is B_D extended), the copies' exports equal A's, and the pricing
    (solved charges, rows) is the original's relabelled -- including copies in distinct components of G'."""
    g = make()
    p = g.price(charge=scfg.DiversityCharge())
    gamma, m, gbar, gbar_prod, P = L.arrays(p)
    pold = L.pindex(g)
    checked = 0
    for R, how in dup_cases(g, limit=4):
        c = run_dup(p, R, how)
        r = c.priced
        gr = r.grammar
        assert r.cut
        L.check_pricing(r)
        if not _is_cut_preserving(g, gr, _forget_map(c)):
            continue
        gm2, m2, gbar2, gbar_prod2, P2 = L.arrays(r)
        corr = dict(c.correspondence)
        for k, q in enumerate(gr.productions):
            (old,) = corr[(q.rule, q.index)]
            o = pold[old]
            assert gm2[k] == pytest.approx(gamma[o], rel=1e-9), "gamma'_D is gamma_D relabelled"
            assert P2[k] == pytest.approx(P[o], rel=1e-8)
            assert gbar_prod2[k] == pytest.approx(gbar_prod[o], rel=1e-8)
            assert gbar2[gr.rules.index(q.rule)] == pytest.approx(gbar[g.rules.index(old[0])], rel=1e-8)
        checked += 1
    if checked == 0:
        pytest.skip("no cut-preserving duplication on this shape")


def test_diversity_copies_in_distinct_components_carry_where_a_general_family_moves():
    """VII.2(a) complement + Diversity: on `s -> A A | b`, `A -> a | a'` split by `"ref"` (cut-preserving, two copies in
    distinct components) the Diversity pricing is carried (rows of s and of the copies unchanged), whereas the
    component-supplied witness family KComp moved the row of s from (2/3, 1/3) to (3/4, 1/4)."""
    g = scfg.Grammar.from_text('s -> A A | "b"\nA -> "a" | "a2"')
    p = g.price(charge=scfg.DiversityCharge())
    assert p.probabilities.array[:2] == pytest.approx([4 / 5, 1 / 5])          # eff(A) = 2, N_walk(s) = 4 + 1
    r = p.duplicate("A", "ref").priced
    L.check_pricing(r)
    assert r.probabilities.array[:2] == pytest.approx([4 / 5, 1 / 5], abs=1e-12)
    assert r.probabilities.array[2:] == pytest.approx(0.5)
    assert r.charge.array[0] == pytest.approx(1 / 4, abs=1e-12)
    q = g.price(charge=F.KComp()).duplicate("A", "ref").priced
    assert abs(q.probabilities.array[0] - 2 / 3) > 0.05


def test_diversity_witness_not_cut_preserving_moves_the_pricing():
    """VII.2(b): `s -> A | b`, `A -> A | a`; duplication by parent rule: `s -> A_u | b`, `A_u -> A_v | a`, `A_v -> A_v | a`.
    With x = eff_D(A) the row of s moves from (x/(1+x), 1/(1+x)) to ((1+x)/(2+x), 1/(2+x)). x is my own: A's cut
    pricing at equal shares is the geometric law with stay probability q = sqrt2/(2(1+sqrt2)), x = exp(H)."""
    g = scfg.Grammar.from_text('s -> A | "b"\nA -> A | "a"')
    p = g.price(charge=scfg.DiversityCharge())
    q = np.sqrt(2) / (2 * (1 + np.sqrt(2)))
    H = (-(1 - q) * math.log(1 - q) - q * math.log(q)) / (1 - q)
    x = math.exp(H)
    assert x == pytest.approx(2.35186, abs=1e-5)
    assert p.probabilities.array[0] == pytest.approx(x / (1 + x), rel=1e-8)
    assert p.probabilities.array[1] == pytest.approx(1 / (1 + x), rel=1e-8)
    c = p.duplicate("A", "parent")
    r = c.priced
    L.check_pricing(r)
    assert len(r.grammar.rules) == 3
    row = r.probabilities.row("s")
    assert row == pytest.approx([(1 + x) / (2 + x), 1 / (2 + x)], rel=1e-8)
    assert abs(row[0] - p.probabilities.array[0]) > 0.01


def test_diversity_annotation_raises_the_export_and_moves_the_pricing():
    """VII.3(c): `s -> T | c`, `T -> R | b`, `R -> a | a'` (acyclic): annotating R by two values raises eff_D(T) from
    3 to 5 and moves P(s -> T) from 3/4 to 5/6; at equal shares, which KEEP hands on at s. eff_D = |Der| (IV.10(a)), counted
    here by my own enumeration."""
    from scfg import measure
    g = scfg.Grammar.from_text('s -> T | "c"\nT -> R | "b"\nR -> "a" | "a2"')
    p = g.price(charge=scfg.DiversityCharge())
    assert measure.diversity(p, start="T") == pytest.approx(3.0, rel=1e-9)
    assert p.probabilities.array[0] == pytest.approx(3 / 4, abs=1e-12)
    for pol in (Keep(), Equal()):                             # the row of s keeps its equal shares; its solved charge moves
        rr = p.annotate({"R": 2}, shares=pol).priced
        assert rr.shares.row("s") == pytest.approx([1.0, 1.0])
        assert rr.probabilities.row("s") == pytest.approx([5 / 6, 1 / 6], abs=1e-12)
    rl = p.annotate({"R": 2}, shares=Law()).priced             # LAW hands the old law on: the shares of s must move
    assert rl.probabilities.row("s") == pytest.approx([3 / 4, 1 / 4], abs=1e-12)
    c = p.annotate({"R": 2}, shares=Equal())
    r = c.priced
    L.check_pricing(r)
    gr = r.grammar
    assert len(L.derivations(gr, 6, start="T")) == 5
    assert measure.diversity(r, start="T") == pytest.approx(5.0, rel=1e-9)
    assert r.probabilities.row("s") == pytest.approx([5 / 6, 1 / 6], abs=1e-12)
    assert r.shares.row("s") == pytest.approx([1.0, 1.0])
