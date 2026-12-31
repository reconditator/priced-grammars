"""G64 -- the counter skeleton.

Guarantee G64 (quoted):

    "The counter skeleton — the CONSTRAIN product of the grammar with a node counter saturating at the frontier — is
    admissible at every frontier, never refused; every member of the truncated family is the pricing of it at
    exactly one share vector at every charge, the family's charge lifted by copying included; forgetting the counter
    is exact, node for node; at a fixed frontier the stage step moves the start row alone, and the classes below two
    frontiers agree across them."

Chapter 12: V.D16 (the node counter, the counter skeleton, the charge lifted by copying, the truncated family F_𝒥(P)),
V.D17 (the law of a member on G^𝒥: start row q_k, below it the base's rows conditioned on the count class), V.30(a)-(d).

Oracles (mine, `l1oracle`): the law of a member on G^𝒥 built from V.D17 with the base's class laws p_R(k) summed from
explicit enumerations; the counting sequence of the product by an exact-integer recursion on the product grammar's own
productions (d'_{n+1} = d_n: forgetting is a bijection preserving the node count up to the fresh root); my inverse
chart and fixed point (`oracle`) to price those laws back at random charges; the sizes bounds of V.30(a).

Part A (public `product_skeleton`/`NodeCounter`, no sweep) tests (a), (b), (c) on the battery at the frontiers 1, 2, 3
and 5 (a frontier is dropped on a shape whose product would exceed 6000 productions; "every frontier" is the Lean's,
not this file's), and at frontiers 1, 2, 4 on the epsilon and unit-chain shapes by name. Part B
(`@slow`, one cached sweep stage per instance) reads the library's own stage law: its rows below the start against
V.D17, the lifted charge, the forgetting of its draws, the agreement of the classes below two frontiers.
The member is also priced at a component-supplied family's charge (the Diversity family, solved once on `G^𝒥` and
frozen). Not tested: "exactly one share vector" beyond what the chart bijection (G8, tested in test_g08) already says.
"""


import l1oracle as L
import numpy as np
import oracle as O
import pytest
from conftest_l1 import slow, stage, sweep

import scfg
from grammars import BATTERY, branching, chain, epsilon, mutual, ternary, unit_chain
from scfg.structure import NodeCounter, product_skeleton

NAMES = [f.__name__ for f in BATTERY]


def ref_counts(g):
    return [len(k) for k in L.child_rules(g)]


def size_bound(g, frontier):
    return sum(frontier ** s for s in ref_counts(g)) + frontier


def frontiers_for(g):
    out = []
    for frontier in (1, 2, 3, 5):
        if size_bound(g, frontier) <= 6000:
            out.append(frontier)
    return out


# ------------------------------------------------------------------------------------------- (a) admissible
@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_counter_skeleton_is_admissible_at_every_frontier(make):
    """At the frontiers 1, 2, 3, 5 whose product stays within 6000 productions (size-capped)."""
    g = make()
    assert frontiers_for(g), "at least one frontier is checked on every battery shape"
    for frontier in frontiers_for(g):
        P = product_skeleton(g, NodeCounter(frontier))  # never refused
        gj = P.grammar
        # at most 𝒥 rules over each rule, 𝒥^(number of references of p) productions over each production, 𝒥 fresh start productions
        assert len(gj.rules) <= frontier * len(g.rules) + 1
        assert len(gj.productions) <= size_bound(g, frontier)
        # admissible: priceable at the unit charge, finite solved charge at the start
        p = gj.price(charge=np.ones(len(gj.productions)))
        assert np.all(np.isfinite(p.solved_charge.array))
        assert O.rho(O.mean_matrix(gj, p.probabilities.array)) < 1.0
        # 𝒥 fresh start productions at most; one per attainable class
        starts = [q for q in gj.productions if q.rule == gj.start]
        assert 1 <= len(starts) <= frontier


def test_counter_states_and_no_refusal_with_epsilon_and_unit_chain():
    """Never refused on an empty production (S -> S S | ε) or on a start re-entered only through a unit chain: the
    product is built and is admissible (priced at the unit charge with a finite solved charge, subcritical)."""
    for make in (epsilon, unit_chain):
        g = make()
        for frontier in (1, 2, 4):
            gj = product_skeleton(g, NodeCounter(frontier)).grammar
            p = gj.price(charge=np.ones(len(gj.productions)))
            assert np.all(np.isfinite(p.solved_charge.array))
            assert O.rho(O.mean_matrix(gj, p.probabilities.array)) < 1.0
    assert list(NodeCounter(3).states) == [1, 2, 3]


# ------------------------------------------------------------------------ (b) forgetting is exact, node for node
@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_forgetting_is_a_bijection_preserving_node_count(make):
    """Der(G^𝒥) from the fresh start, counted by my recursion on the product's productions, equals Der(G) shifted by one
    node (the fresh root): d'_{n+1} = d_n at every n."""
    g = make()
    d, _ = L.counting_sequence_dp(g, 10)
    for frontier in frontiers_for(g)[:3]:
        P = product_skeleton(g, NodeCounter(frontier))
        gj = P.grammar
        dj, _ = L.counting_sequence_dp(gj, 11)
        assert dj[2:12] == d[1:11], (frontier, dj, d)
        assert dj[1] == 0  # the fresh root alone is not a derivation


@pytest.mark.parametrize("make", BATTERY, ids=NAMES)
def test_forget_lift_roundtrip_and_node_count(make):
    g = make()
    for frontier in frontiers_for(g)[:2]:
        P = product_skeleton(g, NodeCounter(frontier))
        for t in L.first_derivs(g, 40):
            lifted = P.lift(t)
            assert lifted.size == t.size + 1  # one more node: the fresh root
            assert L.sig(P.forget(lifted)) == L.sig(t)  # node for node
            # the fresh start production selects the class min(n, 𝒥)
            (child,) = lifted.children
            assert P.rule_state[child.rule][1] == min(t.size, frontier)
            assert L.sig(lifted) != L.sig(t)


@pytest.mark.parametrize("make", [branching, ternary, mutual, chain], ids=["branching", "ternary", "mutual", "chain"])
def test_charge_lifted_by_copying_accumulates_exactly(make):
    """Accumulated charge under the lifted charge = the source's accumulated charge + gamma_0 at the fresh root."""
    g = make()
    base = g.price()
    gamma = {(q.rule, q.index): float(c) for q, c in zip(g.productions, base.charge.array)}
    P = product_skeleton(g, NodeCounter(4))
    lifted_charge = {}
    for q in P.grammar.productions:
        o = P.origin[q.key]
        lifted_charge[q.key] = 1.0 if o is None else gamma[(g.productions[o].rule, g.productions[o].index)]
    for t in L.first_derivs(g, 30):
        lt = P.lift(t)
        assert lt.accumulated_charge(lifted_charge) == pytest.approx(t.accumulated_charge(gamma) + 1.0, rel=1e-12)


# --------------------------------------------------------------------------- (c) the law of a member on G^𝒥
def base_class_laws(g, rows, frontier):
    """{(rule, k): p_R(k)} for k < 𝒥 by explicit enumeration, and {(rule, 𝒥): P_R(|t| >= 𝒥)} = 1 - sum."""
    B = L.Brute(g)
    out = {}
    for R in g.rules:
        tot = 0.0
        for k in range(1, frontier):
            v = sum(L.p_derivation(g, s, rows) for s in B.der(R, k))
            out[(R, k)] = v
            tot += v
        out[(R, frontier)] = 1.0 - tot
    return out


def member_law(g, rows, P, frontier, f):
    """V.D17: the law of the member with class factors f[k] (k = 1..𝒥) on the product skeleton."""
    pk = base_class_laws(g, rows, frontier)
    s = g.rules[g.start_index]
    gj = P.grammar
    Z = sum(pk[(s, k)] * f[k] for k in range(1, frontier + 1))
    law = np.zeros(len(gj.productions))
    for j, q in enumerate(gj.productions):
        if q.rule == gj.start:
            k = P.start_state[q.key]
            law[j] = pk[(s, k)] * f[k] / Z
        else:
            R, k = P.rule_state[q.rule]
            o = P.origin[q.key]
            kids = [P.rule_state[x.name] for x in q.body if isinstance(x, scfg.Ref)]
            val = rows[o]
            for key in kids:
                val *= pk[key]
            law[j] = val / pk[(R, k)]
    return law, Z


FAMILY = [branching, ternary, mutual, chain, epsilon]


@pytest.mark.parametrize("make", FAMILY, ids=[f.__name__ for f in FAMILY])
@pytest.mark.parametrize("frontier", [2, 4])
@pytest.mark.parametrize("seed", range(2))
def test_member_is_the_pricing_at_every_charge(make, frontier, seed):
    """Every member of F_𝒥(P) is proper, strictly positive, subcritical on G^𝒥, has forgetting image Q(t) =
    P(t) f_{min(|t|,𝒥)}/Z, and is the pricing of G^𝒥 at the share vector my chart reads off -- at the lifted
    charge and at random positive charges (the library prices those shares to the law)."""
    g = make()
    base = g.price()
    rows = L.prob_dict(base)
    P = product_skeleton(g, NodeCounter(frontier))
    gj = P.grammar
    rng = np.random.default_rng(seed)
    f = {k: float(np.exp(rng.normal(0, 1.2))) for k in range(1, frontier + 1)}
    law, Z = member_law(g, rows, P, frontier, f)
    # proper per rule, strictly positive, subcritical
    assert np.allclose(np.bincount(gj.prod_rule, law, minlength=len(gj.n)), 1.0, atol=1e-9)
    assert np.all(law > 0)
    assert O.rho(O.mean_matrix(gj, law)) < 1.0
    # forgetting image
    pos = {q.key: j for j, q in enumerate(gj.productions)}

    def p_lifted(node):
        v = law[pos[node.production.key]]
        for c in node.children:
            v *= p_lifted(c)
        return v

    for t in L.first_derivs(g, 40):
        n = t.size
        expect = L.p_derivation(g, L.sig(t), rows) * f[min(n, frontier)] / Z
        assert p_lifted(P.lift(t)) == pytest.approx(expect, rel=1e-9)
    # the pricing at the lifted charge and at random charges
    lifted = np.array([1.0 if P.origin[q.key] is None else base.charge.array[P.origin[q.key]] for q in gj.productions])
    charges = [lifted] + [O.random_charge(gj, rng, 1e-2, 1e2) for _ in range(2)]
    for gamma in charges:
        m = O.read_off(gj, gamma, law)
        assert m is not None and np.all(m > 0)
        assert np.allclose(np.bincount(gj.prod_rule, m, minlength=len(gj.n)), gj.n, rtol=1e-9)
        pr = gj.price(charge=gamma, shares=m)
        assert O.rel(pr.probabilities.array, law) < 1e-7


@pytest.mark.parametrize("make", FAMILY, ids=[f.__name__ for f in FAMILY])
@pytest.mark.parametrize("frontier", [2, 4])
def test_member_is_the_pricing_at_a_component_supplied_charge(make, frontier):
    """V.28(c): at a component-supplied family's charge, solved ONCE on the cut of G^𝒥 (I.D4; here the Diversity
    family), the member is the pricing of G^𝒥 (the cut pricing, drawn on G^𝒥) at exactly one share vector, read off by
    the library's import (the chart of the cut skeleton reading off, I.22)."""
    g = make()
    base = g.price()
    rows = L.prob_dict(base)
    P = product_skeleton(g, NodeCounter(frontier))
    gj = P.grammar
    rng = np.random.default_rng(frontier)
    f = {k: float(np.exp(rng.normal(0, 1.0))) for k in range(1, frontier + 1)}
    law, _ = member_law(g, rows, P, frontier, f)
    D = scfg.DiversityCharge()
    imp = gj.import_probabilities(O.law_dict(gj, law), charge=D)
    m = imp.shares.array
    assert np.all(m > 0)
    assert np.allclose(np.bincount(gj.prod_rule, m, minlength=len(gj.n)), gj.n, rtol=1e-9)
    # the family's pricing (a cut pricing) at those shares draws the member; the shares are the only ones that do
    pr = gj.price(charge=D, shares=m)
    assert O.rel(pr.probabilities.array, law) < 1e-7
    m2 = m * np.exp(0.05 * rng.normal(size=len(m)))
    m2 = m2 * (gj.n / np.bincount(gj.prod_rule, m2, minlength=len(gj.n)))[gj.prod_rule]
    if np.max(np.abs(m2 - m) / m) > 1e-3 and (np.bincount(gj.prod_rule) > 1).any():
        assert O.rel(gj.price(charge=D, shares=m2).probabilities.array, law) > 1e-6


def test_member_with_zero_classes_on_the_masked_skeleton():
    """A member of the closure with zero classes is the pricing of the counter skeleton masked at the start to its
    positive classes (I.23): classes 3 and 5 only at 𝒥 = 5 on S -> S S | a."""
    g = branching()
    base = g.price()
    rows = L.prob_dict(base)
    frontier = 5
    P = product_skeleton(g, NodeCounter(frontier), start_states=[3, 5])
    gj = P.grammar
    assert len([q for q in gj.productions if q.rule == gj.start]) == 2
    f = {k: (1.0 if k in (3, 5) else 0.0) for k in range(1, frontier + 1)}
    pk = base_class_laws(g, rows, frontier)
    s = "S"
    Z = pk[(s, 3)] + pk[(s, 5)]
    law = np.zeros(len(gj.productions))
    for j, q in enumerate(gj.productions):
        if q.rule == gj.start:
            k = P.start_state[q.key]
            law[j] = pk[(s, k)] * f[k] / Z
        else:
            R, k = P.rule_state[q.rule]
            kids = [P.rule_state[x.name] for x in q.body if isinstance(x, scfg.Ref)]
            val = rows[P.origin[q.key]]
            for key in kids:
                val *= pk[key]
            law[j] = val / pk[(R, k)]
    gamma = np.random.default_rng(1).uniform(0.5, 2.0, len(gj.productions))
    m = O.read_off(gj, gamma, law)
    assert m is not None
    assert O.rel(gj.price(charge=gamma, shares=m).probabilities.array, law) < 1e-7


# --------------------------------------------------------------- Part B: the library's own stage on its skeleton
@pytest.fixture(scope="module")
def lin2_stage():
    return stage("lin2", 9)  # stage 1 of 'S -> a S | b S | c', frontier in the 40s


@slow
def test_stage_rows_below_the_start_are_the_bases_conditionals(lin2_stage):
    """V.D17/V.30(d): below the start the stage law's rows are P(p|R) prod p_S(k_i)/p_R(k), whatever Q is; the charge
    is lifted by copying; the start row is the stage's class law."""
    st = lin2_stage
    g, _ = sweep("lin2")
    base = g.flat_base()
    rows = L.prob_dict(base)
    pr = st.priced
    gj = pr.grammar
    P = st.product
    frontier = st.frontier
    # the flat law: P(S -> a S) = x (the row is x C/C), P(c) = x/C, so p_k = d_k x^k / C = d_k x^(k-1) P(c)
    d, _ = L.counting_sequence_dp(g, frontier + 1)
    x = rows[0]
    pk = {k: float(d[k]) * x ** (k - 1) * rows[2] for k in range(1, frontier)}
    s_tail = (2 * x) ** (frontier - 1)  # P(|t| >= 𝒥) = sum_{k>=𝒥} (2x)^(k-1) (1 - 2x), by the geometric series
    probs = L.prob_dict(pr)
    pos = {q.key: j for j, q in enumerate(gj.productions)}
    checked = 0
    for j, q in enumerate(gj.productions):
        if q.rule == gj.start:
            continue
        R, k = P.rule_state[q.rule]
        o = P.origin[q.key]
        kids = [P.rule_state[xx.name] for xx in q.body if isinstance(xx, scfg.Ref)]
        val = rows[o]
        for (S, kk) in kids:
            val *= pk[kk] if kk < frontier else s_tail
        den = pk[k] if k < frontier else s_tail
        assert probs[j] == pytest.approx(val / den, rel=1e-6)
        checked += 1
    assert checked > 10
    # the charge is lifted by copying
    for j, q in enumerate(gj.productions):
        o = P.origin[q.key]
        if o is not None:
            assert pr.charge.array[j] == pytest.approx(base.charge.array[o])
    # the start row is the stage's class law (zero classes masked)
    cl = np.asarray(st.member.class_law, dtype=float)
    start_rows = {P.start_state[q.key]: probs[pos[q.key]] for q in gj.productions if q.rule == gj.start}
    for c, n in enumerate(st.member.classes.sizes):
        assert start_rows[int(n)] == pytest.approx(cl[c], rel=1e-6)


@slow
def test_classes_below_two_frontiers_agree_across_them():
    """V.30(d): the rows (and solved charges) of a class below two frontiers agree across stages whose frontiers
    differ; the stage step moves the start row alone."""
    a, b = stage("lin2", 3), stage("lin2", 9)
    Ja, Jb = a.frontier, b.frontier
    assert Ja != Jb
    lo = min(Ja, Jb)

    def table(st):
        out = {}
        pr = st.priced
        pb = L.prob_dict(pr)
        for j, q in enumerate(pr.grammar.productions):
            if q.rule == pr.grammar.start:
                continue
            R, k = st.product.rule_state[q.rule]
            kids = tuple(st.product.rule_state[x.name] for x in q.body if isinstance(x, scfg.Ref))
            if k < lo:
                out[(R, k, st.product.origin[q.key], kids)] = pb[j]
        return out

    ta, tb = table(a), table(b)
    assert ta.keys() == tb.keys() and len(ta) > 10
    for key in ta:
        assert ta[key] == pytest.approx(tb[key], rel=1e-7)
    # solved charges of the classes below both frontiers agree too
    gbar_a, gbar_b = a.priced.solved_charge, b.priced.solved_charge
    na = {k: gbar_a.array[i] for i, k in enumerate(a.priced.grammar.rules) if k != a.priced.grammar.start and a.product.rule_state[k][1] < lo}
    nb = {k: gbar_b.array[i] for i, k in enumerate(b.priced.grammar.rules) if k != b.priced.grammar.start and b.product.rule_state[k][1] < lo}
    assert na.keys() == nb.keys()
    for k in na:
        assert na[k] == pytest.approx(nb[k], rel=1e-6)


@slow
def test_stage_draws_are_derivations_of_the_grammar_with_the_stage_law():
    """The drawn derivations are derivations of YOUR grammar (forgetting exact): every node a production of g with the
    right child rules; the stage's class law is a probability vector. (Six draws of stage 1 are too few for a
    goodness-of-fit test of their sizes; no such test is run.)"""
    g, sw = sweep("lin2")
    st = stage("lin2", 9)
    names = {(q.rule, q.index): q for q in g.productions}
    seen = []
    for count in range(4, 10):  # the draws of stage 1
        t = sw.draw(count, seed=count)
        seen.append(t.size)

        def ok(node):
            q = names[(node.rule, node.production.index)]
            assert q == node.production
            kids = [x.name for x in q.body if isinstance(x, scfg.Ref)]
            assert [c.rule for c in node.children] == kids
            for c in node.children:
                ok(c)

        ok(t)
    assert all(s >= 1 for s in seen)
    law = np.asarray(st.member.class_law)
    assert law.sum() == pytest.approx(1.0, abs=1e-9)
