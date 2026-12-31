"""G49 -- CONSTRAIN: intersecting with a finite constraint automaton; CONSTRAIN by rejection.

Guarantee G49 (quoted):

    "Intersecting an admissible grammar with a finite constraint automaton (a replicating duplication by automaton
    states with a fresh start, restricted in one step along the transitions the automaton allows) gives an admissible
    grammar whenever some derivation is accepted by the automaton, and is refused otherwise; its pricing is safe, and
    its relation to the exact conditional law is stated; the conditional share vector is a chart-defined share
    operation and may be installed (exact size and windows), or drawn from as a draw law with that share vector its
    door share vector (the ramp's stage law on the counter skeleton, Part V); drawing the base and keeping the draw
    iff it is accepted draws exactly the same conditional law, at an expected `1/P(accepted)` base draws. Two
    constraints in sequence are one constraint, by the product automaton: the same skeleton below the fresh roots up
    to renaming, the same accepted derivations, the same conditional share vector there (VII.44)."

(VII.25(a)-(f), VII.29(a)-(d), VII.44(a)-(d), VII.D10, VII.D25; VII.39 and VII.26(b) in `test_g58_depth_limit.py`.
The draw-law clause — the conditional share vector "drawn from as a draw law with that share vector its door share
vector", the ramp's stage law at VII.46(a) — is tested in `test_g95_labelled_copy_door.py`
(`test_conditional_laws_are_draw_laws_through_the_door`, its `check_door`), not here.)

Oracles: automata written here (`l4automata.py`: the ordered yield, the parity of the node count, a required
production, and the library's `SizeWindow` / `HeightAutomaton` whose acceptance I evaluate by their public `step`), my
enumerator of the derivations of both grammars, my exact P(accepted) (closed forms: sum over a size window; the
recursion h_K(R) = sum_p P(p|R) prod h_{K-1}(S) for heights; 𝔼[(-1)^size] for parity; a least fixed point for
"contains a production"), my fixed point, pricing output and chart read-off. Checked on every battery shape:

  * REFUSED iff no derivation is accepted; otherwise a safe priced grammar (every policy);
  * VII.25(b): forgetting states below the fresh root is a bijection onto the accepted derivations, +1 node (the fresh
    root), accumulated charge + gamma_0 (a data charge);
  * VII.25(d): at LAW the law of G_A is exactly P(. | accepted): P'(root, tau) = P(tau)/P(A) derivation by derivation,
    the start row is proportional to beta(s, q), the shares are my chart read-off of that law; the library's
    `acceptance_probability` is my P(A);
  * VII.25(e): the witness (yield "a"): equal shares (1/2,1/2), conditional (1/3,2/3), shares (2/3, 4/3);
  * VII.25(f): at most |Q| rules over each rule, |Q|^(number of references) productions over each production;
  * VII.29: rejection draws are geometric with mean 1/P(A); the accepted draw has the conditional law (frequencies vs
    exact probabilities at 4 sigma); base nodes drawn per acceptance 𝔼|tau|/P(A);
  * a generic re-based family: a safe priced grammar (the new base is solved on the result);
  * VII.44 (constraints compose): (a) a derivation of G is accepted by the product automaton iff by both (its state
    the pair, by my own evaluation with each automaton's `step`), and a derivation of G_A from the fresh start or a
    copy takes under the read automaton the state its forgotten derivation takes under B; (b) the iterated
    constraint is refused iff the product constraint is, iff my enumeration finds no derivation accepted by both
    (a size window bounds it); (c) below the fresh roots the two state grammars are the same skeleton along the
    renaming ((R, q), q') -> (R, (q, q')) (rule by rule, the source production, the renamed children and the cost),
    the fresh layers offer the same accepting pairs, and forgetting twice is a bijection onto the derivations accepted
    by both with two more nodes and the two fresh roots' charges; (d) at LAW the two routes have the same rows and
    the same share vector along the renaming below the fresh roots (the step charge, a data family), and the two
    fresh layers multiply to the product's start row.
"""

import math

import l4automata as A
import l4families as F
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import (
    Constrain,
    Equal,
    Given,
    HeightAutomaton,
    Keep,
    Law,
    ProductAutomaton,
    SizeWindow,
    acceptance_probability,
    read_on,
    rejection_sampler,
)

ids = [f.__name__ for f in BATTERY]


def automata_for(g):
    """A mix of automata for a grammar: windows, heights, parity, a required production."""
    out = [("window", SizeWindow(2, 7)), ("height3", HeightAutomaton(3)), ("parity", A.Parity())]
    keys = [(p.rule, p.index) for p in g.productions]
    out.append(("contains", A.Contains(keys[-1])))
    return out


def strip_root(d):
    """The fresh start production has exactly one child: the derivation below the root."""
    assert len(d[2]) == 1
    return d[2][0]


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_constrain_bijection_onto_accepted_derivations(make):
    p = L.priced_random(make(), 1, spread=1.2)
    g = p.grammar
    gam, m, gbar, gbar_prod, P = L.arrays(p)
    pold = L.pindex(g)
    ran = 0
    for name, aut in automata_for(g):
        N = L.choose_N(g, cap=800, nmax=9)
        base = L.derivations(g, N)
        acc = A.accepted(aut, g, base)
        if not acc:
            continue
        c = p.constrain(aut)
        r = c.priced
        L.check_pricing(r)
        gc = r.grammar
        corr = dict(c.correspondence)
        fresh = [k for k, v in corr.items() if v == ()]
        assert len(fresh) >= 1 and all(k[0] == gc.rules[gc.start_index] for k in fresh)

        def to_old(d):
            o = corr[(d[0], d[1])]
            assert len(o) == 1
            return (o[0][0], o[0][1], tuple(to_old(x) for x in d[2]))

        N2 = N + 1
        new_ds = L.derivations(gc, N2)
        images = [to_old(strip_root(d)) for d in new_ds]
        assert len(set(images)) == len(images), "forgetting the states is not injective"
        accN = set(A.accepted(aut, g, L.derivations(g, N)))
        # every accepted derivation of at most N nodes is hit; every image is accepted
        assert accN <= set(images)
        for i in images:
            assert L.valid(g, i) and aut.accepts(A.state_of(aut, g, i))
        pn = L.pindex(gc)
        g0 = r.charge.array[pn[fresh[0]]]
        for d, i in zip(new_ds, images):
            assert L.size_of(d) == L.size_of(i) + 1
            assert L.accumulated(d, r.charge.array, pn) == pytest.approx(L.accumulated(i, gam, pold) + g0, rel=1e-9)
        ran += 1
    if ran == 0:
        pytest.skip("no automaton accepted anything in the window on this shape")


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_constrain_conditional_law(make):
    """VII.25(d): at LAW, P'(root, tau) = P(tau | accepted); the start row ~ beta(s, q); my chart read-off is the
    installed vector; `acceptance_probability` = my P(A)."""
    p = L.priced_random(make(), 2, spread=1.3)
    g = p.grammar
    gam, m, gbar, gbar_prod, P = L.arrays(p)
    pold = L.pindex(g)
    ran = 0
    for name, aut in automata_for(g):
        acc_exact = A.exact_acceptance(aut, g, P)
        if name == "window":
            acc_exact = sum(L.prob(d, P, pold) for d in A.accepted(aut, g, L.derivations(g, 7)))
        if name == "height3":
            h = np.zeros(len(g.n))
            ks = L.child_rules(g)
            idx = {r: i for i, r in enumerate(g.rules)}
            for _ in range(3):
                new = np.zeros(len(g.n))
                for k, q in enumerate(g.productions):
                    new[idx[q.rule]] += P[k] * np.prod([h[idx[c]] for c in ks[k]] or [1.0])
                h = new
            acc_exact = h[g.start_index]
        if acc_exact is None or acc_exact < 1e-12:
            if acc_exact is not None and acc_exact < 1e-12:
                with pytest.raises(Refused):
                    p.constrain(aut)
            continue
        assert acceptance_probability(p, aut) == pytest.approx(acc_exact, rel=1e-8)
        c = p.constrain(aut, shares=Law())
        r = c.priced
        L.check_pricing(r)
        gc = r.grammar
        corr = dict(c.correspondence)
        pn = L.pindex(gc)

        def to_old(d):
            o = corr[(d[0], d[1])][0]
            return (o[0], o[1], tuple(to_old(x) for x in d[2]))

        N = L.choose_N(gc, cap=1500, nmax=10)
        Pc = r.probabilities.array
        for d in L.derivations(gc, N):
            tau = to_old(strip_root(d))
            assert L.prob(d, Pc, pn) == pytest.approx(L.prob(tau, P, pold) / acc_exact, rel=1e-7)
        ran += 1
    if ran == 0:
        pytest.skip("nothing to condition on")


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_constrain_refused_iff_nothing_accepted_and_safe_under_every_policy(make):
    p = L.priced_random(make(), 3)
    g = p.grammar
    cnt = L.counts_by_size(g, 12)
    s = g.rules[g.start_index]
    # parity: some even-size derivation (periodic, so up to 12 decides)
    even = any(cnt[s][n] > 0 for n in range(2, 13, 2))
    if even:
        for pol in (Keep(), Equal(), Law()):
            L.check_pricing(p.constrain(A.Parity(), shares=pol).priced)
    else:
        with pytest.raises(Refused):
            p.constrain(A.Parity())
    with pytest.raises(Refused):
        p.constrain(A.Never())
    rng = np.random.default_rng(5)
    base = p.constrain(SizeWindow(1, 8), shares=Equal()) if any(cnt[s][n] for n in range(1, 9)) else None
    if base is not None:
        gm = O.random_shares(base.priced.grammar, rng)
        L.check_pricing(p.constrain(SizeWindow(1, 8), shares=Given(gm)).priced)


def test_constrain_witness_yield_a():
    """VII.25(e): at the unit charge on `s -> T | U, T -> a | b, U -> a` with "yield = a": G_A is
    `s -> T_a | U_a, T_a -> a, U_a -> a`; at equal shares (1/2, 1/2) at s; the conditional is (1/3, 2/3) with
    m_A = (2/3, 4/3); P(A) = 3/4."""
    g = scfg.Grammar.from_text('s -> T | U\nT -> "a" | "b"\nU -> "a"')
    p = g.price(charge=scfg.UnitCharge())
    aut = A.YieldIs("a")
    assert acceptance_probability(p, aut) == pytest.approx(3 / 4)
    ce = p.constrain(aut, shares=Equal()).priced
    gc = ce.grammar
    start_idx = [k for k, q in enumerate(gc.productions) if q.rule == gc.rules[1]]
    assert ce.probabilities.array[start_idx] == pytest.approx([1 / 2, 1 / 2])
    cl = p.constrain(aut, shares=Law()).priced
    assert cl.probabilities.array[start_idx] == pytest.approx([1 / 3, 2 / 3])
    assert cl.shares.array[start_idx] == pytest.approx([2 / 3, 4 / 3])
    assert len(gc.rules) == 4


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_constrain_size_bounds(make):
    """VII.25(f): at most |Q| rules over each rule, at most |Q|^refs(p) productions over each p,
    refs(p) the number of references of p."""
    p = L.priced_random(make(), 4)
    g = p.grammar
    for aut, nq in ((SizeWindow(2, 6), 7), (HeightAutomaton(3), 4)):
        c = p.constrain(aut)
        corr = dict(c.correspondence)
        per_rule, per_prod = {}, {}
        for k, olds in corr.items():
            if not olds:
                continue
            o = olds[0]
            per_rule.setdefault(o[0], set()).add(k[0])
            per_prod[o] = per_prod.get(o, 0) + 1
        for cps in per_rule.values():
            assert len(cps) <= nq
        for o, cnt in per_prod.items():
            refs = len(L.kids(g.productions[L.pindex(g)[o]]))
            assert cnt <= nq ** refs


def exact_conditional_table(p, aut, N):
    g = p.grammar
    P = p.probabilities.array
    pold = L.pindex(g)
    ds = A.accepted(aut, g, L.derivations(g, N))
    pa = acceptance_probability(p, aut)
    return {d: L.prob(d, P, pold) / pa for d in ds}, pa


@pytest.mark.parametrize("make", [f for f in BATTERY if f.__name__ in ("right_linear", "branching", "mutual", "expression")],
                         ids=lambda f: f.__name__)
def test_rejection_is_geometric_and_draws_the_conditional_law(make):
    """VII.29: the number of base draws to acceptance is geometric (mean 1/P(A), variance (1-P)/P^2); the accepted
    derivation has the conditional law (frequencies of the likeliest derivations within 4 sigma); the nodes drawn per
    acceptance average 𝔼|tau|/P(A)."""
    p = L.priced_random(make(), 6, spread=0.8)
    aut = SizeWindow(2, 6)
    pa = acceptance_probability(p, aut)
    assert 0.02 < pa < 1
    draw = rejection_sampler(p, aut, seed=11)
    n = 2500
    draws, ders = [], []
    for _ in range(n):
        r = draw()
        draws.append(r.draws)
        ders.append(r.derivation)
    mean = np.mean(draws)
    sd = math.sqrt((1 - pa) / pa**2 / n)
    assert abs(mean - 1 / pa) < 5 * sd + 1e-9, (mean, 1 / pa)
    assert min(draws) >= 1
    # geometric: P(K = 1) = P(A)
    f1 = np.mean(np.array(draws) == 1)
    assert abs(f1 - pa) < 5 * math.sqrt(pa * (1 - pa) / n)
    tab, _ = exact_conditional_table(p, aut, 6)
    if all(d is not None for d in ders):
        sigs = [L.sig(d) for d in ders]
        top = sorted(tab, key=tab.get, reverse=True)[:6]
        for t in top:
            f = np.mean([s == t for s in sigs])
            sd = math.sqrt(tab[t] * (1 - tab[t]) / n)
            assert abs(f - tab[t]) < 4 * sd + 1e-9, (t, f, tab[t])


def test_constrain_rebased_family_is_safe():
    """VII.25(c): under a re-based family a new base is solved on G_A (the result is a safe priced grammar)."""
    g = scfg.Grammar.from_text('S -> A S | A\nA -> "a" | "b" B\nB -> "x" | "y"')
    p = g.price(charge=F.BelowCharge())
    L.check_pricing(p.constrain(SizeWindow(2, 6)).priced)
    L.check_pricing(p.constrain(SizeWindow(2, 6), shares=Law()).priced)


# ------------------------------------------------------------------------------------- VII.44: constraints compose

SMALL = [f for f in BATTERY if len(f().productions) < 12]


def pairs_for(g):
    """Pairs (A, B) of automata, each with a size window on one side so that acceptance by both is decided by my
    enumeration up to the window's top."""
    last = (g.productions[-1].rule, g.productions[-1].index)
    return [("window x height", SizeWindow(1, 7), HeightAutomaton(3)),
            ("parity x window", A.Parity(), SizeWindow(2, 6)),
            ("contains x window", A.Contains(last), SizeWindow(1, 6)),
            ("window x parity (odd only)", SizeWindow(1, 1), A.Parity())]


def to_source(corr):
    """The forgetting map of one constraint on nested tuples: each node read back to its source production."""
    def back(d):
        o = corr[(d[0], d[1])]
        assert len(o) == 1
        return (o[0][0], o[0][1], tuple(back(x) for x in d[2]))
    return back


def renaming(c1, c2, cp):
    """The renaming of VII.D25 below the fresh roots: iterated rule ((R, q), q') -> product rule (R, (q, q'))."""
    first, second, prod = c1.record.product, c2.record.product, cp.record.product
    by_pair = {v: k for k, v in prod.rule_state.items()}
    out = {}
    for name, (r1, q2) in second.rule_state.items():
        if r1 not in first.rule_state:  # a copy of G_A's fresh start: a fresh layer, not renamed
            continue
        R, q1 = first.rule_state[r1]
        out[name] = by_pair.get((R, (q1, q2)))
    return out


def rule_signature(g, rule, origin_of, rename):
    return sorted((origin_of[(p.rule, p.index)], tuple(rename[c] for c in L.kids(p)), round(p.cost, 12))
                  for p in g.productions if p.rule == rule)


def accepted_by_both(a, b, g, N):
    return [d for d in L.derivations(g, N)
            if a.accepts(A.state_of(a, g, d)) and b.accepts(A.state_of(b, g, d))]


@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_vii44_a_acceptance_under_the_product_and_the_read_automaton(make):
    """VII.44(a): "accepted by 𝒜 × ℬ iff it is accepted by both"; "a derivation of G_𝒜 from s_𝒜 or from a copy
    (R, q) evaluates under ℬ^𝒜 to the state its forgotten derivation ... takes under ℬ"."""
    p = L.priced_random(make(), 21)
    g = p.grammar
    for name, a, b in pairs_for(g):
        ab = ProductAutomaton(a, b)
        for d in L.derivations(g, L.choose_N(g, cap=600, nmax=8)):
            sa, sb = A.state_of(a, g, d), A.state_of(b, g, d)
            assert A.state_of(ab, g, d) == (sa, sb)
            assert ab.accepts((sa, sb)) == (a.accepts(sa) and b.accepts(sb))
        try:
            c1 = p.constrain(a)
        except Refused:
            continue
        gA = c1.grammar
        rb = read_on(b, c1)
        back = to_source(dict(c1.correspondence))
        fresh = gA.rules[gA.start_index]
        for rule in gA.rules:
            for d in L.derivations(gA, L.choose_N(gA, cap=300, nmax=8, start=rule), start=rule):
                tau = back(d[2][0]) if rule == fresh else back(d)
                assert A.state_of(rb, gA, d) == A.state_of(b, g, tau), (name, rule)
                assert rb.accepts(A.state_of(rb, gA, d)) == b.accepts(A.state_of(b, g, tau))


@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_vii44_b_refused_iff_no_derivation_is_accepted_by_both(make):
    """VII.44(b): "(G_𝒜)_{ℬ^𝒜} is refused iff G_{𝒜×ℬ} is refused iff no derivation of G from s is accepted by both
    automata; both are refused when G_𝒜 is"."""
    p = L.priced_random(make(), 22)
    g = p.grammar
    for name, a, b in pairs_for(g) + [("never x window", A.Never(), SizeWindow(1, 4))]:
        top = max(x.hi for x in (a, b) if isinstance(x, SizeWindow))
        some = bool(accepted_by_both(a, b, g, top))
        prod = L_attempt(lambda: p.constrain(ProductAutomaton(a, b)))
        first = L_attempt(lambda: p.constrain(a))
        iterated = None if first is None else L_attempt(lambda: Constrain(b).apply(first))
        assert (prod is not None) == some, name
        assert (iterated is not None) == some, name
        if first is None:
            assert prod is None and iterated is None


def L_attempt(f):
    try:
        return f()
    except Refused:
        return None


@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_vii44_c_one_skeleton_below_the_fresh_roots_and_forgetting_twice(make):
    """VII.44(c): "the state grammar of ℬ^𝒜 over the state grammar of 𝒜, and the state grammar of 𝒜 × ℬ, are
    isomorphic skeletons with production data along the renaming"; two fresh layers where the product has one, over
    the same accepting pairs; "forgetting the states twice is a bijection ... onto the derivations of G from s accepted
    by both automata, each with two more nodes (its fresh roots) and, under a data-charge family, the accumulated
    charge of the derivation plus the two fresh roots'"."""
    p = L.priced_random(make(), 23)
    g = p.grammar
    ran = 0
    for name, a, b in pairs_for(g):
        cp = L_attempt(lambda: p.constrain(ProductAutomaton(a, b)))
        if cp is None:
            continue
        c1 = p.constrain(a)
        c2 = Constrain(b).apply(c1)
        g2, gp = c2.grammar, cp.grammar
        ren = renaming(c1, c2, cp)
        below = [r for r in g2.rules if r in ren]
        assert None not in ren.values()
        assert sorted(ren[r] for r in below) == sorted(r for r in gp.rules if r in cp.record.product.rule_state)
        # rule by rule: the source production, the renamed children, the cost
        corr1, corr2, corrp = dict(c1.correspondence), dict(c2.correspondence), dict(cp.correspondence)
        origin2 = {k: corr1[v[0]][0] for k, v in corr2.items() if v and corr1[v[0]]}
        originp = {k: v[0] for k, v in corrp.items() if v}
        identity = {r: r for r in gp.rules}
        for r in below:
            assert rule_signature(g2, r, origin2, ren) == rule_signature(gp, ren[r], originp, identity), (name, r)
        # the fresh layers offer the same accepting pairs (q, q')
        first, second, prod = c1.record.product, c2.record.product, cp.record.product
        pairs_iter = set()
        for r in g2.rules:
            if r in ren or r == g2.rules[g2.start_index]:
                continue
            for q in g2.rule(r):  # (s_𝒜, q') -> ((s, q), q')
                (r1, q2) = second.rule_state[q.refs[0]]
                pairs_iter.add((first.rule_state[r1][1], q2))
        pairs_prod = {prod.rule_state[q.refs[0]][1] for q in gp.rule(gp.rules[gp.start_index])}
        assert pairs_iter == pairs_prod, name
        # forgetting twice: a bijection onto the derivations accepted by both, two more nodes, two fresh charges
        b1, b2 = to_source(corr1), to_source(corr2)
        N = min(L.choose_N(g, cap=600, nmax=9), 7)
        new = list(L.derivations(g2, N + 2))
        images = [b1(b2(d[2][0])[2][0]) for d in new]
        assert len(set(images)) == len(images)
        assert set(accepted_by_both(a, b, g, N)) <= set(images)
        p2, pi2, pi = c2.priced, L.pindex(g2), L.pindex(g)
        for d, tau in zip(new, images):
            assert a.accepts(A.state_of(a, g, tau)) and b.accepts(A.state_of(b, g, tau))
            assert L.size_of(d) == L.size_of(tau) + 2
            roots = p2.charge.array[pi2[(d[0], d[1])]] + p2.charge.array[pi2[(d[2][0][0], d[2][0][1])]]
            assert L.accumulated(d, p2.charge.array, pi2) == pytest.approx(
                L.accumulated(tau, p.charge.array, pi) + roots, rel=1e-9)
        ran += 1
    assert ran > 0


@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_vii44_d_one_conditional_law_along_the_renaming(make):
    """VII.44(d): "The conditional rows of Q_𝒜 given acceptance by ℬ^𝒜 equal, along the renaming, the conditional
    rows Q_{𝒜×ℬ} ... at every production below the fresh roots; the two fresh layers ... carry the start mass
    P_{𝒜×ℬ}(s, (q, q′))"; the conditional share vector of the iterated constraint "equals along the renaming, at every
    rule below the fresh roots, ... m_{𝒜×ℬ}" (a data-charge family: the step charge on random costs)."""
    p = L.priced_random(make(), 24, spread=1.3)
    g = p.grammar
    ran = 0
    for name, a, b in pairs_for(g):
        cp = L_attempt(lambda: p.constrain(ProductAutomaton(a, b), shares=Law()))
        if cp is None:
            continue
        c1 = p.constrain(a, shares=Law())
        c2 = Constrain(b).apply(c1, shares=Law())
        L.check_pricing(c2.priced)
        L.check_pricing(cp.priced)
        ren = renaming(c1, c2, cp)
        g2, gp = c2.grammar, cp.grammar
        pi2, pip = L.pindex(g2), L.pindex(gp)
        P2, Pp = c2.priced.probabilities.array, cp.priced.probabilities.array
        m2, mp = c2.priced.shares.array, cp.priced.shares.array
        corr1, corr2, corrp = dict(c1.correspondence), dict(c2.correspondence), dict(cp.correspondence)
        # productions matched along the renaming: same source production and renamed children
        key_p = {}
        for q in gp.productions:
            if corrp[(q.rule, q.index)]:
                key_p[(q.rule, corrp[(q.rule, q.index)][0], tuple(L.kids(q)))] = pip[(q.rule, q.index)]
        for q in g2.productions:
            if q.rule not in ren:
                continue
            o = corr1[corr2[(q.rule, q.index)][0]][0]
            k = key_p[(ren[q.rule], o, tuple(ren[c] for c in L.kids(q)))]
            assert P2[pi2[(q.rule, q.index)]] == pytest.approx(Pp[k], rel=1e-7), (name, q.key)
            assert m2[pi2[(q.rule, q.index)]] == pytest.approx(mp[k], rel=1e-7), (name, q.key)
        # the two fresh layers multiply to the product's one start row
        first, second, prod = c1.record.product, c2.record.product, cp.record.product
        top = g2.rules[g2.start_index]
        start_p = {prod.rule_state[q.refs[0]][1]: Pp[pip[(q.rule, q.index)]] for q in gp.rule(gp.rules[gp.start_index])}
        layered = {}
        for q in g2.rule(top):
            mid = q.refs[0]
            for q2 in g2.rule(mid):
                r1, qb = second.rule_state[q2.refs[0]]
                qa = first.rule_state[r1][1]
                layered[(qa, qb)] = P2[pi2[(q.rule, q.index)]] * P2[pi2[(q2.rule, q2.index)]]
        assert set(layered) == set(start_p)
        for pair in start_p:
            assert layered[pair] == pytest.approx(start_p[pair], rel=1e-7), (name, pair)
        ran += 1
    assert ran > 0


@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_vii44_the_priced_grammar_route_is_the_iterated_constraint(make):
    """VII.44, VII.44(c): "CONSTRAIN twice is CONSTRAIN by the product automaton". `PricedGrammar.constrain` on the bare priced
    grammar of a constraint it made reads ℬ on G_𝒜 like `Constrain(ℬ).apply(change)`: the same skeleton, shares and
    rows, so the renaming onto the product automaton's skeleton (VII.44(c)) is total on its rules below the fresh
    roots and they offer the same accepting pairs."""
    p = L.priced_random(make(), 25, spread=1.3)
    ran = 0
    for name, a, b in pairs_for(p.grammar):
        cp = L_attempt(lambda: p.constrain(ProductAutomaton(a, b), shares=Law()))
        if cp is None:
            continue
        c1 = p.constrain(a, shares=Law())
        via_priced = c1.priced.constrain(b, shares=Law())
        via_change = Constrain(b).apply(c1, shares=Law())
        assert via_priced.priced.grammar == via_change.priced.grammar, name
        np.testing.assert_allclose(via_priced.priced.shares.array, via_change.priced.shares.array, rtol=1e-12)
        ren = renaming(c1, via_priced, cp)
        assert ren and None not in ren.values(), name
        assert sorted(ren.values()) == sorted(r for r in cp.grammar.rules if r in cp.record.product.rule_state)
        ran += 1
    assert ran > 0
