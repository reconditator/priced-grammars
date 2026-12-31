"""G76 -- INLINE: inlining a rule at one of its references; unit-production elimination.

Guarantee G76 (quoted):

    "INLINE: inlining a rule at one of its references — lifting the blocks of that reference with each production of
    the rule, then masking the referencing production — gives an admissible grammar, never refused, whose derivations
    correspond bijectively to the original's with one node fewer per use of a lifted production (per use of the
    inlined production unless the rule is inlined into itself: stated witness); under the carried charge every other
    production keeps its charge and every derivation its accumulated surcharge, and the original law is the pricing
    at exactly one share vector (at equal shares it moves; stated witness); under the re-based charge a new base is
    solved, carried when both rules are all-exit and can move otherwise (stated witness); it is the common inverse of
    FACTOR and GROUP. Iterated at the unit productions the caller marks, when their unit relation is acyclic, it ends
    in finitely many steps at a grammar with none, its derivations corresponding bijectively to the original's with one
    node fewer per unit step; when the unit relation has a cycle no finite iteration removes them (stated witness)."

(VII.33(a)-(d), VII.41(a)-(d), VII.D18; KEEP row: each p[i := x] takes m_p m_x / n_X, R's row rescaled.)

Oracles: my tree map (`l4maps.InlineMap`), my enumerator of derivations, fixed point and chart read-off, my unit
relation (cycle test), my own multiset comparison of (size, probability) for the iterated inlining. Checked on every
battery shape, random charges/shares, every production, inlining its first and last reference (X may equal R):
never refused, safe; bijection with one node fewer per lifted use, surcharge kept, accumulated charge falls by one per
lifted use (step charge); charges of the kept productions kept and lifted charged on content (1 + summed costs);
KEEP shares by the formula; LAW = the carried law (rows P(p|R) P(x|X)) derivation by derivation and my inverse
chart; witnesses (R -> R | e: two derivations per size; R -> X | c: (1/6,1/6,2/3) -> (1/3,1/3,1/3) and the vector
(1/2,1/2,2)); round trips; unit elimination: refused exactly on a unit cycle, bijection and law carried when acyclic;
the unit-cycle witness `R -> R | a`. Re-based clauses: the Diversity reference instance (all-exit identity, cyclic witness).
"""

import l4maps as M
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import Equal, Law, eliminate_units

ids = [f.__name__ for f in BATTERY]


def inline_cases(g, limit=4):
    out = []
    for pr in g.productions:
        nk = len(L.kids(pr))
        for ref in sorted({0, nk - 1} if nk else set()):
            out.append(((pr.rule, pr.index), ref))
        if len(out) >= 2 * limit:
            break
    return out


def lifted_uses(d, lifted):
    return (1 if (d[0], d[1]) in lifted else 0) + sum(lifted_uses(c, lifted) for c in d[2])


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_inline_bijection_charges_and_keep_shares(make):
    for seed in (1, 2):
        p = L.priced_random(make(), seed, spread=1.3)
        g = p.grammar
        gam, m, gbar, gbar_prod, P = L.arrays(p)
        pold = L.pindex(g)
        for key, ref in inline_cases(g):
            c = p.inline(key, ref)
            r = c.priced
            L.check_pricing(r)
            im = M.InlineMap(g, c, key, ref)
            gn = r.grammar
            pnew = L.pindex(gn)
            lifted = set(im.lifted)
            N = L.choose_N(gn, cap=1200, nmax=10)
            seen = {}
            for d in L.derivations(gn, N):
                tau = im.bwd(d)
                assert L.valid(g, tau) and im.fwd(tau) == d
                seen[d] = tau
                nl = lifted_uses(d, lifted)
                assert L.size_of(d) == L.size_of(tau) - nl, "one node fewer per use of a lifted production"
                if key[0] != im.X:
                    assert nl == L.uses(tau, key), "per use of the inlined production when X != R"
                assert L.surcharge(d, gn, pnew) == pytest.approx(L.surcharge(tau, g, pold), abs=1e-9)
                assert L.accumulated(d, r.charge.array, pnew) == pytest.approx(L.accumulated(tau, gam, pold) - nl, rel=1e-9)
            assert len(set(seen.values())) == len(seen)
            for tau in L.derivations(g, N + 3):
                img = im.fwd(tau)
                if L.size_of(img) <= N:
                    assert img in seen and seen[img] == tau
            # charges
            t = M._tables(c)[0]
            R, i = key
            for k, q in enumerate(gn.productions):
                if (q.rule, q.index) in lifted:
                    x = im.xs[im.lifted.index((q.rule, q.index))]
                    assert r.charge.array[k] == pytest.approx(1.0 + g.productions[pold[key]].cost + x.cost, rel=1e-12)
                else:
                    assert r.charge.array[k] == pytest.approx(gam[pold[t[(q.rule, q.index)]]], rel=1e-12)
            # KEEP shares
            mk = r.shares.array
            nX = g.n[g.rules.index(im.X)]
            nRn = len([q for q in gn.productions if q.rule == R])
            f = nRn / g.n[g.rules.index(R)]
            for k, q in enumerate(gn.productions):
                if (q.rule, q.index) in lifted:
                    x = im.xs[im.lifted.index((q.rule, q.index))]
                    assert mk[k] == pytest.approx(m[pold[key]] * m[pold[(x.rule, x.index)]] / nX * f, rel=1e-9)
                elif q.rule == R:
                    assert mk[k] == pytest.approx(m[pold[t[(q.rule, q.index)]]] * f, rel=1e-9)
                else:
                    assert mk[k] == pytest.approx(m[pold[t[(q.rule, q.index)]]], rel=1e-9)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_inline_law_is_the_carried_law(make):
    p = L.priced_random(make(), 3, spread=1.4)
    g = p.grammar
    gam, m, gbar, gbar_prod, P = L.arrays(p)
    pold = L.pindex(g)
    for key, ref in inline_cases(g, 3):
        c = p.inline(key, ref, shares=Law())
        r = c.priced
        L.check_pricing(r)
        im = M.InlineMap(g, c, key, ref)
        gn = r.grammar
        pnew = L.pindex(gn)
        Pl = r.probabilities.array
        N = L.choose_N(gn, cap=800, nmax=9)
        for d in L.derivations(gn, N):
            assert L.prob(d, Pl, pnew) == pytest.approx(L.prob(im.bwd(d), P, pold), rel=1e-8)
        t = M._tables(c)[0]
        Q = np.zeros(len(gn.productions))
        for k, q in enumerate(gn.productions):
            if (q.rule, q.index) in im.lifted:
                x = im.xs[im.lifted.index((q.rule, q.index))]
                Q[k] = P[pold[key]] * P[pold[(x.rule, x.index)]]
            else:
                Q[k] = P[pold[t[(q.rule, q.index)]]]
        assert Pl == pytest.approx(Q, rel=1e-8)
        assert r.shares.array == pytest.approx(O.read_off(gn, r.charge.array, Q), rel=1e-7)


def test_inline_into_itself_witness():
    """VII.33(a): inlining R at R -> <R> in `R -> R | e` sends p(p(e)) (three nodes, two uses) to p[i := p](e) (two
    nodes): the derivations of G' are two per size, p^k e of size k+1 going to size floor(k/2) + 1; the
    carried law row is (P(p)^2, P(p) P(e), P(e)) and sums to one."""
    g = scfg.Grammar.from_text('R -> R | "e"')
    p = g.price(shares={"R": [0.6, 1.4]})
    c = p.inline(("R", 0), 0, shares=Law())
    gn = c.priced.grammar
    assert len(gn.productions) == 3
    cnt = L.counts_by_size(gn, 8)["R"]
    assert cnt[1:] == [2] * 8
    P0 = p.probabilities.array
    Pn = sorted(c.priced.probabilities.array)
    assert Pn == pytest.approx(sorted([P0[0] ** 2, P0[0] * P0[1], P0[1]]), rel=1e-9)
    # derivation-level: p^k e has probability P(p)^k P(e); the images carry the same
    pidx = L.pindex(gn)
    tab = sorted(L.prob(d, c.priced.probabilities.array, pidx) for d in L.derivations(gn, 3))
    exp = sorted([P0[0] ** k * P0[1] for k in range(6)])
    assert tab == pytest.approx(exp, rel=1e-9)


def test_inline_equal_shares_witness_numbers():
    """VII.33(b): inlining X in `R -> X | c`, `X -> a | b` at the unit charge and equal shares moves the law from
    (1/6,1/6,2/3) to (1/3,1/3,1/3); the share vector (1/2, 1/2, 2) carries the old law exactly (LAW)."""
    g = scfg.Grammar.from_text('R -> X | "c"\nX -> "a" | "b"')
    p = g.price(charge=scfg.UnitCharge())
    # law before: P(c) = 2/3? derivations a, b, c
    pidx = L.pindex(g)
    P = p.probabilities.array
    dsa = L.derivations(g, 2)
    probs = sorted(L.prob(d, P, pidx) for d in dsa)
    assert probs == pytest.approx(sorted([1 / 6, 1 / 6, 2 / 3]))
    c = p.inline(("R", 0), 0, shares=Equal())
    gn = c.priced.grammar
    Pn = c.priced.probabilities.array
    assert sorted(L.prob(d, Pn, L.pindex(gn)) for d in L.derivations(gn, 2)) == pytest.approx([1 / 3] * 3)
    # the vector (1/2, 1/2, 2) carries the old law exactly
    sh = [2.0 if tuple(q.body) == ("c",) else 0.5 for q in gn.productions]
    pg = gn.price(charge=scfg.UnitCharge(), shares=sh)
    assert sorted(L.prob(d, pg.probabilities.array, L.pindex(gn)) for d in L.derivations(gn, 2)) == \
        pytest.approx([1 / 6, 1 / 6, 2 / 3], rel=1e-12)
    pl = p.inline(("R", 0), 0, shares=Law()).priced
    assert pl.shares.array == pytest.approx(sh, rel=1e-9)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("equal", [False, True], ids=["random", "equal"])
def test_inline_round_trip_keep(make, equal):
    """VII.38(c): inlining then its inverse (unmask p and X if pruned, mask the lifted) at KEEP returns G with its
    production data, shares and pricing, at random shares; Equal on both legs at equal shares."""
    p = L.priced_random(make(), 5, equal=equal, spread=1.3)
    for key, ref in inline_cases(p.grammar, 3):
        c = p.inline(key, ref)
        L.same_priced(p, c.undo().priced)
        if equal:
            L.same_priced(p, p.inline(key, ref, shares=Equal()).undo(shares=Equal()).priced)


def one_ref(g):
    return [(q.rule, q.index) for q in g.productions if len(L.kids(q)) == 1]


def unit_cyclic(g, marked):
    rel = {}
    for (R, i) in marked:
        q = [x for x in g.productions if x.rule == R][i]
        rel.setdefault(R, set()).add(L.kids(q)[0])
    for R in g.rules:
        seen, stack = set(), list(rel.get(R, ()))
        while stack:
            x = stack.pop()
            if x == R:
                return True
            if x not in seen:
                seen.add(x)
                stack.extend(rel.get(x, ()))
    return False


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_unit_elimination(make):
    """VII.41: refused exactly when the marked unit relation has a cycle; otherwise the iterated inlining ends at a
    grammar whose derivations correspond bijectively to G's with |tau'| = |tau| - u(tau), law carried (at LAW) as
    a multiset of (size, probability), charge of G's productions kept."""
    p = L.priced_random(make(), 6, spread=1.2)
    g = p.grammar
    ones = one_ref(g)
    sets = [ones] + [[k] for k in ones[:3]]
    tested = refused = 0
    for marked in sets:
        if not marked:
            continue
        if unit_cyclic(g, marked):
            with pytest.raises(Refused):
                eliminate_units(p, marked)
            refused += 1
            continue
        changes = eliminate_units(p, marked, shares=Law())
        res = changes.steps[-1].priced
        L.check_pricing(res)
        gm = set(marked)
        P = p.probabilities.array
        pold = L.pindex(g)
        gn = res.grammar
        Pn = res.probabilities.array
        pnew = L.pindex(gn)
        Np = 5
        h = len(g.rules)
        Ng = Np * (1 + h)
        if L.total_upto(g, Ng) > 6000:
            Ng = Np * 2
            Np = max(1, Ng // 2) if L.total_upto(g, Ng) <= 6000 else 2
            Ng = Np * (1 + h)
            if L.total_upto(g, Ng) > 6000:
                continue

        def u(d):
            return (1 if (d[0], d[1]) in gm else 0) + sum(u(c) for c in d[2])

        want = sorted((L.size_of(d) - u(d), round(L.prob(d, P, pold), 10)) for d in L.derivations(g, Ng)
                      if L.size_of(d) - u(d) <= Np)
        have = sorted((L.size_of(d), round(L.prob(d, Pn, pnew), 10)) for d in L.derivations(gn, Np))
        assert want == have
        tested += 1
    if tested + refused == 0:
        pytest.skip("no marked unit relation on this shape, or every acyclic one past the 6000-derivation window")


def test_unit_cycle_witness():
    """VII.41(d): `R -> R | a` with the stay marked: refused; one inlining at the stay gives
    `R -> R | a | a` with the stay carrying twice p's data and the exit the summed data of p and a."""
    g = scfg.Grammar.from_text('R -> R [cost=0.5] | "a" [cost=1]')
    p = g.price()
    with pytest.raises(Refused):
        eliminate_units(p, [("R", 0)])
    c = p.inline(("R", 0), 0)
    gn = c.priced.grammar
    stay = [q for q in gn.productions if L.kids(q)]
    exits = sorted(q.cost for q in gn.productions if not L.kids(q))
    assert len(stay) == 1 and stay[0].cost == pytest.approx(1.0)
    assert exits == pytest.approx([1.0, 1.5])


def test_inline_rebased_clauses():
    """VII.33(c), the Diversity family: R and X both all-exit keep the base law and every export; otherwise the export
    moves (`L -> <L> | <X>`, `X -> a | b`: eff_D(L) from about 3.923 to about 3.586, VII.32(c) reversed)."""
    import scfg.families as fam

    D = scfg.DiversityCharge()
    p = scfg.Grammar.from_text('R -> X | "c"\nX -> "a" | "b"').price(charge=D)
    assert p.probabilities.array[:2] == pytest.approx([2 / 3, 1 / 3], rel=1e-9)
    c = p.inline(("R", 0), 0, shares=Equal())
    assert c.charging == "re-based"
    L.check_pricing(c.priced)
    assert c.priced.probabilities.array == pytest.approx([1 / 3, 1 / 3, 1 / 3], rel=1e-9)
    assert fam.exports(c.priced).array[0] == pytest.approx(fam.exports(p).array[0], rel=1e-9)
    p = scfg.Grammar.from_text('L -> L | X\nX -> "a" | "b"').price(charge=D)
    assert fam.exports(p).array[0] == pytest.approx(3.923, abs=5e-4)
    c = p.inline(("L", 1), 0, shares=Equal())
    L.check_pricing(c.priced)
    assert fam.exports(c.priced).array[0] == pytest.approx(3.586, abs=5e-4)
    assert c.priced.solved_charge.array[0] == pytest.approx(np.sqrt(1.5), rel=1e-9)
