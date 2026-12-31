"""G75 -- GROUP: gathering productions of a rule under a fresh rule.

Guarantee G75 (quoted):

    "GROUP: gathering some productions of a rule under a fresh rule gives an admissible grammar whose derivations
    correspond bijectively to the original's, with one extra node per use of a grouped production; under the carried
    charge every production but the new one keeps its charge and every derivation its accumulated surcharge, and the
    original law is the pricing at exactly one share vector (at equal shares it moves; stated witness); under the
    re-based charge a new base is solved, and the reference instance's base is carried when the grouped rule is all-exit
    and can move otherwise (stated witness: the export moves in a cyclic component); inlining the fresh rule undoes
    it."

(VII.32(a)-(d), VII.D17; KEEP row of VII.D20: the members of K move to X with their shares rescaled to |K|,
R -> <X> takes their total, R's row is rescaled.)

Oracles: my tree map (`l4maps.GroupMap`, both directions), my enumerator, fixed point, chart read-off; the carried
rows are computed by me (R: P(K|R) on R -> <X>, the rest as before; X: P(x|R)/P(K|R)). Checked on every battery
shape at random charges/shares for every rule with at least two productions (K = first two, last two, all):
admissible, never refused; bijection with +1 node per use of a grouped production, surcharge kept, accumulated charge
+1 per such use (step charge); every production but R -> <X> keeps its charge, R -> <X> has charge 2 - 1 = one step;
KEEP shares by the table; LAW is the carried law derivation by derivation, equals my chart read-off (the one vector);
the equal-share witness (1/3,1/3,1/3) -> (1/6,1/6,2/3) and the vector (8/5, 2/5) with equal shares at X that carries
the law; round trips at KEEP, LAW, equal shares. Re-based clauses: the Diversity reference instance (all-exit identity, cyclic witness).
"""

import l4maps as M
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg.structure import Equal, Law

ids = [f.__name__ for f in BATTERY]


def group_cases(g, limit=3):
    out = []
    for R in g.rules:
        n = len([q for q in g.productions if q.rule == R])
        if n < 2:
            continue
        for K in sorted({(0, 1), (n - 2, n - 1), tuple(range(n))}):
            out.append((R, list(K)))
        if len(out) >= 3 * limit:
            break
    return out


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_group_bijection_charges_and_keep_shares(make):
    for seed in (1, 2):
        p = L.priced_random(make(), seed, spread=1.3)
        g = p.grammar
        gam, m, gbar, gbar_prod, P = L.arrays(p)
        pold = L.pindex(g)
        for R, K in group_cases(g):
            c = p.group(R, K)
            r = c.priced
            L.check_pricing(r)
            gm = M.GroupMap(g, c, R, K)
            gn = r.grammar
            pnew = L.pindex(gn)
            N = L.choose_N(gn, cap=1200, nmax=10)
            seen = {}
            for d in L.derivations(gn, N):
                tau = gm.bwd(d)
                assert L.valid(g, tau) and gm.fwd(tau) == d
                seen[d] = tau
                grouped_uses = sum(L.uses(tau, (R, k)) for k in K)
                assert L.size_of(d) == L.size_of(tau) + grouped_uses
                assert L.surcharge(d, gn, pnew) == pytest.approx(L.surcharge(tau, g, pold), abs=1e-9)
                assert L.accumulated(d, r.charge.array, pnew) == pytest.approx(
                    L.accumulated(tau, gam, pold) + grouped_uses, rel=1e-9)
            assert len(set(seen.values())) == len(seen)
            for tau in L.derivations(g, N):
                gu = sum(L.uses(tau, (R, k)) for k in K)
                if L.size_of(tau) + gu <= N:
                    assert gm.fwd(tau) in seen
            # charges: every production but R -> <X> keeps its charge; R -> <X> is one step (zero surcharge)
            t = M._tables(c)[0]
            for k, q in enumerate(gn.productions):
                if (q.rule, q.index) == gm.gkey:
                    assert r.charge.array[k] == pytest.approx(1.0) and q.cost == 0
                else:
                    assert r.charge.array[k] == pytest.approx(gam[pold[t[(q.rule, q.index)]]], rel=1e-12)
            # KEEP shares (VII.D20): members move to X rescaled to |K|, R -> <X> takes their total, R's row rescaled
            mk = r.shares.array
            nR = g.n[g.rules.index(R)]
            tot = sum(m[pold[(R, k)]] for k in K)
            scale = (nR - len(K) + 1) / nR
            for k, q in enumerate(gn.productions):
                if (q.rule, q.index) == gm.gkey:
                    assert mk[k] == pytest.approx(tot * scale, rel=1e-9)
                elif q.rule == gm.X:
                    assert mk[k] == pytest.approx(m[pold[t[(q.rule, q.index)]]] * len(K) / tot, rel=1e-9)
                elif q.rule == R:
                    assert mk[k] == pytest.approx(m[pold[t[(q.rule, q.index)]]] * scale, rel=1e-9)
                else:
                    assert mk[k] == pytest.approx(m[pold[t[(q.rule, q.index)]]], rel=1e-9)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_group_law_is_the_one_share_vector(make):
    p = L.priced_random(make(), 3, spread=1.4)
    g = p.grammar
    gam, m, gbar, gbar_prod, P = L.arrays(p)
    pold = L.pindex(g)
    for R, K in group_cases(g, 2):
        c = p.group(R, K, shares=Law())
        r = c.priced
        L.check_pricing(r)
        gm = M.GroupMap(g, c, R, K)
        gn = r.grammar
        pnew = L.pindex(gn)
        Pl = r.probabilities.array
        N = L.choose_N(gn, cap=800, nmax=9)
        for d in L.derivations(gn, N):
            assert L.prob(d, Pl, pnew) == pytest.approx(L.prob(gm.bwd(d), P, pold), rel=1e-8)
        PK = sum(P[pold[(R, k)]] for k in K)
        t = M._tables(c)[0]
        Q = np.zeros(len(gn.productions))
        for k, q in enumerate(gn.productions):
            if (q.rule, q.index) == gm.gkey:
                Q[k] = PK
            elif q.rule == gm.X:
                Q[k] = P[pold[t[(q.rule, q.index)]]] / PK
            else:
                Q[k] = P[pold[t[(q.rule, q.index)]]]
        assert Pl == pytest.approx(Q, rel=1e-8)
        assert r.shares.array == pytest.approx(O.read_off(gn, r.charge.array, Q), rel=1e-7)


def test_group_equal_shares_witness_numbers():
    """VII.32(b) witness: on `R -> a | b | c` at the unit charge and equal shares the law (1/3,1/3,1/3) becomes
    (1/6,1/6,2/3) after grouping {a, b}; the share vector (8/5, 2/5) at R with equal shares at X carries it
    exactly."""
    g = scfg.Grammar.from_text('R -> "a" | "b" | "c"')
    p = g.price(charge=scfg.UnitCharge())
    c = p.group("R", [0, 1], shares=Equal())
    gn = c.priced.grammar
    P = c.priced.probabilities.array
    law = {}
    for q, pr in zip(gn.productions, P):
        law[(q.rule, tuple(q.body))] = pr
    assert law[("R", ("c",))] == pytest.approx(2 / 3)
    # derivations: a = R -> <X> -> a with probability P(R->X) P(X->a)
    px = [pr for q, pr in zip(gn.productions, P) if q.rule == "R" and L.kids(q)][0]
    assert px * 0.5 == pytest.approx(1 / 6)
    # (8/5, 2/5): shares at R are on (R->c, R->X) in the library's order
    order = [(q.rule, bool(L.kids(q))) for q in gn.productions if q.rule == "R"]
    shares = [8 / 5 if kid else 2 / 5 for _, kid in order]
    pg = gn.price(charge=scfg.UnitCharge(), shares={"R": shares, gn.rules[1]: [1.0, 1.0]})
    rowsP = {(q.rule, tuple(q.body)): pr for q, pr in zip(gn.productions, pg.probabilities.array)}
    assert rowsP[("R", ("c",))] == pytest.approx(1 / 3, rel=1e-12)
    pxx = [pr for q, pr in zip(gn.productions, pg.probabilities.array) if q.rule == "R" and L.kids(q)][0]
    assert pxx == pytest.approx(2 / 3, rel=1e-12)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("pol", ["keep", "law"])
def test_group_round_trip(make, pol):
    """VII.37(a),(b): grouping then inlining the fresh rule returns the priced grammar exactly at KEEP and at LAW;
    at equal shares (Equal on both legs) the pricing returns."""
    for equal in (False, True):
        p = L.priced_random(make(), 5, equal=equal, spread=1.3)
        for R, K in group_cases(p.grammar, 2):
            c = p.group(R, K, shares=None if pol == "keep" else Law())
            u = c.undo() if pol == "keep" else c.undo(shares=Law())
            L.same_priced(p, u.priced)
            if equal:
                L.same_priced(p, p.group(R, K, shares=Equal()).undo(shares=Equal()).priced)


def test_group_rebased_clauses():
    """VII.32(c), the Diversity family: an all-exit rule keeps its base law and its export; in a cyclic component the
    export moves (Γ̄_D(L) from sqrt(3/2) to (sqrt(17) - 1)/4, eff_D(L) from about 3.586 to about 3.923)."""
    import scfg.families as fam

    D = scfg.DiversityCharge()
    # all-exit
    p = scfg.Grammar.from_text('R -> "a" | "b" | "c"').price(charge=D)
    assert fam.exports(p).array[0] == pytest.approx(3.0, rel=1e-12)
    c = p.group("R", [0, 1], shares=Equal())
    assert c.charging == "re-based"
    L.check_pricing(c.priced)
    P = c.priced.probabilities.array
    # R -> <X> carries the grouped productions' probability 2/3; X splits evenly; the law of G is carried
    assert pytest.approx([2 / 3, 1 / 3, 1 / 2, 1 / 2], rel=1e-9) == P
    ex = fam.exports(c.priced).array
    assert ex[0] == pytest.approx(3.0, rel=1e-9) and ex[1] == pytest.approx(2.0, rel=1e-9)
    # cyclic: the export can move
    p = scfg.Grammar.from_text('L -> L | "a" | "b"').price(charge=D)
    assert p.solved_charge.array[0] == pytest.approx(np.sqrt(1.5), rel=1e-9)
    assert fam.exports(p).array[0] == pytest.approx(3.586, abs=5e-4)
    c = p.group("L", [1, 2], shares=Equal())
    L.check_pricing(c.priced)
    assert c.priced.solved_charge.array[0] == pytest.approx((np.sqrt(17) - 1) / 4, rel=1e-9)
    assert fam.exports(c.priced).array[0] == pytest.approx(3.923, abs=5e-4)
    # entropy cross-check of the export: stay prob q at L, then the grouped pair is a fair coin (ln 2)
    q = c.priced.probabilities.array[0]
    H = (-q * np.log(q) - (1 - q) * np.log(1 - q) + (1 - q) * np.log(2)) / (1 - q)
    assert fam.exports(c.priced).array[0] == pytest.approx(np.exp(H), rel=1e-9)
