"""G60 -- FACTOR: factoring a production through a fresh rule.

Guarantee G60 (quoted):

    "FACTOR: factoring a production of an admissible grammar through a fresh rule gives an admissible grammar whose
    derivations correspond bijectively to the original's with one extra node per use of the factored production;
    under the carried charge every production but the factored one keeps its charge, and the factored and fresh
    productions are charged on their content (the factored one keeps its charge when one reference is moved or the
    family ignores the number of references, as the step charge does; the fresh one carries zero surcharge, one step under the
    step charge, like a fresh start production); under the re-based charge a new base is solved and the export of the
    factored rule can move (stated witness: a stay of a cyclic component factored through a fresh rule); its inverse
    is lifting the two-node block and masking the factored production."

(VII.27(a)-(d), VII.D15; keep and law rows of VII.D20; VII.37(a),(b) round trips.)

Oracles: my own tree map (`l4maps.FactorMap`, both directions, built from the correspondence of the change and
VII.D15), my enumerator of derivations of both grammars, my fixed point/pricing output and chart read-off.
Checked on every battery shape, at random charges (random costs) and random shares, for every production with a
reference and for the moved sets {first reference}, {last reference}, all references:
  * admissible, never refused; the two maps are mutually inverse bijections on derivations of bounded size, one
    node more per use of the factored production, shape otherwise kept; surcharge kept;
  * carried charge at the step charge: every production but the factored keeps its charge, factored = 1 + cost(p),
    fresh = 1; at the data family reading the number of references, `1 + cost + ref_count`: the factored charge equals p's exactly when one
    reference is moved, the fresh one is `1 + moved count`; the witness `L -> L L | l` moving both references
    (3 at p, 2 at the factored production);
  * KEEP: the factored production keeps the original's share, the fresh production has share one; LAW: the law of
    G carried along the bijection is the pricing of G' (derivation by derivation), the shares are my chart read-off of
    the carried rows, and the law-keeping vector is unique;
  * reversibility: the inverse (inlining the fresh rule) returns the priced grammar at KEEP and at LAW;
  * re-based charge witness: the Diversity family ( eff_D(L) from about 2.3519 to about 1.9613).
"""

import l4families as F
import l4maps as M
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg.structure import Equal, Law

ids = [f.__name__ for f in BATTERY]


def factor_cases(g, limit=4):
    out = []
    for pr in g.productions:
        nk = len(L.kids(pr))
        if nk == 0:
            continue
        key = (pr.rule, pr.index)
        for moved in sorted({(0,), (nk - 1,), tuple(range(nk))}):
            out.append((key, list(moved)))
        if len(out) >= 3 * limit:
            break
    return out[:3 * limit]


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_factor_bijection_one_node_per_use_and_carried_charge(make):
    for seed in (1, 2):
        p = L.priced_random(make(), seed, spread=1.2)
        g = p.grammar
        gam = p.charge.array
        pold = L.pindex(g)
        for key, moved in factor_cases(g):
            c = p.factor(key, moved)
            r = c.priced
            L.check_pricing(r)
            fm = M.FactorMap(g, c, key, moved)
            gn = r.grammar
            pnew = L.pindex(gn)
            N = L.choose_N(gn, cap=1200, nmax=10)
            new_ds = L.derivations(gn, N)
            back = {}
            for d in new_ds:
                tau = fm.bwd(d)
                assert L.valid(g, tau)
                assert fm.fwd(tau) == d
                back[d] = tau
                assert L.size_of(d) == L.size_of(tau) + L.uses(tau, key)
                assert L.surcharge(d, gn, pnew) == pytest.approx(L.surcharge(tau, g, pold), abs=1e-9)
                assert L.accumulated(d, r.charge.array, pnew) == pytest.approx(
                    L.accumulated(tau, gam, pold) + L.uses(tau, key), rel=1e-9)
            assert len(set(back.values())) == len(new_ds)
            # onto: every old derivation whose image fits the window is hit
            for tau in L.derivations(g, N):
                if L.size_of(tau) + L.uses(tau, key) <= N:
                    img = fm.fwd(tau)
                    assert L.valid(gn, img) and back[img] == tau
            # charges: step charge, carried
            gm2 = r.charge.array
            for k, q in enumerate(gn.productions):
                if (q.rule, q.index) == fm.fkey:
                    assert gm2[k] == pytest.approx(gam[pold[key]], rel=1e-12)
                elif q.rule == fm.fresh:
                    assert gm2[k] == pytest.approx(1.0) and q.cost == 0
                else:
                    o = M._tables(c)[0][(q.rule, q.index)]
                    assert gm2[k] == pytest.approx(gam[pold[o]], rel=1e-12)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_factor_keep_shares_and_law_shares(make):
    p = L.priced_random(make(), 3, spread=1.4)
    g = p.grammar
    gam, m, gbar, gbar_prod, P = L.arrays(p)
    pold = L.pindex(g)
    for key, moved in factor_cases(g, 3):
        c = p.factor(key, moved)
        fm = M.FactorMap(g, c, key, moved)
        gn = c.priced.grammar
        pnew = L.pindex(gn)
        mk = c.priced.shares.array
        assert mk[pnew[(fm.fresh, 0)]] == pytest.approx(1.0), "the fresh rule's one production has share one"
        # KEEP: every share of G survives; the factored production keeps the original's share
        for k, q in enumerate(gn.productions):
            if q.rule == fm.fresh:
                continue
            o = key if (q.rule, q.index) == fm.fkey else M._tables(c)[0][(q.rule, q.index)]
            assert mk[k] == pytest.approx(m[pold[o]], rel=1e-9)
        # LAW: carried law is the pricing: P'(tau') = P(tau)
        cl = p.factor(key, moved, shares=Law())
        rl = cl.priced
        L.check_pricing(rl)
        Pl = rl.probabilities.array
        N = L.choose_N(gn, cap=800, nmax=9)
        for d in L.derivations(gn, N):
            tau = fm.bwd(d)
            assert L.prob(d, Pl, pnew) == pytest.approx(L.prob(tau, P, pold), rel=1e-8)
        # my carried rows: factored row = P, fresh row = 1, the others as before; the vector is my chart read-off
        Q = np.zeros(len(gn.productions))
        for k, q in enumerate(gn.productions):
            if q.rule == fm.fresh:
                Q[k] = 1.0
            elif (q.rule, q.index) == fm.fkey:
                Q[k] = P[pold[key]]
            else:
                Q[k] = P[pold[M._tables(c)[0][(q.rule, q.index)]]]
        assert Pl == pytest.approx(Q, rel=1e-8)
        assert rl.shares.array == pytest.approx(O.read_off(gn, rl.charge.array, Q), rel=1e-7)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_factor_family_reading_the_ref_count(make):
    """The factored charge equals p's when exactly one reference is moved (number of references kept), the fresh production is
    charged `1 + moved count`, every other production keeps its charge, under a data family that reads the number
    of references."""
    g = L.randomized(make(), 4)
    p = g.price(charge=F.RefCountCharge())
    gam = p.charge.array
    pold = L.pindex(g)
    for key, moved in factor_cases(g, 3):
        c = p.factor(key, moved)
        fm = M.FactorMap(g, c, key, moved)
        gn = c.priced.grammar
        gm2 = c.priced.charge.array
        nk = len(L.kids(g.productions[pold[key]]))
        pnew = L.pindex(gn)
        assert gm2[pnew[(fm.fresh, 0)]] == pytest.approx(1.0 + len(moved))
        fchg = gm2[pnew[fm.fkey]]
        if len(moved) == 1:
            assert fchg == pytest.approx(gam[pold[key]], rel=1e-12)
        assert fchg == pytest.approx(1.0 + g.productions[pold[key]].cost + (nk - len(moved) + 1))
        for k, q in enumerate(gn.productions):
            if q.rule != fm.fresh and (q.rule, q.index) != fm.fkey:
                assert gm2[k] == pytest.approx(gam[pold[M._tables(c)[0][(q.rule, q.index)]]], rel=1e-12)
        L.check_pricing(c.priced)


def test_factor_witness_both_references_moved():
    """VII.27(b): on `L -> L L | l`, moving both references, the charge `1 + surcharge + number of references` is 3 at p and 2 at
    the factored production."""
    g = scfg.Grammar.from_text('L -> L L | "l"')
    p = g.price(charge=F.RefCountCharge())
    assert p.charge.array[0] == pytest.approx(3.0)
    c = p.factor(("L", 0), [0, 1])
    gn = c.priced.grammar
    fm = M.FactorMap(g, c, ("L", 0), [0, 1])
    assert c.priced.charge.array[L.pindex(gn)[fm.fkey]] == pytest.approx(2.0)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("pol", ["keep", "law"])
def test_factor_round_trip(make, pol):
    """VII.37(a),(b): factoring then inlining the fresh rule returns the priced grammar exactly (skeleton with
    production data, charge, shares, pricing) at KEEP and at LAW; at equal shares the pricing exactly."""
    for equal in (False, True):
        p = L.priced_random(make(), 5, equal=equal, spread=1.3)
        g = p.grammar
        for key, moved in factor_cases(g, 2):
            sh = None if pol == "keep" else Law()
            c = p.factor(key, moved, shares=sh)
            u = c.undo() if pol == "keep" else c.undo(shares=Law())
            L.same_priced(p, u.priced)
            if equal:
                u2 = p.factor(key, moved, shares=Equal()).undo(shares=Equal())
                L.same_priced(p, u2.priced)


def _chain_eff(P_stay):
    """Diversity of the law of `L -> stay | exit` with a single cyclic rule: exp(entropy), the entropy being the
    binary entropy of the row times the expected number of visits 1 / (1 - P_stay) (my own closed form)."""
    q = float(P_stay)
    return float(np.exp((-q * np.log(q) - (1 - q) * np.log(1 - q)) / (1 - q)))


def test_factor_rebased_witness():
    """VII.27(c): on `L -> a b<L> | c` the Diversity base is re-solved on G', and eff_D(L) moves from about 2.3519
    to about 1.9613 when the stay is factored through `M -> b<L>`; the carried charge would keep it."""
    import scfg.families as fam

    g = scfg.Grammar.from_text('L -> "a" "b" L | "c"')
    p = g.price(charge=scfg.DiversityCharge())
    before = float(fam.exports(p).array[0])
    assert before == pytest.approx(_chain_eff(p.probabilities.array[0]), rel=1e-9)
    assert before == pytest.approx(2.3519, abs=5e-5)
    c = p.factor(("L", 0), [0], shares=Equal())
    assert c.charging == "re-based"
    L.check_pricing(c.priced)
    after = float(fam.exports(c.priced).array[0])
    assert after == pytest.approx(_chain_eff(c.priced.probabilities.array[0]), rel=1e-9)
    assert after == pytest.approx(1.9613, abs=5e-5)
    assert abs(after - before) > 0.3  # the export moved: no carry
    # the fresh rule is a unit rule onto L: its diversity is L's
    assert float(fam.exports(c.priced).array[1]) == pytest.approx(after, rel=1e-9)
    # undoing at equal shares returns the Diversity base of G (naming invariance, VII.37)
    u = c.undo(shares=Equal())
    assert float(fam.exports(u.priced).array[0]) == pytest.approx(before, rel=1e-9)
