"""G37 -- a charge or a share-consistent share vector transports across a merge under a stated condition.

Guarantee G37 (quoted):

    "A charge or a share-consistent share vector transports across a merge under a stated condition on the production
    map."

(VII.12(a): at a charge gamma = gamma' o pi that pulls back from G' and shares m = m' o pi that are
share-consistent, Γ̄ = Γ̄' o pi, Γ̄(·) = Γ̄'(·) o pi, P(p|R) = P'(pi p | pi R), in both directions: the pullback of the coarse
fixed point is a fixed point of G (I.10). The condition: pi bijective on productions, identifying only relabelled
equals (VII.D6); the charge must pull back; the shares must agree across each class.)

Oracles: my own fixed point and pricing output on both grammars at ARBITRARY positive charges (random vectors, not a
family: the charge is a fixed array pulled back along my reading of the production map, taken from the change's
correspondence only as a relabelling), random share vectors (consistent across classes by construction), and my
check that the pullback of the coarse fixed point satisfies the fine fixed-point equation. Hand-built twin grammars
(`l4twins.py`).

Checked:
  * coarse -> fine: with gamma = gamma' o pi and m = m' o pi, the fine grammar's fixed point is Γ̄' o pi, Γ̄(·) = Γ̄'(·) o pi,
    P = P' o pi (two directions of VII.12(a));
  * fine -> coarse: merging a fine priced grammar whose fixed charge pulls back carries that charge and the shares
    production by production (the merged production holds the common value), and the pricing of the result is the
    coarse pricing;
  * the condition cannot be dropped: a charge that does NOT pull back (twins charged differently) is refused; shares
    that do not agree across a class are replaced by equal shares and the pricing moves (checked at random).
"""

import l4oracle as L
import l4twins as T
import numpy as np
import oracle as O
import pytest

from scfg import Refused

NAMES = list(T.CASES)


def image_map(change):
    out = {}
    for new, olds in dict(change.correspondence).items():
        for o in olds:
            out[o] = new
    return out


@pytest.mark.parametrize("name", NAMES)
@pytest.mark.parametrize("seed", [1, 2, 3])
def test_pulled_back_charge_and_shares_give_the_pulled_back_fixed_point(name, seed):
    """Both directions of VII.12(a) at arbitrary positive charges: price the COARSE grammar at a random charge and
    random shares, price the FINE one at the pullbacks, and compare with my oracle."""
    g, shares, classes = T.build(name, seed, spread=1.3)
    coarse = g.price(shares=shares).merge(classes).priced       # the coarse skeleton (library only builds it)
    gc = coarse.grammar
    rng = np.random.default_rng([seed, 5])
    gam_c = O.random_charge(gc, rng, 0.2, 5.0)
    m_c = O.random_shares(gc, rng, 1.2)
    gbar_c = O.solve_fixed_point(gc, gam_c, m_c)
    Pc, gbar_prod_c = O.output(gc, gam_c, m_c, gbar_c)
    # the pullback along the production map (found from the merge of the same skeleton)
    im = image_map(g.price(shares=shares).merge(classes))
    pold, pnew = L.pindex(g), L.pindex(gc)
    gam_f = np.zeros(len(g.productions))
    m_f = np.zeros(len(g.productions))
    for o, n in im.items():
        gam_f[pold[o]] = gam_c[pnew[n]]
        m_f[pold[o]] = m_c[pnew[n]]
    Wf = O.solve_fixed_point(g, gam_f, m_f)
    Pf, wf = O.output(g, gam_f, m_f, Wf)
    for o, n in im.items():
        assert Wf[g.rules.index(o[0])] == pytest.approx(gbar_c[gc.rules.index(n[0])], rel=1e-9)
        assert wf[pold[o]] == pytest.approx(gbar_prod_c[pnew[n]], rel=1e-9)
        assert Pf[pold[o]] == pytest.approx(Pc[pnew[n]], rel=1e-9)
    # the library prices the fine grammar the same way
    fine = g.price(charge=gam_f, shares=m_f)
    assert fine.solved_charge.array == pytest.approx(Wf, rel=1e-9)
    # fine -> coarse: the merge carries the fixed charge and the shares, and the pricing is the coarse one
    merged = fine.merge(classes)
    L.check_pricing(merged.priced)
    assert merged.priced.charge.array == pytest.approx(gam_c, rel=1e-12)
    assert merged.priced.shares.array == pytest.approx(m_c, rel=1e-12)
    assert merged.priced.solved_charge.array == pytest.approx(gbar_c, rel=1e-9)
    assert merged.priced.probabilities.array == pytest.approx(Pc, rel=1e-9)


@pytest.mark.parametrize("name", NAMES)
def test_charge_that_does_not_pull_back_is_refused(name):
    """The condition on the production map: twins charged differently cannot be identified under a fixed charge."""
    g, shares, classes = T.build(name, 4)
    gam = np.array([1.0 + 0.1 * k for k in range(len(g.productions))])
    p = g.price(charge=gam, shares=shares)
    with pytest.raises(Refused):
        p.merge(classes)


@pytest.mark.parametrize("name", NAMES)
def test_inconsistent_shares_do_not_transport(name):
    """Share-consistency cannot be dropped: members with different rows are merged at equal shares and the pricing of
    the fine grammar is not the pricing of the merge (at random shares some probability moves)."""
    moved = False
    for seed in range(1, 6):
        g, shares, classes = T.build(name, seed, spread=1.5)
        rng = np.random.default_rng(seed)
        sh = {r: list(v) for r, v in shares.items()}
        for cl in classes:
            n = len(sh[cl[1]])
            w = np.exp(rng.normal(0, 1.5, n))
            sh[cl[1]] = list(w * n / w.sum())
        p = g.price(shares=sh)
        c = p.merge(classes)
        im = image_map(c)
        pold, pnew = L.pindex(g), L.pindex(c.priced.grammar)
        for o, n in im.items():
            if abs(p.probabilities.array[pold[o]] - c.priced.probabilities.array[pnew[n]]) > 1e-6:
                moved = True
    assert moved
