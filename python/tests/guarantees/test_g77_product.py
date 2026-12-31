"""G77 -- PRODUCT: the product of two grammars along a synchronisation of their productions.

Guarantee G77 (quoted):

    "PRODUCT: the product of two admissible grammars along a synchronisation of their productions is refused exactly
    when no synchronised pair of derivations exists, and is otherwise admissible, its derivations the synchronised pairs;
    its charge is the sum of the factors' charges under every pair of data-charge families (a component-supplied family
    re-bases on the product, VII.D3), and the product of a grammar with itself along the identity prices exactly as
    the grammar under every data-charge family, at twice the charge, and under every component-supplied family that
    reads no production data; the independent pair of the factors' laws conditioned on synchronisation, the product of
    experts, is the pricing at exactly one share vector, reported and installable; re-rooting at the first factor's
    start undoes it."

(VII.34(a)-(d), VII.D19: a synchronisation is a set of production pairs with equal numbers of references and a bijection of references
(here the identity); a pair's surcharge is 1 + cost(p1) + cost(p2). Z(R1,R2) = sum over pairs P1 P2 prod Z(children);
the product of experts has rows P1 P2 prod Z(child_j)/Z(R1,R2); its expected size is at most 𝔼|tau_1|/Z(s1,s2).)

Oracles: my enumerator of synchronised pairs (a recursion on (rule1, rule2, size) over the pairs), my existence test
(least fixed point), my Z (least fixed point), my fixed point/pricing output and chart read-off. Because the library's
product rules are pairs, derivations are compared MAP-FREE: the multiset of (size, probability, accumulated charge) of the
product's derivations against that of the synchronised pairs (size of a pair = size of either; probability
P1(tau1) P2(tau2) / Z; charge = sum of the two). Checked on every battery shape against itself (identity) and against a
rotated partner and `zz` along every pair of productions with the same number of references (thinned at random):
  * refused iff no synchronised pair exists, else a safe priced grammar; derivations <-> synchronised pairs (counts and
    multisets), accumulated charge the sum of the factors';
  * Z reported by the library equals my Z; at LAW the law is the product of experts, strictly positive and proper, and
    the share vector is my chart read-off; expected size <= 𝔼|tau_1| / Z;
  * the self-product is `G` with each surcharge kappa read as 1 + 2 kappa: it prices exactly as G at every share vector
    (carried through my isomorphism) under the step charge; under a non-step data family (1 + cost + ref_count) its charge
    is twice G's, installed as a fixed charge, and it prices as G; under a re-based family reading no production data it
    keeps the charge of G; Z of the identity is the collision probability (VII.34(b): "it prices exactly as `G`
    at every share vector under every data-charge family (G5)");
  * re-rooting at the first factor's start undoes it (round trip at KEEP).
"""

import l4changes as C
import l4families as F
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import Equal, Law, Synchronisation, synchronisation_probability

ids = [f.__name__ for f in BATTERY]
FLAT = F.FlatComp()


def pair_table(p1, p2, pairs, N, Z):
    """Multiset of (size, round(prob), round(charge)) over the synchronised pairs of at most N nodes."""
    g1, g2 = p1.grammar, p2.grammar
    P1, P2 = p1.probabilities.array, p2.probabilities.array
    pi1, pi2 = L.pindex(g1), L.pindex(g2)
    out = []
    for (a, b) in L.synced_derivations(g1, g2, pairs, N):
        out.append((L.size_of(a), L.prob(a, P1, pi1) * L.prob(b, P2, pi2) / Z,
                    L.accumulated(a, p1.charge.array, pi1) + L.accumulated(b, p2.charge.array, pi2)))
    return out


def product_table(r, N):
    g = r.grammar
    pi = L.pindex(g)
    return [(L.size_of(d), L.prob(d, r.probabilities.array, pi), L.accumulated(d, r.charge.array, pi))
            for d in L.derivations(g, N)]


def close_tables(a, b, rtol=1e-8):
    a = sorted(a)
    b = sorted(b)
    if len(a) != len(b):
        return False
    return all(x[0] == y[0] and abs(x[1] - y[1]) <= rtol * max(x[1], y[1]) and abs(x[2] - y[2]) <= rtol * max(x[2], y[2])
               for x, y in zip(a, b))


def partners(g_index):
    return [BATTERY[(g_index + 1) % len(BATTERY)], BATTERY[(g_index + 5) % len(BATTERY)]]


@pytest.mark.parametrize("gi", range(len(BATTERY)), ids=ids)
def test_product_derivations_are_synchronised_pairs_and_product_of_experts(gi):
    p1 = L.priced_random(BATTERY[gi](), 1, spread=1.2)
    rng = np.random.default_rng(31 + gi)
    cands = [p1, L.priced_random(partners(gi)[0](), 2), C.second_priced(3)]
    tested = 0
    for p2 in cands:
        g1, g2 = p1.grammar, p2.grammar
        full = L.sync_pairs_arity(g1, g2)
        for dens in (1.0, 0.6):
            pairs = full if dens == 1.0 else L.sync_pairs_arity(g1, g2, rng=rng, density=dens)
            if p2 is p1:
                pairs = [(( q.rule, q.index), (q.rule, q.index)) for q in g1.productions]
            if not pairs:
                continue
            sync = Synchronisation(pairs)
            if not synced_ok(g1, g2, pairs):
                with pytest.raises(Refused):
                    scfg.product(p1, p2, sync)
                continue
            c = scfg.product(p1, p2, sync, shares=Law())
            r = c.priced
            L.check_pricing(r)
            Zt = L.sync_probability(g1, p1.probabilities.array, g2, p2.probabilities.array, pairs)
            Z = Zt[(g1.rules[g1.start_index], g2.rules[g2.start_index])]
            assert Z > 0
            assert synchronisation_probability(p1, p2, sync) == pytest.approx(Z, rel=1e-8)
            gp = r.grammar
            N = L.choose_N(gp, cap=1500, nmax=10)
            have = product_table(r, N)
            want = pair_table(p1, p2, pairs, N, Z)
            assert close_tables(have, want), "derivations of the product are not the synchronised pairs (law/charge)"
            # at KEEP / EQUAL the same derivations (sizes and charges), safe, charge = sum of the factors'
            for pol in (None, Equal()):
                rr = scfg.product(p1, p2, sync, shares=pol).priced if pol else scfg.product(p1, p2, sync).priced
                L.check_pricing(rr)
                h2 = product_table(rr, N)
                assert sorted((x[0], round(x[2], 9)) for x in h2) == sorted((x[0], round(x[2], 9)) for x in want)
            # expected size <= 𝔼|tau1|/Z
            assert r.expected_size() <= p1.expected_size() / Z * (1 + 1e-9)
            tested += 1
    if tested == 0:
        pytest.skip("no synchronisation with a synchronised pair on this shape")


def synced_ok(g1, g2, pairs):
    from test_g32_admissible_changes import synced_exists
    return synced_exists(g1, g2, pairs)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_product_of_experts_shares_are_my_read_off(make):
    p = L.priced_random(make(), 3, spread=1.3)
    g = p.grammar
    pairs = [((q.rule, q.index), (q.rule, q.index)) for q in g.productions]
    sync = Synchronisation(pairs)
    c = scfg.product(p, p, sync, shares=Law())
    r = c.priced
    gp = r.grammar
    # rows: P1 P2 prod Z(child) / Z(R, R), my Z; the pair rules are indexed like G's rules
    Zt = L.sync_probability(g, p.probabilities.array, g, p.probabilities.array, pairs)
    P = p.probabilities.array
    iso = L.isomorphism(gp, L.rebuild(g, cost_of=[1 + 2 * q.cost for q in g.productions]))
    assert iso is not None
    assert Zt[(g.rules[g.start_index],) * 2] == pytest.approx(p.collision_probability(), rel=1e-8)
    # my rows of the product of experts as a multiset of rows per rule
    mine = {}
    ks = L.child_rules(g)
    for k, q in enumerate(g.productions):
        z = np.prod([Zt[(c, c)] for c in ks[k]] or [1.0])
        mine.setdefault(q.rule, []).append(P[k] * P[k] * z / Zt[(q.rule, q.rule)])
    for R in g.rules:
        assert sum(mine[R]) == pytest.approx(1.0, rel=1e-8)
    got = {}
    for k, q in enumerate(gp.productions):
        got.setdefault(q.rule, []).append(r.probabilities.array[k])
    # rule by rule through my isomorphism (pair rule -> the rule of G it stands for): the same row, as a multiset
    # (the isomorphism does not model tokens or the order of references, so productions within a row are matched by value)
    assert set(iso) == set(gp.rules) and sorted(iso.values()) == sorted(g.rules)
    for rn, v in got.items():
        assert sorted(v) == pytest.approx(sorted(mine[iso[rn]]), rel=1e-8), rn
    # the installed vector is the one the chart reads off that law
    assert r.shares.array == pytest.approx(O.read_off(gp, r.charge.array, r.probabilities.array), rel=1e-7)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_self_product_prices_exactly_as_the_grammar(make):
    """VII.34(b): the product of G with itself along the identity is G up to renaming with each surcharge kappa read as
    1 + 2 kappa: charge twice the step charge, prices exactly as G at every share vector (G5); under a re-based family
    reading no production data, charge one: also exactly as G."""
    p = L.priced_random(make(), 4, spread=1.0)
    g = p.grammar
    G2 = L.rebuild(g, cost_of=[1 + 2 * q.cost for q in g.productions])
    c = scfg.product(p, p, shares=Equal())
    r = c.priced
    iso = L.isomorphism(r.grammar, G2)
    assert iso is not None, "the self-product is G with surcharge 1 + 2 kappa"
    assert sorted(r.charge.array) == pytest.approx(sorted(2 * p.charge.array), rel=1e-12), "twice the step charge"
    # at equal shares it prices exactly as G (equal shares)
    base_equal = L.rebuild(g, cost_of=[q.cost for q in g.productions]).price()
    assert sorted(r.probabilities.array) == pytest.approx(sorted(base_equal.probabilities.array), rel=1e-8)
    assert sorted(r.solved_charge.array) == pytest.approx(sorted(2 * base_equal.solved_charge.array), rel=1e-8)
    # at a random share vector (distinct production signatures only, so the alignment is unambiguous)
    sigs = [(q.rule, round(q.cost, 12), tuple(sorted(L.kids(q)))) for q in g.productions]
    if len(set(sigs)) == len(sigs):
        rng = np.random.default_rng(3)
        m = O.random_shares(g, rng)
        key_of = {(q.rule, round(1 + 2 * q.cost, 12), tuple(sorted(L.kids(q)))): k for k, q in enumerate(g.productions)}
        gp = r.grammar
        align = [key_of[(iso[q.rule], round(q.cost, 12), tuple(sorted(iso[x] for x in L.kids(q))))] for q in gp.productions]
        sh = [float(m[k]) for k in align]
        rg = scfg.product(p, p, shares=scfg.structure.Given(sh)).priced
        pg = g.price(shares=m)
        assert rg.probabilities.array == pytest.approx(pg.probabilities.array[align], rel=1e-8), "G5: prices as G at every share vector"
    # re-based, data-blind family
    pf = g.price(charge=FLAT)
    rf = scfg.product(pf, pf, shares=Equal()).priced
    L.check_pricing(rf)
    assert rf.charge.array == pytest.approx(1.0)
    assert sorted(rf.probabilities.array) == pytest.approx(sorted(pf.probabilities.array), rel=1e-8)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_self_product_under_a_non_step_data_family_prices_as_the_grammar(make):
    """VII.34(b): "A pair production is charged the sum of its factors' charges under every pair of data-charge
    families in force"; "along the identity synchronisation the product of G with itself is G up to renaming at the
    charge 2γ, so it prices exactly as `G` at every share vector under every data-charge family (G5)" — here the data family
    1 + cost + ref_count (not the step charge): the pair is charged 2γ(p) as a fixed charge, the pricing is G's."""
    g = L.randomized(make(), 9)
    pd = g.price(charge=F.RefCountCharge())
    c = scfg.product(pd, pd, shares=Equal())
    r = c.priced
    L.check_pricing(r)
    assert c.charging == "fixed"
    assert sorted(r.charge.array) == pytest.approx(sorted(2 * pd.charge.array), rel=1e-12)
    assert sorted(r.probabilities.array) == pytest.approx(sorted(pd.probabilities.array), rel=1e-8)
    assert sorted(r.solved_charge.array) == pytest.approx(sorted(2 * pd.solved_charge.array), rel=1e-8)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_self_product_under_the_diversity_family_prices_as_the_grammar(make):
    """VII.34(b): under a re-based family that reads no production data (the Diversity family) the product of G with
    itself along the identity carries the charge of G (naming invariance), so at equal shares it prices as G."""
    g = make()
    pd = g.price(charge=scfg.DiversityCharge())
    r = scfg.product(pd, pd, shares=Equal()).priced
    L.check_pricing(r)
    assert sorted(r.probabilities.array) == pytest.approx(sorted(pd.probabilities.array), rel=1e-8)
    assert sorted(r.charge.array) == pytest.approx(sorted(pd.charge.array), rel=1e-8)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_product_round_trip(make):
    """VII.34(d), VII.38(e): re-rooting at the first factor's start returns G1 (skeleton with production data, charge,
    shares, pricing) at KEEP, from the record."""
    p1 = L.priced_random(make(), 5, spread=1.3)
    p2 = C.second_priced(6)
    pairs = L.sync_pairs_arity(p1.grammar, p2.grammar)
    if not pairs or not synced_ok(p1.grammar, p2.grammar, pairs):
        pairs = [((q.rule, q.index), (q.rule, q.index)) for q in p1.grammar.productions]
        p2 = p1
    c = scfg.product(p1, p2, Synchronisation(pairs))
    u = c.undo()
    L.same_priced(p1, u.priced)
