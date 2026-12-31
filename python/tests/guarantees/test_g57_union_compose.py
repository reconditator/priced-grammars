"""G57 -- union, composition and model averaging as structure changes.

Guarantee G57 (quoted):

    "Union, composition and model averaging as structure changes: admissible inputs give an admissible output, priced
    safely, with the union's start shares stated."

(VII.24(a)-(f), VII.D9: the union adds a fresh start s_⊔ -> <s_i> (one reference, no tokens, zero cost, charged by
the family like every production, gamma°_i); (a) every summand keeps its solved charges and pricing exactly at the
concatenated shares, under every family; (b) the start row P(s_⊔ -> <s_i>) = m^⊔_i Γ̄(s_⊔)/(k Γ̄^⊔_i), Γ̄^⊔_i = gamma°_i + Γ̄_i(s_i);
for every nu in the open simplex exactly one start share vector realises it, m^⊔_i = k nu_i Γ̄^⊔_i / sum_j nu_j Γ̄^⊔_j; (c)
the law from s_⊔ is the mixture sum_i nu_i (law of G_i from s_i) with one root node prepended; (d) at equal start shares
nu_i ~ 1/Γ̄^⊔_i; (e) composition G_1[X := s_2]: admissible, orphans pruned, G_2 keeps its charge and pricing, the rules of
G_1 reaching no X keep theirs, the rest re-solve with Γ̄_2(s_2) in place of Γ̄(X); (f) the concatenated shares are what
KEEP hands on, EQUAL hands on equal shares.)

Oracles: my fixed point/pricing output on the union and the composition; my enumerator of the derivations of the
union (each is a root over a summand derivation: root + tau, size + 1) and my products/mixtures of the summands' laws;
my own substitution (G_1 with every reference to X redirected to s_2, X's rule deleted, G_2's rules added) compared to the
library's composed skeleton by isomorphism. Run on every battery shape against a second grammar (`zz`) and, for
three summands and the mixture, against two further small grammars; charges random (random costs) and shares random;
a generic component-supplied family (`BelowCharge`) for the "under every family" clauses.
"""

import l4changes as C
import l4families as F
import l4oracle as L
import numpy as np
import pytest

import scfg
from grammars import BATTERY
from scfg.structure import Equal

ids = [f.__name__ for f in BATTERY]
BELOW = F.BelowCharge()


def summand_check(p, u_priced, names_of_summand):
    """Every rule of summand p keeps its solved charge and its rows in the union (same names)."""
    gu, g = u_priced.grammar, p.grammar
    pu = L.pindex(gu)
    pg = L.pindex(g)
    for R in g.rules:
        assert u_priced.solved_charge.array[gu.rules.index(R)] == pytest.approx(
            p.solved_charge.array[g.rules.index(R)], rel=1e-9), f"solved charge of {R} moved"
    for q in g.productions:
        k, o = pu[(q.rule, q.index)], pg[(q.rule, q.index)]
        assert u_priced.probabilities.array[k] == pytest.approx(p.probabilities.array[o], rel=1e-9)
        assert u_priced.shares.array[k] == pytest.approx(p.shares.array[o], rel=1e-12), "KEEP: concatenated shares"
        assert u_priced.charge.array[k] == pytest.approx(p.charge.array[o], rel=1e-12)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("family", ["step", "below", "diversity"])
def test_union_keeps_summands_and_states_the_start_row(make, family):
    for seed in (1, 2):
        if family == "step":
            p = L.priced_random(make(), seed, spread=1.3)
            q = C.second_priced(seed + 5)
        else:
            fam = BELOW if family == "below" else scfg.DiversityCharge()
            p = make().price(charge=fam)
            q = scfg.Grammar.from_text(C.SECOND).price(charge=fam)
        u = scfg.union(p, q)
        r = u.priced
        L.check_pricing(r)
        gu = r.grammar
        summand_check(p, r, None)
        summand_check(q, r, None)
        # (b): the start row at equal start shares: P(s_⊔ -> s_i) = m_i Γ̄(s_⊔) / (k Γ̄^⊔_i), Γ̄^⊔_i = gamma°_i + Γ̄_i(s_i)
        s_star = gu.rules[gu.start_index]
        ks = [k for k, x in enumerate(gu.productions) if x.rule == s_star]
        assert len(ks) == 2
        gam = r.charge.array
        gbar_starts = [p.solved_charge.array[p.grammar.start_index], q.solved_charge.array[q.grammar.start_index]]
        cut = family != "step"
        gbar_union = [gam[ks[i]] + (0.0 if cut else gbar_starts[i]) for i in range(2)]
        # the order of the start productions follows the summands (p then q)
        tops = [gu.productions[k].body[0].name for k in ks]
        assert tops == [p.grammar.rules[p.grammar.start_index], q.grammar.rules[q.grammar.start_index]]
        gbar_union_start = r.solved_charge.array[gu.start_index]
        m = r.shares.array[ks]
        P = r.probabilities.array[ks]
        assert m == pytest.approx([1.0, 1.0]), "equal start shares by default"
        assert pytest.approx([m[i] * gbar_union_start / (2 * gbar_union[i]) for i in range(2)], rel=1e-9) == P
        # (d): at equal start shares nu_i ~ 1/Γ̄^⊔_i
        assert P[0] / P[1] == pytest.approx(gbar_union[1] / gbar_union[0], rel=1e-9)
        if family == "diversity":
            import scfg.families as fam_mod

            e = [float(fam_mod.exports(p).array[p.grammar.start_index]), float(fam_mod.exports(q).array[q.grammar.start_index])]
            # IV.18(a), VII.24(d): gamma°_i = 1 / eff_D(s_i), on the cut Γ̄^⊔_i = gamma°_i, and nu_i ~ eff_D(s_i)
            assert gam[ks[0]] == pytest.approx(1.0 / e[0], rel=1e-9) and gam[ks[1]] == pytest.approx(1.0 / e[1], rel=1e-9)
            assert P[0] / P[1] == pytest.approx(e[0] / e[1], rel=1e-9), "the Diversity union weighs each grammar by its variety"


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_union_law_is_the_mixture_with_a_root_prepended(make):
    """VII.24(b),(c): at the mixture nu the start shares are m^⊔_i = k nu_i Γ̄^⊔_i / sum_j nu_j Γ̄^⊔_j, P(s_⊔ -> s_i) = nu_i
    and the law of the union is sum_i nu_i (law of G_i) with one root node prepended, derivation by derivation; the
    derivations of the union are (i, tau), size + 1."""
    p = L.priced_random(make(), 3, spread=1.2)
    q = C.second_priced(4)
    q2 = scfg.Grammar.from_text('yy -> "7" | "8" yy').price(shares={"yy": [0.6, 1.4]})
    nu = np.array([0.5, 0.3, 0.2])
    u = scfg.union(p, q, q2, mixture=list(nu))
    r = u.priced
    L.check_pricing(r)
    gu = r.grammar
    s_star = gu.rules[gu.start_index]
    ks = [k for k, x in enumerate(gu.productions) if x.rule == s_star]
    assert r.probabilities.array[ks] == pytest.approx(nu, rel=1e-9)
    gam = r.charge.array
    summ = [p, q, q2]
    gbar_union = np.array([gam[ks[i]] + s.solved_charge.array[s.grammar.start_index] for i, s in enumerate(summ)])
    assert r.shares.array[ks] == pytest.approx(3 * nu * gbar_union / np.sum(nu * gbar_union), rel=1e-9)
    # derivation by derivation
    pu = L.pindex(gu)
    Pu = r.probabilities.array
    N = L.choose_N(gu, cap=2500, nmax=9)
    for d in L.derivations(gu, N):
        i = [gu.productions[k].body[0].name for k in ks].index(d[2][0][0])
        s_i = summ[i]
        tau = d[2][0]
        assert L.size_of(d) == L.size_of(tau) + 1
        pi = L.pindex(s_i.grammar)
        assert L.prob(d, Pu, pu) == pytest.approx(nu[i] * L.prob(tau, s_i.probabilities.array, pi), rel=1e-8)
        assert L.accumulated(d, gam, pu) == pytest.approx(
            gam[ks[i]] + L.accumulated(tau, s_i.charge.array, pi), rel=1e-9)


def test_union_summand_laws_sum_to_one_and_model_average_is_a_union():
    """VII.24(c): the total mass of the derivations of each summand, weighted, is nu_i (one admissible priced grammar
    carries the average of the models, with no probability edit: only start shares are installed)."""
    a = scfg.Grammar.from_text('S -> "a" S | "b"').price(shares={"S": [0.7, 1.3]})
    b = scfg.Grammar.from_text('T -> "c" | T T').price()
    nu = [0.25, 0.75]
    r = scfg.union(a, b, mixture=nu).priced
    gu = r.grammar
    pu = L.pindex(gu)
    mass = [0.0, 0.0]
    for d in L.derivations(gu, 14):
        mass[0 if d[2][0][0] == "S" else 1] += L.prob(d, r.probabilities.array, pu)
    # the window (union size <= 14) holds each summand's derivations of size <= 13: the union's mass on summand i in the
    # window is nu_i times the summand's own captured mass there (my enumeration), exactly
    for i, sp in enumerate((a, b)):
        cap = sum(L.prob(d, sp.probabilities.array, L.pindex(sp.grammar)) for d in L.derivations(sp.grammar, 13))
        assert mass[i] == pytest.approx(nu[i] * cap, rel=1e-9)
    # and the truncation is the only gap: each captured mass tends to one (a has it to 2e-3; b is slow, T -> T T)
    assert mass[0] == pytest.approx(nu[0], abs=2e-3) and mass[1] <= nu[1]


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_union_equal_policy_and_given_start_shares(make):
    p = L.priced_random(make(), 5)
    q = C.second_priced(6)
    u = scfg.union(p, q, shares=Equal())
    L.check_pricing(u.priced)
    assert u.priced.shares.array == pytest.approx(1.0)
    u2 = scfg.union(p, q, start_shares=[1.5, 0.5])
    L.check_pricing(u2.priced)
    gu = u2.priced.grammar
    ks = [k for k, x in enumerate(gu.productions) if x.rule == gu.rules[gu.start_index]]
    assert u2.priced.shares.array[ks] == pytest.approx([1.5, 0.5])
    summand_check(p, u2.priced, None)


def hand_compose(g1, X, g2):
    """My own G_1[X := s_2]: references to X redirected to s_2, X's rule deleted, G_2's rules added; unreachable rules
    pruned by the gate of `Grammar`."""
    s2 = g2.rules[g2.start_index]
    rules = {}
    for p in g1.productions:
        if p.rule == X:
            continue
        body = tuple(scfg.Ref(s2) if (isinstance(x, scfg.Ref) and x.name == X) else x for x in p.body)
        rules.setdefault(p.rule, []).append((body, {"cost": p.cost}))
    for p in g2.productions:
        rules.setdefault(p.rule, []).append((tuple(p.body), {"cost": p.cost}))
    return scfg.Grammar(rules, start=g1.rules[g1.start_index])


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("family", ["step", "below", "diversity"])
def test_composition(make, family):
    if family == "step":
        p = L.priced_random(make(), 7, spread=1.2)
        q = C.second_priced(8)
    else:
        fam = BELOW if family == "below" else scfg.DiversityCharge()
        p = make().price(charge=fam)
        q = scfg.Grammar.from_text(C.SECOND).price(charge=fam)
    g = p.grammar
    nonstart = [R for R in g.rules if g.rules[g.start_index] != R]
    if not nonstart:
        pytest.skip("single-rule grammar has no rule to substitute")
    for X in nonstart[:2]:
        c = scfg.compose(p, q, X)
        r = c.priced
        L.check_pricing(r)
        gc = r.grammar
        assert L.same_skeleton(gc, hand_compose(g, X, q.grammar)), "the composed skeleton is G_1[X := s_2]"
        # G_2 keeps its charge and pricing
        pc, pq, pg = L.pindex(gc), L.pindex(q.grammar), L.pindex(g)
        for x in q.grammar.productions:
            k, o = pc[(x.rule, x.index)], pq[(x.rule, x.index)]
            assert r.probabilities.array[k] == pytest.approx(q.probabilities.array[o], rel=1e-9)
            assert r.charge.array[k] == pytest.approx(q.charge.array[o], rel=1e-12)
        # rules of G_1 that reach no X keep their charge, shares and pricing
        reach_X = {x for x in g.rules if X in L.reachable_rules([(y.rule, L.kids(y)) for y in g.productions], x)}
        for R in g.rules:
            if R == X or R not in gc.rules:
                continue
            for x in g.productions:
                if x.rule != R:
                    continue
                k, o = pc[(x.rule, x.index)], pg[(x.rule, x.index)]
                assert r.shares.array[k] == pytest.approx(p.shares.array[o], rel=1e-12), "both grammars keep their shares"
                if R not in reach_X:
                    assert r.probabilities.array[k] == pytest.approx(p.probabilities.array[o], rel=1e-9)
                    assert r.charge.array[k] == pytest.approx(p.charge.array[o], rel=1e-12)
            if R not in reach_X:
                assert r.solved_charge.array[gc.rules.index(R)] == pytest.approx(
                    p.solved_charge.array[g.rules.index(R)], rel=1e-9)


def test_composition_orphans_are_pruned():
    """VII.24(e): rules of G_1 reachable only through X are pruned with X."""
    g1 = scfg.Grammar.from_text('S -> X "t" | "u"\nX -> Y\nY -> "y"')
    q = scfg.Grammar.from_text('Z -> "z" Z | "e"').price()
    c = scfg.compose(g1.price(), q, "X")
    assert set(c.priced.grammar.rules) == {"S", "Z"}
    L.check_pricing(c.priced)


def test_identical_rules_of_two_summands_are_identified_by_a_merge():
    """VII.24(e): shared rules between the summands that are the same up to the relabelling are identified afterwards by
    a bisimulation merge: the union of a grammar with a renamed copy of itself merges (coarsest) to a start over one
    copy."""
    a = scfg.Grammar.from_text('S -> "a" S | "b"').price()
    b = scfg.Grammar.from_text('T -> "a" T | "b"').price()
    u = scfg.union(a, b)
    m = scfg.structure.coarsest(u.priced.grammar).apply(u.priced)
    assert len(m.priced.grammar.rules) == 2
    L.check_pricing(m.priced)
