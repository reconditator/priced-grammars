"""G58 -- DEPTH-LIMIT: the depth-indexed unrolling, and the exact depth limit.

Guarantee G58 (quoted):

    "Depth limits: the depth-indexed unrolling of an admissible grammar, restricted in one step along the productions
    the bound allows, is an admissible grammar whenever some derivation meets the bound (grow: height at most `K`;
    full: every node applying a terminal production at depth `K − 1`, the root at depth `0`; ramped: their union over
    a range, admissible when no bound of the range is refused), priced safely; its derivations are exactly the base
    derivations meeting the bound (for the ramped family, the pairs of a bound of the range and a base derivation
    meeting it); and as the bound grows the "at most `K`" grammar's
    pricing under a data-charge family at kept shares from every share vector (equal shares included) returns to the
    base pricing at the solver's geometric rate (under the re-based charge it need not: the reference instance's
    witness, VII.26(d)); the exact depth limit — the base given height at most `K` — is the constraint by the height
    automaton at its conditional share vector, and returns to the base under every family. The bottom-up height
    automaton at equal shares gives the same derivation set but a different pricing, which need not return to the
    base (stated witnesses, VII.26(b))."

(VII.26(a)-(e) with (c′), VII.39(a)-(d), VII.D14. Height: a leaf production has height one. Depth: "every leaf
at depth K" here and in the wording above counts the root at depth 1; VII.26(a)
(`PricedGrammars.Book.ChapterVII.growGrammar_isAdmissibleGrammar_of_height_le`, the full mask) says the same with the root at depth 0: every node
applying a terminal production at depth K − 1.)

Oracles: my enumerator; my own height and "every leaf at depth K" (root at depth 1) predicates on derivation tuples; my P(height <= K)
by the recursion h_k(R) = sum_p P(p|R) prod h_{k-1}(S); my fixed point and pricing output; the correspondence of the
change used only to relabel nodes (all claims about it checked by me). On every battery shape, random data charges
(random costs) and random shares / equal shares:
  * (a) grow, full, ramped: safe, forgetting depths is a bijection onto the base derivations of height <= K (resp. all
    leaves at depth K), node counts and accumulated charge kept; ramped: pairs (K, tau), one per bound;
  * (c) data charge at equal shares, and (c′) at KEEP from random share vectors m: Γ̄((s,0)) and the probability of
    every fixed base derivation converge to the base's at m as K grows, monotonically (checked at K = 4, 8, 16, 32:
    the error never rises and ends below 1e-6 or 1e-3 of its first value; the rate is
    the solver's, VII.26(c)
    (PricedGrammars.Book.ChapterVII.tendsto_growGrammar_chargedLfp_prob));
  * (b) the bottom-up height automaton at the shares CONSTRAIN hands on does not return: the witnesses `s -> a | s s`
    (at most 2/3 on height one, the base has (1 + sqrt 5)/4) and `s -> a | s` (mass on a fixed height -> 0, at heights
    1, 2, 3); and at every charge >= c > 0 and every share vector the solved charge through a production of a
    height-(i+1) copy, and through the fresh start production to height i+1, is at least (i+1)·c;
  * (e) the witness: `s -> a | s` unit charge, equal shares: Γ̄(s) = sqrt 2, P(a) = sqrt2/2; G^{<=2}: Γ̄((s,1)) = 1,
    Γ̄((s,0)) = 4/3, law (2/3, 1/3); the base given height <= 2 is (0.7735, 0.2265): a depth limit is not a conditioning;
  * VII.39: `exact_depth_limit`: P'(tau) = P(tau | height <= K) derivation by derivation at every family (data and a
    re-based generic family), returns to the base as K grows (monotone; the error below 2e-2 at K = 14 is asserted only
    on the shapes of at most two references -- on ternary, tangled and wide the product's size caps K at 6 or 3 and only
    monotonicity is checked), at most K copies per rule and (K-1)^(number of references)
    productions per production; (c) the witness (0.7735, 0.2265) against (2/3, 1/3);
  * the re-based Diversity witness VII.26(d): the Diversity unrolling is uniform (1/K), the exact depth limit returns.
"""

import itertools
import math

import l4families as F
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Refused
from scfg.structure import HeightAutomaton, exact_depth_limit, ramped

ids = [f.__name__ for f in BATTERY]


def all_leaves_at(d, K, depth=1):
    if not d[2]:
        return depth == K
    return all(all_leaves_at(c, K, depth + 1) for c in d[2])


def to_old_fn(change):
    corr = dict(change.correspondence)

    def f(d):
        o = corr[(d[0], d[1])]
        assert len(o) == 1
        return (o[0][0], o[0][1], tuple(f(c) for c in d[2]))

    return f


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("mode", ["grow", "full"])
def test_depth_limit_derivations_are_the_base_derivations_meeting_the_bound(make, mode):
    p = L.priced_random(make(), 1, spread=1.2)
    g = p.grammar
    gam = p.charge.array
    pold = L.pindex(g)
    done = 0
    for K in range(1, 6):
        try:
            c = p.depth_limit(K, mode=mode)
        except Refused:
            continue
        r = c.priced
        L.check_pricing(r)
        gd = r.grammar
        f = to_old_fn(c)
        N = L.choose_N(gd, cap=1200, nmax=10)
        new_ds = L.derivations(gd, N)
        imgs = [f(d) for d in new_ds]
        assert len(set(imgs)) == len(imgs), "forgetting depths is not injective"
        meets = (lambda d: L.height(d) <= K) if mode == "grow" else (lambda d: all_leaves_at(d, K))
        want = {d for d in L.derivations(g, N) if meets(d)}
        assert set(imgs) == want
        pn = L.pindex(gd)
        for d, i in zip(new_ds, imgs):
            assert L.size_of(d) == L.size_of(i)
            assert L.accumulated(d, r.charge.array, pn) == pytest.approx(L.accumulated(i, gam, pold), rel=1e-9)
        done += 1
    if done == 0:
        pytest.skip("no bound up to 5 is met on this shape")


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("mode", ["grow", "full"])
def test_ramped_family_is_the_union_one_derivation_per_bound(make, mode):
    """VII.26(a): the ramped family's derivations are the pairs (K, tau), one per bound; every grow derivation of
    height <= K1 is reached once per bound of the ramp."""
    p = L.priced_random(make(), 2)
    g = p.grammar
    lo, hi = 2, 4
    try:
        p.depth_limit(lo, mode=mode)
        for K in range(lo + 1, hi + 1):
            p.depth_limit(K, mode=mode)
    except Refused:
        pytest.skip("a bound of the ramp is refused on this shape")
    cr = ramped(p, lo, hi, mode=mode)
    L.check_pricing(cr.priced)
    gr = cr.priced.grammar
    N = L.choose_N(gr, cap=2000, nmax=10)
    have = L.sizes_multiset(L.derivations(gr, N))
    want = {}
    for K in range(lo, hi + 1):
        meets = (lambda d: L.height(d) <= K) if mode == "grow" else (lambda d: all_leaves_at(d, K))
        for d in L.derivations(g, N):
            if meets(d):
                want[L.size_of(d) + 1] = want.get(L.size_of(d) + 1, 0) + 1
    assert {k: v for k, v in have.items() if k <= N} == {k: v for k, v in want.items() if k <= N}


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("equal", [True, False], ids=["equal", "kept-random"])
def test_grow_returns_to_the_base_under_a_data_charge_at_kept_shares(make, equal):
    """VII.26(c): at equal shares and a data charge Γ̄((s,0)) -> Γ̄(s), the probability of each fixed base derivation
    tends to its base probability, monotonically in K (no geometric rate asserted). VII.26(c′): "At every share vector m of G, under KEEP (each kept
    copy (R, d) takes R's row, VII.D20), the same holds: ... Γ̄((R, d)) → Γ̄_m(R) and P((p, d) | (R, d)) → P_m(p | R)"
    (random m, the default KEEP policy)."""
    p = L.priced_random(make(), 3, equal=equal)
    g = p.grammar
    gbar0 = p.solved_charge.array[g.start_index]
    errs = []
    Ks = (4, 8, 16, 32)
    tau = L.derivations(g, 4)[:3]
    P = p.probabilities.array
    pold = L.pindex(g)
    perr = {t: [] for t in tau}
    for K in Ks:
        try:
            c = p.depth_limit(K)
        except Refused:
            pytest.skip("bound refused")
        r = c.priced
        gd = r.grammar
        errs.append(abs(r.solved_charge.array[0] - gbar0) / gbar0)
        f = to_old_fn(c)
        Pd = r.probabilities.array
        pn = L.pindex(gd)
        for t in tau:
            # the derivation of the unrolled grammar mapping to t (size <= 4 so enumerate exactly)
            for d in L.derivations(gd, L.size_of(t)):
                if f(d) == t:
                    perr[t].append(abs(L.prob(d, Pd, pn) - L.prob(t, P, pold)))
    assert errs[-1] < 1e-6 or errs[-1] <= errs[0] * 1e-3, errs
    assert all(b <= a * 1.0000001 + 1e-15 for a, b in itertools.pairwise(errs)), errs
    for t, e in perr.items():
        assert e[-1] <= e[0] + 1e-15 and e[-1] < 1e-5, (t, e)


def test_depth_limit_is_not_a_conditioning_witness():
    """VII.26(e): on `s -> a | s` at the unit charge and equal shares Γ̄(s) = sqrt 2, P(a) = sqrt2/2; G^{<=2} has
    Γ̄((s,1)) = 1, Γ̄((s,0)) = 4/3, law (2/3, 1/3) on the derivations `a` and `s a`; the base law conditioned on height
    <= 2 is (0.7735, 0.2265)."""
    g = scfg.Grammar.from_text('s -> a | s'.replace("a", '"a"'))
    p = g.price(charge=scfg.UnitCharge())
    assert p.solved_charge.array[0] == pytest.approx(math.sqrt(2), rel=1e-12)
    assert p.probabilities.array[0] == pytest.approx(math.sqrt(2) / 2, rel=1e-12)
    c = p.depth_limit(2)
    r = c.priced
    assert sorted(r.solved_charge.array) == pytest.approx([1.0, 4 / 3], rel=1e-12)
    pn = L.pindex(r.grammar)
    ds = L.derivations(r.grammar, 3)
    assert sorted(L.prob(d, r.probabilities.array, pn) for d in ds) == pytest.approx([1 / 3, 2 / 3], rel=1e-12)
    pa = math.sqrt(2) / 2
    cond = [pa / (pa + (1 - pa) * pa), (1 - pa) * pa / (pa + (1 - pa) * pa)]
    assert cond == pytest.approx([0.7735, 0.2265], abs=5e-5)
    e = exact_depth_limit(p, 2).priced
    pe = L.pindex(e.grammar)
    got = sorted(L.prob(d, e.probabilities.array, pe) for d in L.derivations(e.grammar, 4))
    assert got == pytest.approx(sorted(cond), rel=1e-9)


def height_one_mass(change):
    r = change.priced
    gd = r.grammar
    pn = L.pindex(gd)
    return sum(L.prob(d, r.probabilities.array, pn) for d in L.derivations(gd, 2) if L.size_of(d) == 2)


def test_bottom_up_height_automaton_does_not_return_witnesses():
    """VII.26(b): CONSTRAIN by the bottom-up height automaton at the shares it hands on gives the same derivation set
    but a pricing that does not return. `s -> a | s s` at the unit charge: for every K >= 2 at most 2/3 on height one
    (the derivation `a`), while the base puts (1 + sqrt 5)/4 = .809 on `a`; `s -> a | s`: the mass on height one tends to
    zero as K grows."""
    g = scfg.Grammar.from_text('s -> "a" | s s')
    p = g.price(charge=scfg.UnitCharge())
    base = p.probabilities.array[0]
    assert base == pytest.approx((1 + math.sqrt(5)) / 4, rel=1e-9)
    for K in range(2, 8):
        m1 = height_one_mass(p.constrain(HeightAutomaton(K)))
        assert m1 <= 2 / 3 + 1e-9, (K, m1)
        assert abs(m1 - base) > 0.1
    g2 = scfg.Grammar.from_text('s -> "a" | s')
    p2 = g2.price(charge=scfg.UnitCharge())
    ms = [height_one_mass(p2.constrain(HeightAutomaton(K))) for K in (2, 8, 32, 128, 512)]
    assert all(b < a * 0.8 for a, b in itertools.pairwise(ms)) and ms[-1] < 0.1 and ms[-1] < ms[0] / 5, ms  # decays like K^(-1/2)


def height_mass(change, h):
    """The start row's mass on exact height `h` (the fresh root plus a base derivation of height h; on `s -> a | s`
    that derivation is the chain of size h, so the fresh-rooted one has h + 1 nodes)."""
    r = change.priced
    gd = r.grammar
    pn = L.pindex(gd)
    return sum(L.prob(d, r.probabilities.array, pn) for d in L.derivations(gd, h + 1) if L.size_of(d) == h + 1)


def test_linear_witness_mass_on_every_fixed_height_tends_to_zero():
    """VII.26(b), the linear witness (`PricedGrammars.Book.ChapterVII.witness_heightStartLinearGrammar_startMass_tendsto`): on `s -> a | s` at the unit
    charge, the fresh start charged 1, equal shares, the height automaton's start row puts a mass on EVERY fixed height
    that tends to zero as K grows — checked at heights 1, 2, 3 (decreasing along K, and small at the largest K)."""
    p2 = scfg.Grammar.from_text('s -> "a" | s').price(charge=scfg.UnitCharge())
    Ks = (4, 16, 64, 256, 1024)
    for h in (1, 2, 3):
        ms = [height_mass(p2.constrain(HeightAutomaton(K)), h) for K in Ks]
        assert all(m > 0 for m in ms), (h, ms)
        assert all(b < a for a, b in itertools.pairwise(ms)), (h, ms)
        assert ms[-1] < 0.1 and ms[-1] < ms[0] / 4, (h, ms)


def _heights(g):
    """My exact height of every copy of the height automaton's constrained grammar (every derivation from a copy has
    the same height: 1 + the largest child height), and None for the fresh start (it mixes heights)."""
    kids = [L.kids(q) for q in g.productions]
    h = {}
    changed = True
    while changed:
        changed = False
        for k, q in enumerate(g.productions):
            if q.rule in h or q.rule == g.rules[g.start_index]:
                continue
            if all(c in h for c in kids[k]):
                h[q.rule] = 1 + max((h[c] for c in kids[k]), default=0)
                changed = True
    return h, kids


@pytest.mark.parametrize("text", ['s -> "a" | s s', 's -> "a" | s', 'S -> "a" S | T T | "b"\nT -> "c" | S'])
@pytest.mark.parametrize("seed", range(3))
def test_height_automaton_expected_charges_grow_linearly_in_the_height(text, seed):
    """VII.26(b) (`PricedGrammars.Book.ChapterVII.heightAutomaton_isAcceptedBy_prodChargeFun_lower`, its fourth conjunct): at EVERY charge of the constrained
    grammar bounded below by `c > 0` on every production and at EVERY share vector, the solved charge through a
    production of a kept copy of height `i + 1`, and through the fresh start production to height `i + 1`, is at
    least `(i + 1)·c`. My heights (`_heights`), random charges `c + Exp(1)` and random shares (my normalisation)."""
    K = 5
    q = scfg.Grammar.from_text(text).price(charge=scfg.UnitCharge()).constrain(HeightAutomaton(K)).priced
    g = q.grammar
    rng = np.random.default_rng(5800 + seed)
    c = 0.25 + seed * 0.5
    gamma = c + rng.exponential(1.0, len(g.productions))
    m = O.random_shares(g, rng, 1.5)
    r = g.price(charge=gamma, shares=m)
    thr = np.asarray(r.solved_charge_through.array, dtype=float)
    h, kids = _heights(g)
    start = g.rules[g.start_index]
    assert h and max(h.values()) <= K
    checked = 0
    for k, pr in enumerate(g.productions):
        hk_ = h[kids[k][0]] if pr.rule == start else h[pr.rule]
        assert thr[k] >= hk_ * c * (1 - 1e-12), (pr.rule, pr.index, hk_, thr[k])
        checked += 1
    assert checked == len(g.productions)


def hk(g, P, K):
    h = np.zeros(len(g.n))
    ks = L.child_rules(g)
    idx = {r: i for i, r in enumerate(g.rules)}
    for _ in range(K):
        new = np.zeros(len(g.n))
        for k, q in enumerate(g.productions):
            new[idx[q.rule]] += P[k] * np.prod([h[idx[c]] for c in ks[k]] or [1.0])
        h = new
    return h[g.start_index]


@pytest.mark.parametrize("make", BATTERY, ids=ids)
@pytest.mark.parametrize("family", ["step", "ref_count", "below"])
def test_exact_depth_limit_is_the_base_given_height_at_most_K(make, family):
    """VII.39(a): the exact depth limit draws the base given height <= K under every family (data charges and a
    component-supplied one): P'(tau) = P(tau)/P(height <= K) derivation by derivation; the derivations are those of
    height <= K."""
    gr = L.randomized(make(), 4)
    if family == "step":
        p = gr.price()
    elif family == "ref_count":
        p = gr.price(charge=F.RefCountCharge())
    else:
        p = gr.price(charge=F.BelowCharge())
    g = p.grammar
    P = p.probabilities.array
    pold = L.pindex(g)
    ran = 0
    for K in range(1, 6):
        try:
            c = exact_depth_limit(p, K)
        except Refused:
            continue
        r = c.priced
        L.check_pricing(r)
        gd = r.grammar
        N = L.choose_N(gd, cap=1000, nmax=9)
        corr = dict(c.correspondence)

        def f(d):
            o = corr[(d[0], d[1])][0]
            return (o[0], o[1], tuple(f(x) for x in d[2]))

        Z = hk(g, P, K)
        pn = L.pindex(gd)
        imgs = set()
        for d in L.derivations(gd, N):
            tau = f(d[2][0])
            assert L.height(tau) <= K
            imgs.add(tau)
            assert L.prob(d, r.probabilities.array, pn) == pytest.approx(L.prob(tau, P, pold) / Z, rel=1e-7)
        want = {d for d in L.derivations(g, N - 1) if L.height(d) <= K}
        assert want <= imgs
        ran += 1
    if ran == 0:
        pytest.skip("no bound up to 5 is met")


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_exact_depth_limit_returns_to_the_base_and_size_bounds(make):
    """VII.39(b),(d): P(tau | height <= K) -> P(tau) monotonically (the final error below 2e-2 at K = 14 only on shapes
    of at most two references; on ternary, tangled and wide only monotonicity); at most K copies per rule, at most
    (K-1)^(number of references) productions over each production."""
    p = L.priced_random(make(), 5, spread=0.8)
    g = p.grammar
    P = p.probabilities.array
    pold = L.pindex(g)
    tau = L.derivations(g, 3)[:3]
    prev = None
    max_refs = max(len(L.kids(q)) for q in g.productions)
    Ks = (3, 5, 8, 14) if max_refs <= 2 else ((3, 4, 5, 6) if max_refs <= 3 else (2, 3))
    for K in Ks:
        c = exact_depth_limit(p, K)
        r = c.priced
        gd = r.grammar
        corr = dict(c.correspondence)

        def f(d):
            o = corr[(d[0], d[1])][0]
            return (o[0], o[1], tuple(f(x) for x in d[2]))

        pn = L.pindex(gd)
        errs = {}
        for d in L.derivations(gd, 4):
            t = f(d[2][0])
            if t in tau:
                errs[t] = abs(L.prob(d, r.probabilities.array, pn) - L.prob(t, P, pold))
        if prev is not None:
            for t in errs:
                if t in prev:
                    assert errs[t] <= prev[t] + 1e-15
        prev = errs
        per_rule, per_prod = {}, {}
        for k, olds in corr.items():
            if olds:
                per_rule.setdefault(olds[0][0], set()).add(k[0])
                per_prod[olds[0]] = per_prod.get(olds[0], 0) + 1
        assert all(len(v) <= K for v in per_rule.values())
        for o, cnt in per_prod.items():
            assert cnt <= (K - 1) ** len(L.kids(g.productions[pold[o]]))
    if Ks[-1] >= 14:
        for t, e in (prev or {}).items():
            assert e < 2e-2, (t, e)


def test_rebased_witness_diversity():
    """VII.26(d), the reference instance: on `s -> a | <s>` the base (a single component: the Diversity charge is the unit
    charge) has P(a) = sqrt2/2, while `G^{<=K}` re-solves its Diversity base on an acyclic grammar, which is uniform on
    its K derivations: P(a at the root) = 1/K -> 0, so the unrolling does NOT return. The exact depth limit does
    (VII.39(b)): P(a | height <= K) = q / h_K with h_1 = q, h_k = q + (1 - q) h_{k-1} (my recursion), -> q."""
    g = scfg.Grammar.from_text('s -> "a" | s')
    p = g.price(charge=scfg.DiversityCharge())
    q = math.sqrt(2) / 2
    assert p.probabilities.array[0] == pytest.approx(q, rel=1e-12)
    for K in (2, 3, 5, 8, 13):
        c = p.depth_limit(K)
        assert c.charging == "re-based"
        L.check_pricing(c.priced)
        assert c.priced.probabilities.array[0] == pytest.approx(1.0 / K, rel=1e-9), K
    assert 0.2 * q > 1.0 / 13  # the unrolling's mass on `a` at the root has left the base's
    h = {1: q}
    for k in range(2, 40):
        h[k] = q + (1 - q) * h[k - 1]
    prev = float("inf")
    for K in (2, 4, 8, 16, 32):
        e = exact_depth_limit(p, K)
        L.check_pricing(e.priced)
        want = q / h[K]
        have = e.priced.probabilities.array
        assert np.min(np.abs(have - want)) < 1e-9, (K, want, have)
        assert q - 1e-15 <= want <= prev  # decreasing to the base's q from above
        prev = want
    assert abs(prev - q) < 1e-6
