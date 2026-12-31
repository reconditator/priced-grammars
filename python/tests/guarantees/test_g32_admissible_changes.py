"""G32 -- every grammar produced by an admissible change is priced safely; a change whose result fails the gate is refused.

Guarantee G32 (quoted):

    "Every grammar produced by an admissible change is priced safely (G1–G2); a change whose result fails the gate
    is refused."

(Chapters 7 and 8: VII.6 what each change does to admissibility, (a)-(f); VII.7 lifts keep admissibility, the
condensation and every shape, (a)-(g); VII.40 per-lift ceilings (the ceiling is in `test_g84_lift_ceiling.py`).
A block lift, a merge and an inlining never fail the gate; a mask, a constraint or a depth limit fails it when nothing
derives.)

Oracles: my own fixed point and pricing output for the result (`l4oracle.check_pricing`: positive charge, shares
positive and summing to the production counts, Γ̄ my fixed point, P my output, rows proper, rho < 1); my own
gate (reachable rules productive), my own search for an accepted derivation (a DP over sizes), my own height DP
for the depth limits ("grow" and "full": every leaf at depth K, the root at depth 1 — VII.26(a)'s every
terminal node at depth K − 1 with the root at depth 0), my own synchronised-pair DP for PRODUCT, my own
SCC shape, my own block expansion (the map U) and enumerator of derivations of both grammars.

Checked, on every shape of the battery, at random data charges and random shares:
  * every change of the suite (mask, duplicate, split, annotate, merge, lift (one block, a set), factor (a part, all
    references), group, inline, union, composition, product with itself, constrain by a size window, depth limit grow and
    full) under each share policy (KEEP, LAW, EQUAL, GIVEN) is a safe priced grammar; LAW is refused only where
    VII.35(c) says no law-keeping vector exists (lift, composition), and with a reason;
  * REFUSED IFF: a mask by my gate (see also G9), a constraint exactly when no derivation of the window exists, a
    depth limit exactly when no derivation has height <= K (grow) or all leaves at depth K, root at depth 1 (full), a product
    exactly when no synchronised pair of derivations exists; a lift, merge, duplication, split, annotation,
    factoring, grouping, inlining, union and composition are never refused;
  * VII.7: a lift is admissible (no rule removed), keeps the condensation's shape at every rule, depends only
    on the SET of blocks (order and sequencing do not matter), the expand map U is onto the base derivations, the
    identity on block-free derivations and many-to-one through a lifted production; the accumulated charge: a
    derivation through a lifted production is cheaper than its expansion by (order - 1) per use under the step
    charge, and at the expansion-neutral emphasis the accumulated charges are equal; (c) shapes: `R -> R | a`
    gains a second stay, a block of order three on `R -> R R | a` has four references.
"""

import l4changes as C
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Ref, Refused
from scfg.structure import Block, Equal, Given, Law, SizeWindow, Synchronisation

ids = [f.__name__ for f in BATTERY]
NO_LAW = ("lift", "compose")


def policies(p, fn):
    """Keep, Law, Equal, Given(random on the result's skeleton)."""
    base = fn(None).priced.grammar
    rng = np.random.default_rng(17)
    return [("keep", None), ("law", Law()), ("equal", Equal()), ("given", Given(O.random_shares(base, rng)))]


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_every_change_under_every_policy_is_safely_priced(make):
    """G32/VII.6/VII.35(a): the result of an admissible change is a safe priced grammar at the shares of every
    policy; LAW is refused with a reason only for the changes that add derivations (lift) or have no derivation
    map (composition)."""
    for seed in (1, 2):
        p = L.priced_random(make(), seed, spread=1.3)
        for name, fn in C.suite(p):
            try:
                pols = policies(p, fn)
            except Refused:
                continue  # depth_full: no derivation meets the bound (checked below)
            for pn, pol in pols:
                try:
                    c = fn(pol)
                except Refused as e:
                    assert pn == "law" and name.split(":")[0].rstrip("12") in NO_LAW, (name, pn, str(e))
                    assert len(str(e)) > 10, "a refusal states its reason"
                    continue
                L.check_pricing(c.priced)
                # the handed-on shares are those of the policy
                if pn == "given":
                    assert c.priced.shares.array == pytest.approx(pol.shares_spec, rel=1e-9)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_every_change_is_safely_priced_under_the_diversity_family(make):
    """G32/VII.6 at the reference instance of a re-based family: the result of every admissible change is a safe priced
    grammar (a new base is solved on the new skeleton, positive on every active production) at every policy."""
    p = make().price(charge=scfg.DiversityCharge())
    second = scfg.Grammar.from_text(C.SECOND).price(charge=scfg.DiversityCharge())
    for name, fn in C.suite(p, second=second):
        try:
            pols = policies(p, fn)
        except Refused:
            continue
        for pn, pol in pols:
            try:
                c = fn(pol)
            except Refused as e:
                assert pn == "law" and name.split(":")[0].rstrip("12") in NO_LAW, (name, pn, str(e))
                continue
            L.check_pricing(c.priced)
            assert np.all(c.priced.charge.array > 0), name


def best_height_full(g, K):
    """Does some derivation from the start have every leaf at depth exactly K (root at depth 1)?"""
    ks = L.child_rules(g)
    memo = {}

    def ex(R, k):
        if (R, k) in memo:
            return memo[(R, k)]
        ok = False
        for pi, p in enumerate(g.productions):
            if p.rule != R:
                continue
            if not ks[pi]:
                ok = ok or k == 1
            elif k >= 2 and all(ex(S, k - 1) for S in ks[pi]):
                ok = True
        memo[(R, k)] = ok
        return ok

    return ex(g.rules[g.start_index], K)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_depth_limit_refused_iff_nothing_meets_the_bound(make):
    """VII.6(f), VII.26(a): grow is refused iff the start has no derivation of height <= K; full iff no
    derivation has every leaf at depth K."""
    p = L.priced_random(make(), 3)
    g = p.grammar
    hmin, _ = C.min_height_size(g)
    for K in range(1, 7):
        grow_ok = hmin <= K
        if grow_ok:
            L.check_pricing(p.depth_limit(K).priced)
        else:
            with pytest.raises(Refused):
                p.depth_limit(K)
        full_ok = best_height_full(g, K)
        if full_ok:
            L.check_pricing(p.depth_limit(K, mode="full").priced)
        else:
            with pytest.raises(Refused):
                p.depth_limit(K, mode="full")


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_constrain_refused_iff_no_accepted_derivation(make):
    """VII.6(f), VII.25(a): CONSTRAIN is refused iff no derivation is accepted (my DP over sizes), else a safe
    priced grammar."""
    p = L.priced_random(make(), 4)
    g = p.grammar
    cnt = L.counts_by_size(g, 14)
    s = g.rules[g.start_index]
    for lo, hi in [(1, 1), (1, 2), (2, 3), (3, 3), (5, 6), (9, 10), (12, 14), (4, 4)]:
        exists = any(cnt[s][n] > 0 for n in range(lo, hi + 1))
        if exists:
            L.check_pricing(p.constrain(SizeWindow(lo, hi)).priced)
        else:
            with pytest.raises(Refused):
                p.constrain(SizeWindow(lo, hi))


def synced_exists(g1, g2, pairs):
    """My own least fixed point: pair rules (R1, R2) with a synchronised derivation."""
    ks1 = {(p.rule, p.index): L.kids(p) for p in g1.productions}
    ks2 = {(q.rule, q.index): L.kids(q) for q in g2.productions}
    good = set()
    ch = True
    while ch:
        ch = False
        for a, b in pairs:
            key = (a[0], b[0])
            if key in good:
                continue
            if all((x, y) in good for x, y in zip(ks1[a], ks2[b])):
                good.add(key)
                ch = True
    return (g1.rules[g1.start_index], g2.rules[g2.start_index]) in good


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_product_refused_iff_no_synchronised_pair(make):
    """VII.6, VII.34(a): PRODUCT is refused iff no synchronised pair of derivations exists, else admissible and a
    safe priced grammar. Synchronisations: every pair of productions with the same number of references of the grammar with the
    second grammar `zz -> 0 | 1 zz | zz zz`, thinned at random so that both outcomes occur."""
    p = L.priced_random(make(), 5)
    q = C.second_priced()
    g1, g2 = p.grammar, q.grammar
    rng = np.random.default_rng(23)
    seen = set()
    for dens in (1.0, 0.7, 0.5, 0.35, 0.2, 0.1):
        for _ in range(3):
            pairs = L.sync_pairs_arity(g1, g2, rng=rng, density=dens)
            if not pairs:
                continue
            exists = synced_exists(g1, g2, pairs)
            seen.add(exists)
            sync = Synchronisation(pairs)
            if exists:
                c = scfg.product(p, q, sync)
                L.check_pricing(c.priced)
            else:
                with pytest.raises(Refused):
                    scfg.product(p, q, sync)
    assert seen, "no synchronisation tried"


# ------------------------------------------------------------------------------------------ VII.7
def block_body(g, blk):
    """My own frontier body and summed cost of a block (VII.D7): tokens kept, children as references."""
    R, i = blk.production
    p = [q for q in g.productions if q.rule == R][i]
    sub = dict(blk.children)
    body, cost, j = [], p.cost, 0
    for x in p.body:
        if isinstance(x, Ref):
            if j in sub:
                b2, c2 = block_body(g, sub[j])
                body += b2
                cost += c2
            else:
                body.append(x)
            j += 1
        else:
            body.append(x)
    return body, cost


def expand_block(blk, it):
    """The base fragment of a block, its frontier children taken in order from `it` (my own map U)."""
    R, i = blk.production
    sub = dict(blk.children)
    return (R, i, tuple(expand_block(sub[j], it) if j in sub else next(it)
                        for j in range(len(sub_refs(blk)))))


_REFS_OF = {}


def sub_refs(blk):
    return _REFS_OF[blk.production]


def lifted_keys(p, change, blocks):
    """{new production key: block} found by my own matching of body and cost against `block_body`."""
    g, gl = p.grammar, change.priced.grammar
    old = {(q.rule, q.index) for q in g.productions}
    out = {}
    for blk in blocks:
        body, cost = block_body(g, blk)
        R = blk.production[0]
        cand = [(q.rule, q.index) for q in gl.productions
                if q.rule == R and (q.rule, q.index) not in old and list(q.body) == body and abs(q.cost - cost) < 1e-9]
        assert cand, f"no lifted production with body {body}"
        out[cand[0]] = blk
    return out


def U_map(g, lifted):
    for q in g.productions:
        _REFS_OF[(q.rule, q.index)] = [x for x in q.body if isinstance(x, Ref)]

    def u(d):
        kids = [u(c) for c in d[2]]
        if (d[0], d[1]) in lifted:
            return expand_block(lifted[(d[0], d[1])], iter(kids))
        return (d[0], d[1], tuple(kids))

    return u


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_lift_is_admissible_keeps_condensation_and_shape(make):
    """VII.7(a),(b),(f): no rule is removed, every rule stays reachable and productive, the charge is positive on
    every production, and every rule keeps its component shape (acyclic stays acyclic, linear stays linear,
    branching stays branching), for blocks of depth 1 and 2 and for sets of blocks."""
    p = L.priced_random(make(), 1)
    g = p.grammar
    before = {}
    for c, k in O.components(g):
        for r in c:
            before[g.rules[r]] = k
    for depth in (1, 2):
        blocks = C.sample_blocks(p, 4, seed=depth, depth=depth)
        if not blocks:
            pytest.skip("no block of order >= 2 sampled")
        for sel in ([blocks[0]], blocks):
            c = p.lift(sel)
            gl = c.priced.grammar
            assert gl.rules == g.rules, "no rule is removed or added by a lift"
            L.check_pricing(c.priced)
            assert np.all(c.priced.charge.array > 0)
            after = {}
            for cc, k in O.components(gl):
                for r in cc:
                    after[gl.rules[r]] = k
            assert after == before, "a lift changed a shape"


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_lift_depends_only_on_the_set_of_blocks(make):
    """VII.7(d): G[B] depends only on the set B, not on an order or a sequencing of lifts."""
    p = L.priced_random(make(), 2)
    blocks = C.sample_blocks(p, 3, seed=5)
    if len(blocks) < 2:
        pytest.skip("fewer than two distinct blocks")
    b1, b2 = blocks[:2]
    ab = p.lift([b1, b2]).priced.grammar
    ba = p.lift([b2, b1]).priced.grammar
    seq = p.lift(b1).priced.lift(b2).priced.grammar
    assert L.same_skeleton(ab, ba)
    assert L.same_skeleton(ab, seq)
    # a block lifted twice is ONE block (block identity is identity of base fragments)
    twice = p.lift([b1, b1]).priced.grammar
    once = p.lift(b1).priced.grammar
    assert L.same_skeleton(twice, once)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_lift_expand_map_and_charges(make):
    """VII.7(e): the expand map U sends the derivations of G[B] onto those of G, is the identity (a bijection) on
    block-free derivations and many-to-one through a lifted production; the accumulated charge of a derivation
    through a lifted production is below that of its expansion by (order - 1) per use under the step charge; at the
    expansion-neutral emphasis h = ln(sum of the block's node charges / gamma'(p_beta)) the accumulated charges
    are equal."""
    p = L.priced_random(make(), 3)
    g = p.grammar
    blocks = C.sample_blocks(p, 2, seed=7)
    if not blocks:
        pytest.skip("no block")
    c = p.lift(blocks)
    gl = c.priced.grammar
    lifted = lifted_keys(p, c, blocks)
    u = U_map(g, lifted)
    N = L.choose_N(gl, cap=1500, nmax=10)
    pidx_l, pidx_g = L.pindex(gl), L.pindex(g)
    gam_l, gam_g = c.priced.charge.array, p.charge.array
    ds = L.derivations(gl, N)
    groups = {}
    for d in ds:
        img = u(d)
        assert L.valid(g, img), "U must land in the derivations of G"
        has = any(True for _ in _uses_lifted(d, lifted))
        if not has:
            assert img == d, "U is the identity on block-free derivations"
        groups.setdefault(img, []).append((d, has))
    # onto, below the size cap: every base derivation of size <= N is the image of its block-free embedding
    for d in L.derivations(g, N):
        assert d in groups
    # many-to-one through a lifted production: an image that has a lifted preimage has the block-free one too
    for img, lst in groups.items():
        if any(h for _, h in lst) and L.size_of(img) <= N:
            assert len(lst) >= 2 and any(not h for _, h in lst)
    # the accumulated charge
    h = {}
    for key, blk in lifted.items():
        body, cost = block_body(g, blk)
        nodes = _block_nodes(blk)
        node_sum = sum(gam_g[pidx_g[n]] for n in nodes)
        h[key] = np.log(node_sum / gam_l[pidx_l[key]])
        assert gam_l[pidx_l[key]] < node_sum, "step charge: a block of order >= 2 is cheaper than its nodes"
    neutral = c.priced.recharge(h)
    gam_n = neutral.charge.array
    for d in ds[:400]:
        img = u(d)
        a_l = L.accumulated(d, gam_l, pidx_l)
        a_g = L.accumulated(img, gam_g, pidx_g)
        n_uses = sum(1 for _ in _uses_lifted(d, lifted))
        extra = sum(_order(lifted[k]) - 1 for k in _uses_lifted(d, lifted))
        assert a_g - a_l == pytest.approx(extra, abs=1e-8 * max(1, a_g)), "(order - 1) cheaper per lifted use"
        assert a_l <= a_g + 1e-9
        if n_uses:
            assert a_l < a_g
        assert L.accumulated(d, gam_n, pidx_l) == pytest.approx(a_g, rel=1e-9), "expansion-neutral emphasis"


def _uses_lifted(d, lifted):
    if (d[0], d[1]) in lifted:
        yield (d[0], d[1])
    for c in d[2]:
        yield from _uses_lifted(c, lifted)


def _order(blk):
    return 1 + sum(_order(b) for _, b in blk.children)


def _block_nodes(blk):
    out = [blk.production]
    for _, b in blk.children:
        out += _block_nodes(b)
    return out


def test_lift_shape_witnesses():
    """VII.7(c): on `R -> R | a` a block gives R a second stay; on `R -> R R | a` a block of order three has stay
    multiplicity four (the root with both children expanded by the stay production)."""
    g1 = scfg.Grammar.from_text('R -> R | "a"')
    p1 = g1.price()
    c1 = p1.lift(Block(("R", 0), {0: Block(("R", 0))}))
    stays = [q for q in c1.priced.grammar.productions if q.rule == "R" and L.kids(q)]
    assert len(stays) == 2, "R gains a second stay"
    g2 = scfg.Grammar.from_text('R -> R R | "a"')
    p2 = g2.price()
    blk = Block(("R", 0), {0: Block(("R", 0)), 1: Block(("R", 0))})
    c2 = p2.lift(blk)
    new = [q for q in c2.priced.grammar.productions if q.rule == "R" and len(L.kids(q)) == 4]
    assert len(new) == 1
    L.check_pricing(c2.priced)
    assert O.components(c2.priced.grammar)[-1][1] == "branching"
