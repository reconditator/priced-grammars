"""G84 -- the lift budget's ceiling.

Guarantee G84 (quoted):

    "The lift budget's ceiling: every lifted skeleton has its own charge ceiling below one at every share vector (at
    equal shares G6's), one ceiling serves every lift within a finite budget of blocks, whatever their orders, at
    equal shares and at the shares kept from any one share vector of the grammar, and no ceiling below one need serve
    all lifts (VII.40(c)), nor, on a grammar with a cyclic component, is one uniform over share vectors."

(VII.40(a)-(c), VII.40′; I.D15: a selection chooses one destination S_p per non-terminal production, E_sel(R,S) = sum of
m_p/n_R over the productions of R whose selected destination is S, rho_sel(G, m) = max over selections of rho(E_sel).
(a) "at every share vector m of G[B] and every positive charge, rho(M) <= kappa(G[B], m) <= rho_sel(G[B], m) < 1";
(b) over all lifts of at most B blocks rho_sel takes finitely many values (it reads production counts, shares and
referenced rule sets only) so one ceiling kappa_B < 1 serves the whole budget; "At KEEP from a share vector m of G ...
kappa_B(G, m) := max_B rho_sel(G[B], m^KEEP) < 1; where G has a cyclic component no ceiling is uniform in m (I.19(c))"; (c) witness: on
`s -> <s> | e`, lifting the chain blocks of orders 2..L adds L - 1 stays and rho_sel = kappa = L/(L+1) -> 1 as
L -> infinity, the total stay output tending to L/(L+1) as the exit's charge grows.)

Oracles: my own selection enumeration (`rho_sel`, all selections, my spectral radius), my fixed point and pricing output
at random positive charges (random costs) and at extreme charges (an exit at cost 1e9), my sampler of blocks (the public
`Block.from_derivation` on library draws) and exhaustive lifts of up to two blocks from a pool of candidates. The
library's `spectral_radius()` of the lifted priced grammar (at equal shares, at random share vectors of the lifted
skeleton through `with_shares`, and at the KEEP vector from random shares of G) is compared with my radius and bounded
by my rho_sel at the same shares; the library's `selection_radius(priced, m)` is the selection bound rho_sel(G[B], m)
of VII.40(a) (I.D15) itself and equals mine. The ceilings kappa are not computed by the library; my kappa_B is the
largest of my rho_sel over the budget. Run on every battery
shape for (a)/(b), on the witness for (c), and on `s -> <s> | e` for the absence of a ceiling uniform in m.
"""

import itertools

import l4changes as C
import l4oracle as L
import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg.structure import Block, equal_share_radius, selection_radius

ids = [f.__name__ for f in BATTERY]


def rho_sel(g, limit=20000, m=None):
    """max over selections (one referenced rule per production with a reference) of rho(E_sel) at the shares `m`
    (equal shares by default): E_sel(R, S) = sum of m_p / n_R over the productions of R selecting S."""
    m = np.ones(len(g.productions)) if m is None else np.asarray(m, dtype=float)
    names = list(g.rules)
    idx = {r: i for i, r in enumerate(names)}
    n = len(names)
    opts = []
    for k, p in enumerate(g.productions):
        dests = sorted({idx[c] for c in L.kids(p)})
        if dests:
            opts.append((k, dests))
    total = 1
    for _, d in opts:
        total *= len(d)
    if total > limit:
        return None
    best = 0.0
    for choice in itertools.product(*[d for _, d in opts]):
        E = np.zeros((n, n))
        for (k, _), S in zip(opts, choice):
            R = idx[g.productions[k].rule]
            E[R, S] += m[k] / g.n[R]
        best = max(best, O.rho(E))
    return best


def rho_equal(g, gamma, m=None):
    m = np.ones(len(g.productions)) if m is None else np.asarray(m, dtype=float)
    gbar = O.solve_fixed_point(g, gamma, m)
    P, _ = O.output(g, gamma, m, gbar)
    return O.rho(O.mean_matrix(g, P))


def block_pool(p, k=6):
    pool = []
    for depth in (1, 2):
        for b in C.sample_blocks(p, k, seed=3 + depth, depth=depth):
            if b not in pool:
                pool.append(b)
    return pool[:k]


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_every_lifted_skeleton_has_its_own_ceiling_below_one(make):
    """VII.40(a): rho(M) <= kappa(G[B]) <= rho_sel(G[B]) < 1 at equal shares and every positive charge; the library's
    per-lift number `ceiling` is my radius at its charge and below my rho_sel."""
    p = L.priced_random(make(), 1, equal=True)
    pool = block_pool(p, 4)
    if not pool:
        pytest.skip("no block")
    rng = np.random.default_rng(7)
    for sel in ([pool[0]], pool[:2], pool):
        c = p.lift(sel, shares=scfg.structure.Equal())
        gl = c.priced.grammar
        rs = rho_sel(gl)
        if rs is None:
            continue
        assert rs < 1.0 - 1e-9
        assert c.priced.spectral_radius() == pytest.approx(rho_equal(gl, c.priced.charge.array), rel=1e-8)
        assert c.priced.spectral_radius() <= rs + 1e-9
        for _ in range(60):
            gam = O.random_charge(gl, rng, 1e-3, 1e3)
            assert rho_equal(gl, gam) <= rs + 1e-9, "a charge exceeded the selection bound"
        for _ in range(10):  # extreme charges
            gam = np.exp(rng.choice([-20.0, 20.0], len(gl.productions)))
            assert rho_equal(gl, gam) <= rs + 1e-9


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_a_finite_budget_keeps_one_ceiling(make):
    """VII.40(b): over every lift of at most two blocks from a pool, rho_sel takes finitely many values determined by
    production counts and referenced rule sets only (two lifts with the same multiset of (root rule, destination
    set) of their lifted productions have the same rho_sel); the largest, kappa_B, is below one and serves every lift
    of the budget at random charges."""
    p = L.priced_random(make(), 2, equal=True)
    pool = block_pool(p, 5)
    if len(pool) < 2:
        pytest.skip("pool too small")
    rng = np.random.default_rng(3)
    vals, sigs = [], {}
    lifts = [[b] for b in pool] + [list(c) for c in itertools.combinations(pool, 2)]
    for sel in lifts:
        c = p.lift(sel, shares=scfg.structure.Equal())
        gl = c.priced.grammar
        rs = rho_sel(gl)
        if rs is None:
            continue
        old = {(q.rule, q.index) for q in p.grammar.productions}
        sig = tuple(sorted((q.rule, tuple(sorted(set(L.kids(q))))) for q in gl.productions if (q.rule, q.index) not in old))
        sigs.setdefault(sig, set()).add(round(rs, 12))
        vals.append((rs, gl, c))
    if not vals:
        pytest.skip("selection enumeration too large")
    for sig, rs_set in sigs.items():
        assert len(rs_set) == 1, "rho_sel depends on more than counts and referenced rule sets"
    kappa_B = max(v[0] for v in vals)
    assert kappa_B < 1.0 - 1e-9
    for rs, gl, c in vals:
        for _ in range(15):
            assert rho_equal(gl, O.random_charge(gl, rng, 1e-3, 1e3)) <= kappa_B + 1e-9


def chain_block(order):
    """The chain of `order` nodes of the stay `s -> <s>`: the block of that order (a path)."""
    b = Block(("s", 0))
    for _ in range(order - 1):
        b = Block(("s", 0), {0: b})
    return b


@pytest.mark.parametrize("L_", [1, 2, 3, 4, 6, 9])
def test_unbounded_budget_has_no_ceiling_witness(L_):
    """VII.40(c): on `s -> <s> | e`, lifting the chain blocks of orders 2..L adds L - 1 stays at s;
    rho_sel = kappa = L/(L+1); at an exit charged 1e9 the radius approaches L/(L+1) from below, and no charge exceeds it."""
    g = scfg.Grammar.from_text('s -> s | "e" [cost=1e9]')
    p = g.price()
    blocks = [chain_block(k) for k in range(2, L_ + 1)]
    r = p.lift(blocks, shares=scfg.structure.Equal()).priced if blocks else p
    gl = r.grammar
    stays = [q for q in gl.productions if L.kids(q)]
    assert len(stays) == L_ and len(gl.productions) == L_ + 1
    rs = rho_sel(gl)
    assert rs == pytest.approx(L_ / (L_ + 1), rel=1e-12)
    # radius at the extreme exit charge approaches the ceiling from below
    rho = rho_equal(gl, r.charge.array)
    assert rho < rs
    assert rho == pytest.approx(rs, abs=1e-3 * max(1.0, 1))
    assert r.spectral_radius() == pytest.approx(rho, rel=1e-8)
    assert selection_radius(r) == pytest.approx(L_ / (L_ + 1), rel=1e-12)     # the library's rho_sel: L/(L+1)
    rng = np.random.default_rng(L_)
    for _ in range(50):
        assert rho_equal(gl, O.random_charge(gl, rng, 1e-6, 1e9)) <= rs + 1e-12


def test_ceilings_of_the_chain_family_tend_to_one():
    """No ceiling below one serves all lifts: the per-lift ceilings L/(L+1) of the chain family are increasing and
    exceed any c < 1."""
    vals = []
    for L_ in (1, 2, 4, 8, 16, 32, 64):
        g = scfg.Grammar.from_text('s -> s | "e" [cost=1e9]')
        p = g.price()
        blocks = [chain_block(k) for k in range(2, L_ + 1)]
        r = p.lift(blocks, shares=scfg.structure.Equal()).priced if blocks else p
        vals.append(rho_sel(r.grammar))
    assert all(b > a for a, b in itertools.pairwise(vals))
    assert vals[-1] > 0.98 and all(v < 1 for v in vals)


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_own_ceiling_at_every_share_vector_and_at_keep(make):
    """VII.40′(a) at every m: "at every share vector m of G[B] and every positive charge, rho(M) <= kappa(G[B], m) <=
    rho_sel(G[B], m) < 1" (Lean: PricedGrammars.Book.ChapterVII.liftGraph_chargeCeiling_of_isShareVector), at random share vectors of the lifted skeleton and at the KEEP vector
    from random shares of G; the library's `selection_radius` is my rho_sel at those shares, and its radius at those
    shares (`with_shares(m).spectral_radius()`) is my radius and at most rho_sel."""
    p = L.priced_random(make(), 5)
    pool = block_pool(p, 4)
    if not pool:
        pytest.skip("no block")
    rng = np.random.default_rng(11)
    ran = 0
    for sel in ([pool[0]], pool[:2], pool):
        c = p.lift(sel)  # KEEP from p's random shares
        gl = c.priced.grammar
        for m in [c.priced.shares.array] + [O.random_shares(gl, rng, 1.2) for _ in range(3)]:
            rs = rho_sel(gl, m=m)
            if rs is None:
                continue
            assert rs < 1.0 - 1e-9
            assert selection_radius(c.priced, m) == pytest.approx(rs, rel=1e-9)
            got = c.priced.with_shares(m).spectral_radius()
            assert got == pytest.approx(rho_equal(gl, c.priced.charge.array, m), rel=1e-8)
            assert got <= rs + 1e-9
            for _ in range(30):
                assert rho_equal(gl, O.random_charge(gl, rng, 1e-3, 1e3), m) <= rs + 1e-9
            ran += 1
        assert equal_share_radius(c.priced) == pytest.approx(rho_equal(gl, c.priced.charge.array), rel=1e-8)
    if ran == 0:
        pytest.skip("selection enumeration too large")


@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_a_finite_budget_keeps_one_ceiling_at_keep_from_a_fixed_share_vector(make):
    """VII.40′(b) at KEEP: "At KEEP from a share vector m of G (old rows m, each lifted production at share one) ...
    kappa_B(G, m) := max_B rho_sel(G[B], m^KEEP) < 1" (Lean: PricedGrammars.Book.ChapterVII.budget_chargeCeiling_liftKeepShares): over every lift of at most two blocks from
    a pool, the KEEP radii at random charges stay below the one value kappa_B(G, m)."""
    p = L.priced_random(make(), 6)
    pool = block_pool(p, 5)
    if len(pool) < 2:
        pytest.skip("pool too small")
    rng = np.random.default_rng(4)
    vals = []
    for sel in [[b] for b in pool] + [list(c) for c in itertools.combinations(pool, 2)]:
        c = p.lift(sel)
        m = c.priced.shares.array
        rs = rho_sel(c.priced.grammar, m=m)
        if rs is not None:
            vals.append((rs, c, m))
    if not vals:
        pytest.skip("selection enumeration too large")
    kappa = max(v[0] for v in vals)
    assert kappa < 1.0 - 1e-9
    for rs, c, m in vals:
        gl = c.priced.grammar
        assert selection_radius(c.priced) == pytest.approx(rs, rel=1e-9)        # rho_sel at the KEEP vector
        assert selection_radius(c.priced) <= kappa + 1e-9
        for _ in range(10):
            assert rho_equal(gl, O.random_charge(gl, rng, 1e-3, 1e3), m) <= kappa + 1e-9


def test_no_ceiling_is_uniform_over_share_vectors():
    """VII.40(b): "where G has a cyclic component no ceiling is uniform in m (I.19(c))": on `s -> <s> | e` (no lift, the empty budget) the
    selection bound at the share vector (2 - eps, eps) is 1 - eps/2 -> 1 (mine and the library's `selection_radius`),
    and the radius at an exit charged 1e9 approaches it from below."""
    g = scfg.Grammar.from_text('s -> s | "e" [cost=1e9]')
    p = g.price()
    for eps in (0.5, 0.1, 0.01, 0.001):
        m = np.array([2 - eps, eps])
        assert rho_sel(g, m=m) == pytest.approx(1 - eps / 2, rel=1e-12)
        assert selection_radius(p, m) == pytest.approx(1 - eps / 2, rel=1e-12)
        r = p.with_shares(m).spectral_radius()
        assert r < 1 - eps / 2 + 1e-12 and r > 1 - eps / 2 - 1e-3
