"""G72 -- the base law's divergence from a lift, read in the base namespace, is bounded on the lifted skeleton.

Guarantee G72 (quoted):

    "The divergence of the base's derivation law from a lift's derivation law, read in the base namespace, is at most
    the same divergence on the lifted skeleton, which the program computes in pricing form, and strictly less once a
    block is lifted and that divergence is finite; the other direction has no such bound, and is enclosed from both
    sides, for a probability law on the lifted skeleton of finite entropy and finite expected base size, by readings
    of it."

(VII.30(a)-(d), VII.28(d): with G[B] a lift of G, mu a strictly positive law on its derivations (the lifted
grammar's law), P the base law, iota the block-free embedding (U o iota = id) and U the expand map:
(a) KL(P || U_* mu) <= KL(iota_* P || mu); (b) the right side is a visit-weighted sum of row divergences on G[B]
(the base law read on the lift has rows P on the base productions and 0 on the lifted ones); (c) the inequality is
strict for strictly positive mu when B is nonempty, the gap being 𝔼_P[-ln mu(iota(sigma) | U = sigma)] > 0; (d) the other
direction KL(U_* mu || P) is bounded by no divergence on G[B] (KL(mu || iota_* P) = infinity as soon as mu uses a lifted
production); witness S -> a<S> | b at (1/2,1/2), lifted by the block S -> ab, mu = (.9, .05, .05): KL(U_* mu || P) = 3.99 >
KL(iota_* P || mu) = 1.71.)

VII.30(e) (quoted): "max(Δ(μ), 0) ≤ KL((ex_ℬ)_* μ ‖ P) = Δ(μ) + H(μ | ex_ℬ) ≤ Δ(μ) + 𝔼_μ[ln #seg(ex_ℬ τ)] ≤ Δ(μ) +
ln(1 + |ℬ|)·𝔼_μ|ex_ℬ τ|", with `C(μ ‖ P) := 𝔼_μ[−ln P(ex_ℬ τ)]`, `Δ(μ) := C(μ ‖ P) − H(μ)` and `#seg(σ)` "at most
(1 + |ℬ|)^{|σ|}". The library reads these from the lift record (`lift_divergence_bounds`, `segmentation_count`); the
last test checks every one of its numbers against my enumeration of the lifted derivations (cross-reading, entropy,
expected base size, both outer bounds, the exact pushed-back divergence between them, and the segmentation counts
against my own count of the lifted derivations expanding to each base derivation).

For (a)-(d) the tests build every quantity from my oracles: the lifted pricing
mu is the library's (KEEP shares, and random GIVEN shares installed through the library); P is the library's base pricing
checked against my fixed point; the expand map U is my own (`test_g32_admissible_changes.U_map`); KL(iota_* P || mu) by
my visit-weighted formula (my linear solve for the visits) AND by direct enumeration of derivations; U_* mu(sigma) by
enumerating the derivations of the lift and expanding each; KL(P || U_* mu) by enumeration over the base derivations
(exact for acyclic skeletons, truncated at a captured mass of at least 1 - 1e-6 for the linear shapes). Checked on the
acyclic, right/left/middle linear and mutual linear shapes, random blocks (depth 1 and 2, one or two blocks), random
charges and shares; and the witness with its two numbers.
"""

import math

import l4changes as C
import l4oracle as L
import numpy as np
import oracle as O
import pytest
from test_g32_admissible_changes import U_map, lifted_keys

import scfg
from grammars import acyclic, left_linear, middle_linear, mutual_linear, right_linear
from scfg.derivation import Derivation
from scfg.structure import Block, Given, lift_divergence_bounds, segmentation_count

SHAPES = [acyclic, right_linear, left_linear, middle_linear, mutual_linear]


def thin_instance(make, seed):
    """A priced grammar with random costs and shares whose stay probabilities are modest (thin tails)."""
    for k in range(200):
        p = L.priced_random(make(), seed + 17 * k, spread=1.0)
        if O.rho(p.mean_matrix()) < 0.55:
            return p
    pytest.skip("no thin instance")


def lifted_tables(p, blocks, shares):
    """(P over base derivations up to the window N, mu over lifted derivations, U-images, and N)."""
    g = p.grammar
    c = p.lift(blocks) if shares is None else p.lift(blocks, shares=shares)
    lifted = lifted_keys(p, c, blocks if isinstance(blocks, list) else [blocks])
    u = U_map(g, lifted)
    return c, lifted, u


def captured_N(g, P, target=1 - 1e-6, nmax=40, cap=6000):
    pidx = L.pindex(g)
    mass, N = 0.0, 0
    for N in range(1, nmax + 1):
        if L.total_upto(g, N) > cap:
            N -= 1
            break
        mass = sum(L.prob(d, P, pidx) for d in L.derivations(g, N))
        if mass >= target:
            break
    return N, mass


@pytest.mark.parametrize("make", SHAPES, ids=lambda f: f.__name__)
@pytest.mark.parametrize("policy", ["keep", "given"])
def test_data_processing_bound_and_strictness(make, policy):
    ran = 0
    for seed in (1, 2, 3):
        p = thin_instance(make, seed)
        g = p.grammar
        P = p.probabilities.array
        pold = L.pindex(g)
        blocks = C.sample_blocks(p, 2, seed=seed, depth=1 + seed % 2)
        if not blocks:
            continue
        sh = None
        if policy == "given":
            base = p.lift(blocks).priced.grammar
            rng = np.random.default_rng(seed)
            # a thin lifted law: random shares with moderate spread
            for _ in range(100):
                m = O.random_shares(base, rng, 0.8)
                mu_try = base.price(charge=p.lift(blocks).priced.charge.array, shares=m)
                if O.rho(mu_try.mean_matrix()) < 0.6:
                    break
            sh = Given(m)
        c, lifted, u = lifted_tables(p, blocks, sh)
        r = c.priced
        gl = r.grammar
        mu = r.probabilities.array
        assert np.all(mu > 0)
        pl = L.pindex(gl)
        # --- right side in pricing form: visit-weighted row divergences on the lifted skeleton
        v = L.visits_from_start(g, P)
        right_form = 0.0
        t = c.correspondence
        for k, q in enumerate(gl.productions):
            old = dict(t)[(q.rule, q.index)]
            if old:
                o = pold[old[0]]
                right_form += v[g.rules.index(q.rule)] * P[o] * math.log(P[o] / mu[k])
        assert right_form > 0
        # --- by enumeration
        N, mass = captured_N(g, P)
        if mass < 1 - 1e-4:
            continue  # tail not captured at this seed
        base_ds = L.derivations(g, N)
        Pb = {d: L.prob(d, P, pold) for d in base_ds}
        lifted_ds = L.derivations(gl, N)
        U_mu = {}
        for d in lifted_ds:
            img = u(d)
            if L.size_of(img) <= N:
                U_mu[img] = U_mu.get(img, 0.0) + L.prob(d, mu, pl)
        # iota(sigma) = sigma with old keys (block-free): old keys are unchanged in the lift
        right_enum = sum(Pb[d] * math.log(Pb[d] / L.prob(d, mu, pl)) for d in base_ds)
        left_enum = sum(Pb[d] * math.log(Pb[d] / U_mu[d]) for d in base_ds)
        tol = 5e-4
        assert right_enum == pytest.approx(right_form, abs=tol), "pricing form = KL(iota_* P || mu)"
        assert left_enum <= right_enum + tol, "data processing: KL(P || U_* mu) <= KL(iota_* P || mu)"
        gap = sum(Pb[d] * math.log(U_mu[d] / L.prob(d, mu, pl)) for d in base_ds)
        assert gap == pytest.approx(right_enum - left_enum, abs=1e-9)
        assert gap > 0, "the inequality is strict for a nonempty set of blocks"
        # KL >= 0 on each side
        assert left_enum > -tol
        ran += 1
    if ran == 0:
        pytest.skip("no seed with a nonempty block set and its tail captured")


def test_witness_other_direction_is_unbounded():
    """VII.30(d): S -> a<S> | b at (1/2,1/2), lifted by the block S -> ab, mu = (.9, .05, .05):
    KL(U_* mu || P) in (3.99, 4) > KL(iota_* P || mu) in (1.71, 1.72) (VII.30(d)'s witness, PricedGrammars.Book.ChapterVII.witness_closedBlockGrammar_divergence_gt, summed to K = 400 with the
    tail bounded); KL(P || U_* mu) is below 1.71 (the proved direction)."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    p = g.price(charge=scfg.UnitCharge())
    blk = Block(("S", 0), {0: Block(("S", 1))})
    c0 = p.lift(blk)
    gl = c0.priced.grammar
    mu = np.array([0.9, 0.05, 0.05])
    m = O.read_off(gl, c0.priced.charge.array, mu)
    r = p.lift(blk, shares=Given(m)).priced
    assert r.probabilities.array == pytest.approx(mu, rel=1e-9)
    K = 400
    # base derivations a^k b: P = 2^-(k+1); U_* mu(a^k b) = .9^k .05 + .9^(k-1) .05 (k >= 1), .05 (k = 0); all in
    # log form so that K = 400 neither underflows nor loses the tail
    lPk = [-(k + 1) * math.log(2) for k in range(K)]
    lUmu = [math.log(0.05)] + [math.log(0.05) + (k - 1) * math.log(0.9) + math.log(1.9) for k in range(1, K)]
    lmu_iota = [k * math.log(0.9) + math.log(0.05) for k in range(K)]
    kl_umu_p = sum(math.exp(a) * (a - b) for a, b in zip(lUmu, lPk))
    kl_iota_mu = sum(math.exp(b) * (b - a) for a, b in zip(lmu_iota, lPk))
    kl_p_umu = sum(math.exp(b) * (b - a) for a, b in zip(lUmu, lPk))
    # the tail k >= K of KL(U_* mu || P): every term with k >= 3 is positive (so the partial sum is a lower bound) and
    # at most (.095/.9) .9^k (k+1) ln 2, whose sum over k >= K is x^K ((K+1)/(1-x) + x/(1-x)^2) times that constant
    x = 0.9
    tail = 0.095 / 0.9 * math.log(2) * x**K * ((K + 1) / (1 - x) + x / (1 - x) ** 2)
    assert tail < 1e-12
    # VII.30(d)'s witness (PricedGrammars.Book.ChapterVII.witness_closedBlockGrammar_divergence_gt): 399/100 < KL(U_* mu || P) < 4 and 171/100 < KL(iota_* P || mu) < 172/100
    assert kl_umu_p > 3.99 and kl_umu_p + tail < 4
    assert 1.71 < kl_iota_mu < 1.72
    assert kl_umu_p > kl_iota_mu
    assert kl_p_umu < kl_iota_mu
    # the same numbers from the library's lifted pricing through my own enumeration of its derivations
    pl = L.pindex(gl)
    lifted = lifted_keys(p, c0, [blk])
    u = U_map(g, lifted)
    got = {}
    for d in L.derivations(gl, 40):
        img = u(d)
        got[img] = got.get(img, 0.0) + L.prob(d, r.probabilities.array, pl)
    img1 = ("S", 1, ())
    assert got[img1] == pytest.approx(0.05, rel=1e-9)


def as_derivation(g, d):
    return Derivation(g.production(d[0], d[1]), tuple(as_derivation(g, c) for c in d[2]))


@pytest.mark.parametrize("make", SHAPES, ids=lambda f: f.__name__)
@pytest.mark.parametrize("policy", ["keep", "given"])
def test_vii30_e_the_other_direction_sandwiched(make, policy):
    """VII.30(e): the library's cross-reading, entropy, bracket Δ, expected base size and the two outer bounds equal my
    enumeration over the lifted derivations; the exact KL((ex_B)_* mu || P) lies between max(Δ, 0) and
    Δ + 𝔼_mu ln #seg <= Δ + ln(1 + |B|) 𝔼_mu |ex_B tau|; #seg(sigma) is my count and at most (1 + |B|)^|sigma|; the
    forward bound is KL(iota_* P || mu) by my enumeration (VII.30(b))."""
    ran = 0
    for seed in (1, 2, 3):
        p = thin_instance(make, seed)
        g = p.grammar
        P = p.probabilities.array
        pold = L.pindex(g)
        blocks = C.sample_blocks(p, 2, seed=seed, depth=1 + seed % 2)
        if not blocks:
            continue
        c = p.lift(blocks)
        if policy == "given":
            rng = np.random.default_rng(seed)
            for _ in range(100):
                m = O.random_shares(c.priced.grammar, rng, 0.8)
                if O.rho(c.priced.with_shares(m).mean_matrix()) < 0.6:
                    break
            c = p.lift(blocks, shares=Given(m))
        r = c.priced
        gl = r.grammar
        mu = r.probabilities.array
        pl = L.pindex(gl)
        lifted = lifted_keys(p, c, blocks)
        u = U_map(g, lifted)
        N, mass = captured_N(gl, mu, target=1 - 1e-7)
        if mass < 1 - 1e-5:
            continue
        lifted_ds = L.derivations(gl, N)
        cross = ent = size = seg_term = 0.0
        U_mu, fibre = {}, {}
        for d in lifted_ds:
            w = L.prob(d, mu, pl)
            img = u(d)
            cross += w * -math.log(L.prob(img, P, pold))
            ent += w * -math.log(w)
            size += w * L.size_of(img)
            U_mu[img] = U_mu.get(img, 0.0) + w
            fibre[img] = fibre.get(img, 0) + 1
        kl = sum(a * math.log(a / L.prob(sg, P, pold)) for sg, a in U_mu.items())
        for d in lifted_ds:
            seg_term += L.prob(d, mu, pl) * math.log(fibre[u(d)])
        got = lift_divergence_bounds(p, c)
        nb = len(lifted)
        assert got.blocks == nb
        tol = 2e-4
        assert got.cross == pytest.approx(cross, abs=tol)
        assert got.entropy == pytest.approx(ent, abs=tol)
        assert got.expected_base_size == pytest.approx(size, abs=tol)
        assert got.bracket == pytest.approx(cross - ent, abs=2 * tol)
        assert got.lower == pytest.approx(max(cross - ent, 0.0), abs=2 * tol)
        assert got.crude_upper == pytest.approx(cross - ent + math.log(1 + nb) * size, abs=5 * tol)
        assert got.lower <= kl + tol
        assert kl <= got.bracket + seg_term + tol
        assert got.bracket + seg_term <= got.crude_upper + tol
        # #seg: the library's count is my count of the lifted derivations expanding to sigma (complete for
        # |sigma| <= N: a lifted derivation is never larger than its expansion), and at most (1 + |B|)^|sigma|
        for sg, n in fibre.items():
            if L.size_of(sg) <= N:
                k = segmentation_count(c, as_derivation(g, sg))
                assert k == n
                assert k <= (1 + nb) ** L.size_of(sg)
        # VII.30(b): the forward bound is KL(iota_* P || mu)
        Nb, mb = captured_N(g, P)
        if mb > 1 - 1e-5:
            fwd = sum(L.prob(d, P, pold) * math.log(L.prob(d, P, pold) / L.prob(d, mu, pl)) for d in L.derivations(g, Nb))
            assert got.forward == pytest.approx(fwd, abs=5e-4)
        ran += 1
    if ran == 0:
        pytest.skip("no instance with its tail captured")


def test_vii30_e_witness_numbers():
    """VII.30(d)/(e) on the witness S -> a<S> | b, block S -> ab, mu = (.9, .05, .05): the exact KL((ex)_* mu || P),
    which PricedGrammars.Book.ChapterVII.witness_closedBlockGrammar_divergence_gt places in (3.99, 4), lies between the library's outer bounds."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    p0 = g.price(charge=scfg.UnitCharge())
    p = g.price(charge=scfg.UnitCharge(), shares=O.read_off(g, p0.charge.array, np.array([0.5, 0.5])))
    assert p.probabilities.array == pytest.approx([0.5, 0.5], rel=1e-9)
    blk = Block(("S", 0), {0: Block(("S", 1))})
    c0 = p.lift(blk)
    m = O.read_off(c0.priced.grammar, c0.priced.charge.array, np.array([0.9, 0.05, 0.05]))
    c = p.lift(blk, shares=Given(m))
    got = lift_divergence_bounds(p, c)
    assert got.forward == pytest.approx(1.71, abs=5e-3)
    K = 400
    lPk = [-(k + 1) * math.log(2) for k in range(K)]
    lUmu = [math.log(0.05)] + [math.log(0.05) + (k - 1) * math.log(0.9) + math.log(1.9) for k in range(1, K)]
    kl = sum(math.exp(a) * (a - b) for a, b in zip(lUmu, lPk))
    assert 3.99 < kl < 4
    assert got.lower <= kl <= got.crude_upper
