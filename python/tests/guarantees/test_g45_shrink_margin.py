"""G45 - share shrink toward equal shares has an a-priori safety margin.

Guarantee G45 (quoted):

    "Share shrink toward equal shares has the a-priori margin `1 − δ_ret(λ_sh/n_max)`, `δ_ret` read at `λ_sh/n_max`
    and the skeleton only, whatever the input shares came from: a charge-free margin
    `ρ ≤ (1 − (λ_sh/n_max)^{|V|})^{1/|V|}` (exponentially small in the rule count, and necessarily so: a chain
    witness has `ρ ≥ 1 − k(λ_sh/2)^{k/2}` on `k` rules) and a second margin reading the charge spread."

(VI.17: m' = (1 - lambda) m + lambda 1.)

Checked, on every shape of the battery, for lambda in {1, 0.5, 0.2, 0.05}, at random charges (1e-3..1e3) and input
share vectors from every source I can build - log-normal at spread 1 and 3, near-face vectors (one production per
rule takes all but 1e-4 of the row), in every one of up to 8 random assignments), equal shares, and a library
estimate from a tiny corpus:
  * the result is the shrunk share vector: shares exactly (1 - lambda) m + lambda, so every share >= lambda
    (strictly positive), a share vector, and it prices safely;
  * the charge-free margin: `shrink_margin(g, lambda)` equals 1 - (1 - t^{|V|})^{1/|V|} with t = lambda/n_max and the
    rule count |V| (my own formula); it does not read the charge or the input shares (the same number for every
    instance); and the spectral radius of every shrunk pricing (my own solver) is at most 1 minus it;
  * the charge-aware margin (c): Γ̄_{gamma,m'} <= B_{gamma, lambda 1} at every rule, with B the structural bound of
    I.D9 computed by me along EVERY finishing selection (a valid bound for each), hence
    rho <= 1 - γ_min / max_R B, γ_min the least charge;
  * the per-instance certificate (d): rho <= 1 - min_R d(R) / max_R Γ̄(R), d(R) the charge per node;
  * the method form `priced.shrink(lam)` equals `moves.shrink(priced, lam)`; lambda outside (0, 1] is refused;
  * (e) with a fixed lambda the plug-in estimate of a large corpus, shrunk, sits at (1 - lambda) m_true + lambda up to the
    estimator's error; with lambda_n -> 0 (here 1/sqrt(n)) the shrunk estimate stays consistent.
Witness kept honest: for a rule count of 4 and n_max = 3 the charge-free margin is of order 1e-4 at lambda = 0.5 - tiny,
as the guarantee says; "necessarily so" is the reset-chain witness of VI.17(b) (`PricedGrammars.Book.ChapterVI.witness_resetChain_le_spectralRadius_shrinkToward`), tested at k = 3, 4, 6.
Inputs: strictly positive share vectors, near-face vectors, and a library `Estimate` (closed where a production went
unseen). NARROWER than VI.17 (`PricedGrammars.Book.ChapterVI.shrinkToward_equalShares_pricesSafely/b` take every closed share vector and both arms): the cut arm (a cut pricing)
is not tested; the witness's closed input is not productive and is shrunk by my own formula.
"""

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg

LAMS = (1.0, 0.5, 0.2, 0.05)


def near_face(g, rng):
    """One production per rule takes all but ~1e-4 of the row."""
    w = np.full(len(g.productions), 1e-4)
    for ix in L.rows_of(g):
        w[rng.choice(ix)] = 1.0
    return O.normalise_shares(g, w)


def inputs(g, rng):
    yield O.random_shares(g, rng, 1.0)
    yield O.random_shares(g, rng, 3.0)
    yield np.ones(len(g.productions))
    for _ in range(8):
        yield near_face(g, rng)


@pytest.mark.parametrize("lam", LAMS)
def test_charge_free_margin_formula_and_independence(grammar, lam):
    g = grammar
    nmax, nV = int(g.n.max()), len(g.n)
    mg = scfg.moves.shrink_margin(g, lam)
    assert mg.margin == pytest.approx(L.delta_ret(lam / nmax, nV), rel=1e-9)
    assert mg.spectral_radius_bound == pytest.approx(1.0 - mg.margin, abs=1e-15)
    assert 0 < mg.margin <= 1.0
    assert mg.margin <= scfg.moves.shrink_margin(g, min(1.0, lam * 2)).margin + 1e-18  # monotone in lambda


@pytest.mark.parametrize("lam", LAMS)
@pytest.mark.parametrize("seed", range(2))
def test_shrunk_pricing_is_exact_and_within_every_margin(grammar, lam, seed):
    g = grammar
    rng = np.random.default_rng([seed, 31])
    gamma = O.random_charge(g, rng, 1e-3, 1e3)
    bound = 1.0 - scfg.moves.shrink_margin(g, lam).margin
    sels = list(L.finishing_selections(g))
    for m in inputs(g, rng):
        p = g.price(charge=gamma, shares=m)
        s = scfg.moves.shrink(p, lam)
        assert np.allclose(s.shares.array, (1 - lam) * m + lam, rtol=1e-12, atol=1e-14)
        assert np.all(s.shares.array >= lam - 1e-15)
        assert L.is_share_vector(g, s.shares.array)
        assert np.allclose(p.shrink(lam).shares.array, s.shares.array, rtol=1e-14)
        m2 = s.shares.array
        gbar = O.solve_fixed_point(g, gamma, m2)
        P, gbar_prod = O.output(g, gamma, m2, gbar)
        r = O.rho(O.mean_matrix(g, P))
        assert r < 1.0
        assert r <= bound + 1e-12, (r, bound)  # charge-free margin
        c = gamma.min()
        # charge-aware margin: Γ̄ <= B along every finishing selection, so rho <= 1 - γ_min / max B
        for sel in sels:
            B = L.structural_bound(g, gamma, np.full(len(gamma), lam), sel)
            assert np.all(gbar <= B * (1 + 1e-9)), (gbar, B)
            assert r <= 1.0 - c / B.max() + 1e-12
        d = np.bincount(g.prod_rule, P * gamma, minlength=len(g.n))
        assert r <= 1.0 - np.min(d) / gbar.max() + 1e-12  # per-instance certificate


def test_margin_is_a_function_of_the_skeleton_only(grammar):
    g = grammar
    vals = {scfg.moves.shrink_margin(g, 0.3).margin for _ in range(3)}
    assert len(vals) == 1


@pytest.mark.parametrize("n", [3, 40])
def test_estimate_from_a_tiny_corpus_shrinks_safely(grammar, n):
    """The input is the `Estimate` itself (its closed share vector on the full skeleton when productions went unseen:
    VI.17 holds for every closed share vector); the shrink pulls it into the open simplex, shares >= lambda, within
    the charge-free margin."""
    g = grammar
    inst = L.thin(g, seed=2)
    trees, _, _ = L.draw_corpus(g, inst.P, n, 5, inst.gamma)
    fit = scfg.estimate(g, trees, charge=inst.gamma)
    m_in = np.asarray(fit.shares.array, dtype=float)
    assert len(m_in) == len(g.productions) and np.all(m_in >= 0)
    for lam in LAMS:
        out = scfg.moves.shrink(fit, lam)  # an Estimate in, an Estimate out
        assert not out.masked
        s = out.priced
        assert len(s.shares.array) == len(g.productions)
        assert np.allclose(s.shares.array, (1 - lam) * m_in + lam, rtol=1e-12, atol=1e-12)
        assert L.own_rho_of_priced(s)[0] <= 1.0 - scfg.moves.shrink_margin(g, lam).margin + 1e-12


@pytest.mark.parametrize("k", [3, 4, 6])
@pytest.mark.parametrize("lam", [0.5, 0.2])
def test_reset_chain_witness_the_margin_is_necessarily_exponentially_small(k, lam):
    """VI.17(b) witness (`PricedGrammars.Book.ChapterVI.witness_resetChain_le_spectralRadius_shrinkToward`): the reset chain R_i -> <R_1> | <R_{i+1}> (i < k), R_k -> <R_1> | e at the
    unit charge; the closed input (2, 0) (all on the reset) shrinks to (2 - lambda, lambda), whose spectral radius (my
    own solver) is at least 1 - k (lambda/2)^{k/2}; the library's charge-free margin is at most k (lambda/2)^{k/2} and
    the radius stays within it. The closed input itself is not productive, so it is built by hand (no `Estimate`)."""
    lines = [f'R{i} -> R1 | R{i + 1}' for i in range(1, k)] + [f'R{k} -> R1 | "e"']
    g = scfg.Grammar.from_text("\n".join(lines))
    assert g.rules[0] == "R1" and int(g.n.max()) == 2
    closed = np.tile([2.0, 0.0], k)
    shrunk = (1 - lam) * closed + lam
    q = g.price(charge=np.ones(2 * k), shares=shrunk)
    rho, _ = L.own_rho_of_priced(q)
    bound = k * (lam / 2) ** (k / 2)
    assert rho >= 1 - bound - 1e-12, (rho, 1 - bound)
    margin = scfg.moves.shrink_margin(g, lam).margin
    assert margin <= bound
    assert rho <= 1 - margin + 1e-12


@pytest.mark.parametrize("bad", [0.0, -0.2, 1.0001, float("nan")])
def test_lambda_outside_the_unit_interval_is_refused(bad):
    g = scfg.Grammar.from_text('S -> S S | "a"')
    with pytest.raises(scfg.InvalidArgument):
        g.price().shrink(bad)
    with pytest.raises(scfg.InvalidArgument):
        scfg.moves.shrink_margin(g, bad)



def test_shrunk_estimates_are_consistent_for_vanishing_lambda_and_converge_to_the_shrunk_truth():
    g = scfg.Grammar.from_text('S -> "(" S ")" S | "x" | "y"')
    inst = L.thin(g, seed=3, spread=0.5, rho_max=0.6)
    n = 20000
    trees, _, _ = L.draw_corpus(g, inst.P, n, 4, inst.gamma)
    fit = scfg.estimate(g, trees, charge=inst.gamma)
    err = np.max(np.abs(fit.shares.array - inst.m))
    for lam in (0.5, 0.2):  # fixed lambda: the limit is (1 - lambda) m_true + lambda
        s = scfg.moves.shrink(fit.priced, lam)
        lim = (1 - lam) * inst.m + lam
        assert np.max(np.abs(s.shares.array - lim)) <= (1 - lam) * err + 1e-12
    lam_n = 1.0 / np.sqrt(n)  # lambda_n -> 0: consistent
    s = scfg.moves.shrink(fit.priced, lam_n)
    assert np.max(np.abs(s.shares.array - inst.m)) <= err + lam_n * np.max(np.abs(1 - inst.m)) + 1e-12
    assert err < 0.1


# ------------------------------------------------------------------------------- `moves.shrink_bound` (VI.17(c))
def _own_depth(g):
    """The productive depth of every rule (stage of the gate, I.2) by my own fixed-point pass."""
    nR = len(g.n)
    depth = np.full(nR, 0)
    for stage in range(1, nR + 2):
        for p in range(len(g.productions)):
            r = g.prod_rule[p]
            refs = np.flatnonzero(g.C[p] > 0)
            if depth[r] == 0 and all(0 < depth[s] < stage for s in refs):
                depth[r] = stage
    return depth


@pytest.mark.parametrize("lam", LAMS)
def test_charge_aware_margin_reported_by_shrink_bound(grammar, lam):
    """VI.17(c) through `moves.shrink_bound(g, lam, None, gamma)`: its per-rule bound is my structural bound along
    one finishing selection; every shrunk pricing (my own solver) has Γ̄ <= that bound and rho <= its
    `spectral_radius_bound = 1 - γ_min/max bnd`; the spread form `(γ_min/γ_max)/max bnd_𝟙` is below the margin; the
    explicit bound is my `(n_max/λ) Σ_{j<depth_max} (b_max n_max/λ)^j` and is above `max bnd_𝟙`; grounded skeletons
    have `max bnd_𝟙 <= n_max/λ`."""
    g = grammar
    rng = np.random.default_rng([7, 45])
    gamma = O.random_charge(g, rng, 1e-2, 1e2)
    out = scfg.moves.shrink_bound(g, lam, None, gamma)
    B = out.bound.array
    sels = list(L.finishing_selections(g))
    assert any(np.allclose(B, L.structural_bound(g, gamma, np.full(len(gamma), lam), sel), rtol=1e-9) for sel in sels)
    assert out.margin == pytest.approx(gamma.min() / B.max(), rel=1e-12)
    nmax, bmax = float(g.n.max()), float(g.C.sum(axis=1).max())
    explicit = (nmax / lam) * sum((bmax * nmax / lam) ** j for j in range(int(_own_depth(g).max())))
    assert out.explicit_bound == pytest.approx(explicit, rel=1e-12)
    assert out.unit_bound <= explicit * (1 + 1e-12)
    assert out.spread_margin <= out.margin * (1 + 1e-12)
    grounded = all(any(g.C[p].sum() == 0 for p in ix) for ix in L.rows_of(g))
    assert (out.grounded_bound is not None) == grounded
    if grounded:
        assert out.unit_bound <= nmax / lam * (1 + 1e-12)
    for m in list(inputs(g, rng))[:5]:
        m2 = (1 - lam) * m + lam
        gbar = O.solve_fixed_point(g, gamma, m2)
        P, _ = O.output(g, gamma, m2, gbar)
        assert np.all(gbar <= B * (1 + 1e-9))
        assert O.rho(O.mean_matrix(g, P)) <= out.spectral_radius_bound + 1e-12
