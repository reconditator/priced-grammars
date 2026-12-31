"""G6 — the charge ceiling.

Guarantee G6 (quoted):

    "Charge ceiling: at every fixed share vector, over all positive charges, the spectral radius of the pricing of a
    productive skeleton is bounded by a constant of the skeleton and the shares strictly below one. Charges alone
    cannot approach criticality."

(Chapter 2, I.19: (a) at equal shares rho(M) <= kappa(G) <= rho_sel(G) < 1; (b) at every FIXED share vector
the same; (c) NOT uniform in the shares when G has a cyclic component: shares tending to the production
counts push rho to one.)

"Over all positive charges" is a supremum over an uncountable set; it is checked by SEARCH on every shape of
the battery, never proved: (1) 300 log-uniform random charges at ratios 1e-3..1e3 and at 1e-9..1e9; (2) the
2^k corner charges (each production at 1e-9 or 1e9), all of them up to 12 productions, 1024 random ones beyond; (3) a seeded random
hill-climb in log-charge space that actively maximises rho. The best rho found per skeleton must stay below
`CEILING_MARGIN` away from one (the claim is a constant strictly below one; III.15(b) gives one at
equal shares, `(1 − n_max^{−|V|})^{1/|V|}`, `n_max` the largest number of productions of a rule; the
margin 1e-3 is the test's own, wide enough that the real supremum, which the printed maxima show is
far smaller for every battery shape, passes while an approach to criticality would not), and widening the
search range from 1e±3 to 1e±9 must not move the best rho towards one (it may not rise by more than 0.02).
The oracle's rho is used; the library's spectral radius is compared at the maximiser.

The contrast with I.19(c) is a test too: at fixed charge the shares CAN push rho towards one on a cyclic
skeleton.
"""

import itertools

import numpy as np
import oracle as O
import pytest

import scfg
from grammars import branching, chain, mutual_linear, right_linear

CEILING_MARGIN = 1e-3


def rho_equal(g, logg):
    gamma = np.exp(logg)
    m = np.ones(len(g.productions))
    gbar = O.solve_fixed_point(g, gamma, m)
    P, _ = O.output(g, gamma, m, gbar)
    return O.rho(O.mean_matrix(g, P))


def search_max(g, rng, span, n_random=300, n_climb=6, steps=150):
    """Best rho over: random log-uniform charges, corners, and hill-climbs. Returns (best_rho, best_logg)."""
    nP = len(g.productions)
    best, arg = -1.0, None

    def consider(lg):
        nonlocal best, arg
        r = rho_equal(g, lg)
        if r > best:
            best, arg = r, lg.copy()
        return r

    for _ in range(n_random):
        consider(rng.uniform(-span, span, nP))
    corners = list(itertools.product((-span, span), repeat=nP)) if nP <= 12 else None
    if corners is None:
        corners = [tuple(rng.choice((-span, span), nP)) for _ in range(2 ** 10)]
    for c in corners:
        consider(np.array(c, dtype=float))
    for _ in range(n_climb):
        lg = arg.copy() if rng.random() < 0.5 else rng.uniform(-span, span, nP)
        cur = rho_equal(g, lg)
        step = span / 4
        for _ in range(steps):
            cand = np.clip(lg + rng.normal(0, step, nP), -span, span)
            r = consider(cand)
            if r > cur:
                lg, cur = cand, r
            else:
                step = max(step * 0.97, 1e-3)
    return best, arg


@pytest.fixture(scope="module")
def ceilings():
    return {}


def test_charges_alone_cannot_approach_criticality(grammar, ceilings):
    g = grammar
    rng = np.random.default_rng(66)
    narrow, _ = search_max(g, rng, np.log(1e3), n_random=150, n_climb=3, steps=80)
    wide, arg = search_max(g, rng, np.log(1e9), n_random=150, n_climb=4, steps=100)
    ceilings[g.to_text()] = (narrow, wide)
    print(f"\n[G6] sup rho found: ratios 1e3 -> {narrow:.6f}, ratios 1e9 -> {wide:.6f}")
    assert narrow < 1 - CEILING_MARGIN
    assert wide < 1 - CEILING_MARGIN
    assert wide <= narrow + 0.02          # widening the range does not move rho towards one
    # the library agrees with the oracle at the worst charge found
    p = g.price(charge=np.exp(arg))
    assert p.spectral_radius() == pytest.approx(rho_equal(g, arg), abs=1e-8)
    assert p.spectral_radius() < 1 - CEILING_MARGIN


def test_equal_shares_ceiling_at_library_level_random_extremes(grammar):
    """The same claim through the library alone, at 200 random extreme charges."""
    g = grammar
    rng = np.random.default_rng(67)
    worst = 0.0
    for _ in range(200):
        gamma = np.exp(rng.uniform(-np.log(1e8), np.log(1e8), len(g.productions)))
        worst = max(worst, g.price(charge=gamma).spectral_radius())
    assert worst < 1 - CEILING_MARGIN


def test_pricing_reads_only_the_skeleton_sanity_check():
    """A sanity check, not I.19(d): two grammars with the same skeleton (same references, same production counts) and
    different tokens/costs price identically at one explicit charge vector, so rho agrees. I.19(d) (`PricedGrammars.Book.ChapterI.ceiling_reads`: the
    selection bound rho_sel and the ceiling constant kappa are invariant under a multiplicity-preserving production
    bijection) reads constants the library does not expose; the bijection is exercised in the next test."""
    a = scfg.Grammar.from_text('S -> S S | "a"')
    b = scfg.Grammar.from_text('S -> S "q" S [cost=9] | "zz"')
    gamma = np.array([0.37, 12.0])
    assert a.price(charge=gamma).spectral_radius() == pytest.approx(b.price(charge=gamma).spectral_radius(), abs=1e-12)


def test_equal_share_radius_is_invariant_under_a_production_bijection():
    """I.19(d)'s setting at the level the library exposes: two skeletons related by a multiplicity-preserving bijection
    of the productions of each rule (productions listed in another order, rules renamed) give the same equal-share
    radius at every charge carried through the bijection (40 random charges, ratios 1e-6..1e6), hence the same
    supremum over charges. kappa and rho_sel themselves are not exposed and are not compared."""
    a = scfg.Grammar.from_text('S -> A B | "a" | S A\nA -> A A | "b" | B\nB -> "c" | A S | "d"')
    b = scfg.Grammar.from_text('X -> X Y | Y Z | "a"\nZ -> "d" | Y X | "c"\nY -> Z | Y Y | "b"')
    # production p of `a` -> its image in `b`, matched by the (rule, references) multiset under S->X, A->Y, B->Z
    perm = [1, 2, 0, 7, 8, 6, 5, 4, 3]
    pa, pb = a.productions, b.productions
    ren = {"S": "X", "A": "Y", "B": "Z"}
    for i, j in enumerate(perm):
        assert ren[pa[i].rule] == pb[j].rule and sorted(ren[r] for r in pa[i].refs) == sorted(pb[j].refs)
    rng = np.random.default_rng(19)
    for _ in range(40):
        ga = np.exp(rng.uniform(-np.log(1e6), np.log(1e6), len(pa)))
        gb = np.empty_like(ga)
        gb[perm] = ga
        assert a.price(charge=ga).spectral_radius() == pytest.approx(b.price(charge=gb).spectral_radius(), rel=1e-9,
                                                                     abs=1e-13)


def test_branching_witness_ceiling_is_one_half():
    """S -> S S | a at equal shares. With t = gamma1/gamma2 the pricing gives P(SS) = Γ̄ / (2 (gamma1 + 2Γ̄)),
    so rho = 2P = Γ̄/(gamma1 + 2Γ̄) < 1/2 for every t > 0 (my own derivation), approached as t -> 0. The
    supremum over charges is therefore exactly 1/2, strictly below one: checked against the library."""
    g = branching()
    best = 0.0
    for t in np.logspace(-12, 12, 49):
        for scale in (1e-3, 1.0, 1e3):
            r = g.price(charge=np.array([t, 1.0]) * scale).spectral_radius()
            assert r < 0.5 + 1e-12
            best = max(best, r)
    assert best == pytest.approx(0.5, abs=1e-6)       # attained in the limit gamma1/gamma2 -> 0


# ----------------------------------------------------------------- contrast: shares are not bounded
@pytest.mark.parametrize("make", [right_linear, branching, mutual_linear, chain])
def test_shares_can_approach_criticality_where_charges_cannot(make):
    """Evidence beside I.19(c). I.19(c) (`PricedGrammars.Book.ChapterI.exists_isShareVector_one_sub_lt_selectionBound`) states that on a skeleton with a
    cyclic component the selection bound `ρ_sel(G, m)` is not bounded away from one uniformly in the share vector;
    that the pricing's own radius then tends to one is the book's pointer forward, not stated there. Checked here as
    evidence of that pointer: at a FIXED charge, shares tending to the production counts (all mass on the
    productions of a cycle) drive rho up towards one, though rho stays < 1."""
    g = make()
    gamma = np.ones(len(g.productions))
    stay = g.stays
    rhos = []
    for eps in (1e-1, 1e-2, 1e-3, 1e-4):
        w = np.where(stay, 1.0, eps)                     # exits starved to eps in every rule that has a stay
        for r in range(len(g.n)):
            idx = np.flatnonzero(g.prod_rule == r)
            if not stay[idx].any():
                w[idx] = 1.0                             # a rule with no stay keeps equal shares
        m = O.normalise_shares(g, w)
        rhos.append(g.price(charge=gamma, shares=m).spectral_radius())
    assert all(r < 1.0 for r in rhos)
    assert rhos == sorted(rhos) and rhos[-1] > 0.99      # increasing towards one
    equal = g.price(charge=gamma).spectral_radius()
    assert rhos[-1] > equal                              # strictly worse than rho at the unit charge and equal shares
