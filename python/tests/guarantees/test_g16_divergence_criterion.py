"""G16 -- the pricing-coordinate divergence criterion.

Guarantee G16 (quoted):

    "Pricing-coordinate divergence criterion: with `M_β(R,S) = Σ_p P(p|R)^β c_p(S)`, a component radius `ρ(M_β|C) ≥
    1` forces the discovery exponent to be at least `β`; on the path class it equals the largest such order, and at a
    branching component of radius one it is strictly above `β`."

Chapter 4: II.23 (a) rho(M_beta|C) >= 1 => Y_{beta'}(s) = inf for every beta' <= beta, so beta* >= beta; (b) M_beta <= M
entrywise for beta >= 1; (c) beta -> rho(M_beta|C) is continuous and strictly decreasing on [0,1], from rho(M_0|C) >= 1
to rho(M|C) < 1, so beta_C = the unique beta with rho = 1 exists and beta* >= max_C beta_C; (d) sharp on the linear grammars
(beta* = max_C beta_C, II.26(a)); strict off it (W-II.23: A -> A A | eps, beta_A = ln 2/ln(1/p) = 0.419 < beta* = 0.742).

Oracles (independent): my own `M_beta` from my pricing output (`moracle.powered_matrix`), my own condensation
(`oracle.components`), my own bisection for beta_C, my own divergence test for the powered system
(`moracle.powered_sums_iter`: from zero, diverges iff Y = inf). The library's `divergence_criterion(p, start)` returns
`orders[C] = beta_C` keyed by the component's rule names and `bound = max_C beta_C`.

Checked on every battery shape at random positive charges and share vectors (seeded). "Forces the exponent to be at
least beta" is a universal clause: checked at the betas on both sides of every beta_C and with the library's own
exponent, on many instances. Not testable: the unbuilt mask case (II.D14) is not part of this guarantee.
"""

import itertools
import math

import moracle as X
import numpy as np
import oracle as O
import pytest

from scfg import measure

SEEDS = range(4)


def _key(g, comp):
    return tuple(g.rules[i] for i in comp)


@pytest.mark.parametrize("seed", SEEDS)
def test_orders_are_the_radius_crossing_of_every_reachable_cyclic_component(grammar, seed):
    """II.23(c): beta_C is the unique beta in [0,1] with rho(M_beta|C) = 1; keys are the components' rule names."""
    g = grammar
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    crit = measure.divergence_criterion(p)
    comps = X.cyclic_components(g)
    assert len(crit.orders) == len(comps)
    for c, _ in comps:
        key = next(k for k in crit.orders if set(k) == {g.rules[i] for i in c})
        assert crit.orders[key] == pytest.approx(X.beta_C(g, I.P, c), abs=1e-9)
        assert 0.0 <= crit.orders[key] <= 1.0
    want = max((X.beta_C(g, I.P, c) for c, _ in comps), default=0.0)
    assert crit.bound == pytest.approx(want, abs=1e-9)


@pytest.mark.parametrize("seed", SEEDS)
def test_radius_is_strictly_decreasing_continuous_from_at_least_one_to_below_one(grammar, seed):
    """II.23(b), (c): rho(M_0|C) >= 1 > rho(M|C) = rho(M_1|C); strictly decreasing on [0,1]; M_beta <= M for beta >= 1."""
    g = grammar
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    for b in (1.0, 1.5, 3.0):
        assert np.all(measure.powered_matrix(p, b) <= I.M + 1e-12)
    assert np.max(np.abs(measure.powered_matrix(p, 1.0) - I.M)) < 1e-10
    assert np.max(np.abs(measure.powered_matrix(p, 0.37) - X.powered_matrix(g, I.P, 0.37))) < 1e-9
    for c, _ in X.cyclic_components(g):
        rs = [X.component_rho(X.powered_matrix(g, I.P, b), c) for b in np.linspace(0, 1, 21)]
        assert rs[0] >= 1 - 1e-12 and rs[-1] < 1
        assert all(a > b for a, b in itertools.pairwise(rs))


@pytest.mark.parametrize("seed", SEEDS)
def test_radius_at_least_one_forces_the_exponent_up(grammar, seed):
    """II.23(a) and G16: beta* >= beta_C for every reachable cyclic component, beta* >= bound; and for every beta' < beta_C
    the powered sum Y_beta' diverges (my iteration from zero; margin 0.03 off the crossing)."""
    g = grammar
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    gs = measure.discovery_exponent(p)
    crit = measure.divergence_criterion(p)
    assert gs >= crit.bound - 1e-9
    for key, bc in crit.orders.items():
        assert gs >= bc - 1e-9
        if bc > 0.05:
            c = sorted(g.rule_index(r) for r in key)
            _, status = X.powered_sums_iter(g, I.P, bc - 0.03, maxit=300000, cap=1e9, start=c[0])
            assert status == "diverges", (key, bc, status)
            # and a radius >= 1 at beta (just below beta_C) is what the criterion reads
            assert X.component_rho(X.powered_matrix(g, I.P, bc - 0.03), c) > 1


def test_acyclic_reach_has_no_component_and_bound_zero():
    import grammars as G
    p = G.acyclic().price()
    crit = measure.divergence_criterion(p)
    assert dict(crit.orders) == {} and crit.bound == 0.0


@pytest.mark.parametrize("name", ["right_linear", "left_linear", "middle_linear", "mutual_linear", "unit_chain"])
@pytest.mark.parametrize("seed", SEEDS)
def test_sharp_on_the_linear_grammar(name, seed):
    """II.23(d), II.26(a): on the linear grammars beta* = max_C beta_C (and for rigid components both are 0)."""
    import grammars as G
    g = getattr(G, name)()
    assert X.is_linear_grammar(g)
    I = X.make(g, seed, rho_max=0.9)
    p = I.priced()
    assert measure.discovery_exponent(p) == pytest.approx(measure.divergence_criterion(p).bound, abs=1e-9)


def test_W_II23_strict_off_the_linear_grammar():
    """II.23(d), W-II.23: A -> A A | eps at the unit charge: p = (3-sqrt5)/4, beta_A = ln 2/ln(1/p) ~ 0.419, while
    beta* = ln 4/ln(1/(p(1-p))) ~ 0.742 > beta_A: the criterion is a bound, strict here
    (`PricedGrammars.Book.ChapterII.witness_treeSkeleton_componentOrder_lt_discoveryExponent`, which also states the library's pricing there: Γ̄ = (1 + sqrt 5)/2
    and the stay output (3 − sqrt 5)/4)."""
    import grammars as G
    p = G.epsilon().price()
    q = (3 - math.sqrt(5)) / 4
    assert p.shares.array == pytest.approx([1.0, 1.0], rel=1e-15)                  # equal shares, the unit charge
    assert p.charge.array == pytest.approx([1.0, 1.0], rel=1e-15)
    assert p.solved_charge.array[0] == pytest.approx((1 + math.sqrt(5)) / 2, rel=1e-12)
    stay = [k for k, pr in enumerate(p.grammar.productions) if len(pr.body) == 2]
    assert len(stay) == 1
    assert p.probabilities.array[stay[0]] == pytest.approx(q, rel=1e-12)
    crit = measure.divergence_criterion(p)
    assert crit.bound == pytest.approx(math.log(2) / math.log(1 / q), abs=1e-9)
    assert crit.bound == pytest.approx(0.419, abs=5e-4)
    assert measure.discovery_exponent(p) == pytest.approx(math.log(4) / math.log(1 / (q * (1 - q))), abs=1e-9)
    assert measure.discovery_exponent(p) > crit.bound + 0.3
    # sample-wise: rho(M_beta) = 2 q^beta crosses one at beta_A
    assert 2 * q ** crit.bound == pytest.approx(1.0, abs=1e-9)


@pytest.mark.parametrize("name", ["branching", "ternary", "wide", "epsilon", "mutual", "chain", "tangled", "parallel"])
def test_criterion_is_strict_on_every_branching_component(name):
    """II.23(d) (`PricedGrammars.Book.ChapterII.lt_discoveryExponent_of_isBranchingComponent`): beta_C < beta* STRICTLY at every branching component C reachable from the start;
    and beta* >= max_C beta_C overall (II.23(c)). Checked on 6 instances each, strictness with a margin of 1e-6 (my own
    component kinds, `oracle.components`)."""
    import grammars as G
    g = getattr(G, name)()
    branching = [_key(g, c) for c, kind in O.components(g) if kind == "branching"]
    assert branching
    for seed in range(6):
        I = X.make(g, seed, rho_max=0.95)
        p = I.priced()
        gs = measure.discovery_exponent(p)
        crit = measure.divergence_criterion(p)
        assert gs >= crit.bound - 1e-9
        assert 0.0 < crit.bound < 1.0
        for key in branching:
            assert crit.orders[key] < gs - 1e-6, (key, crit.orders[key], gs)
