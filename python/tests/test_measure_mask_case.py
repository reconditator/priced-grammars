"""The mask case of two pricings on one skeleton (II.D14): the divergence (II.28) and the geometric mixture
(II.39) with the first pricing the pricing of an admissible mask of the second's skeleton.

Oracles: the derivations of the mask's restriction enumerated with their probabilities (`enumerate_law`),
each read on the full skeleton by its productions' bodies to get `Q(τ)`; the two-law sums by my own
iteration from zero on the FULL skeleton with zeros on the masked productions; the `Q`-mass of the
derivations the mask removes by enumerating the full grammar.
"""

import math

import numpy as np
import pytest
from measure_oracle import enumerate_law, light_shares

import scfg
from scfg import measure

CASES = [
    ('S -> S S | "a" | "b"', [("S", 2)]),
    ('S -> A B | "c"\nA -> "a1" | "a2" | A "x"\nB -> "b1" | "b2" | B B', [("A", 1), ("B", 2)]),
    ('E -> E "+" T | T\nT -> "(" E ")" | "x" | "y"', [("T", 2)]),
    ('S -> A | "c" | S "s"\nA -> A "x" | "a"', [("S", 0)]),          # prunes A
]


def setup(text, masked, seed=0):
    """The full grammar, a mask pricing of it (light shares, so enumeration carries nearly all its mass)
    and a strictly positive second pricing at another charge and perturbed light shares."""
    g = scfg.Grammar.from_text(text)
    rng = np.random.default_rng(seed)
    p = g.price(charge=rng.uniform(0.5, 3.0, len(g.productions)), shares=light_shares(g, 0.05))
    m = p.mask(masked).priced
    s = light_shares(g, 0.05) * rng.uniform(0.5, 2.0, len(g.productions))
    s = s * g.n[g.prod_rule] / np.bincount(g.prod_rule, s)[g.prod_rule]
    q = g.price(charge=rng.uniform(0.5, 3.0, len(g.productions)), shares=s)
    return g, m, q


def body_key(x):
    return (x.rule, x.body)


def full_P(g, m):
    """The mask pricing read on the full skeleton, zeros on the masked productions (by bodies)."""
    by = {body_key(x): m.probabilities[x.key] for x in m.grammar.productions}
    return np.array([by.get(body_key(x), 0.0) for x in g.productions])


def q_of(g, q, d):
    by = {body_key(x): q.probabilities[x.key] for x in g.productions}
    return math.prod(by[body_key(node.production)] for node in d.nodes())


def own_two_law(g, w, iters=4000):
    Z = np.zeros(len(g.rules))
    for _ in range(iters):
        Z = np.bincount(g.prod_rule, w * np.prod(Z[None, :] ** g.C, axis=1), minlength=len(g.rules))
    return Z


@pytest.mark.parametrize("text,masked", CASES)
def test_divergence_by_enumeration(text, masked):
    g, m, q = setup(text, masked)
    law = enumerate_law(m, max_size=13)
    tail = 1 - sum(pr for _, pr in law)
    assert tail < 1e-3
    kl = sum(pr * math.log(pr / q_of(g, q, d)) for d, pr in law)
    got = measure.divergence(m, q)
    assert math.isfinite(got) and got >= 0
    assert got == pytest.approx(kl, abs=50 * tail + 1e-12)
    assert m.divergence(q) == got
    # the pointwise reading: the surprisal shift of each drawn derivation
    for d, pr in law[:200]:
        assert measure.surprisal_shift(m, q, d) == pytest.approx(math.log(pr / q_of(g, q, d)), abs=1e-10)


@pytest.mark.parametrize("text,masked", CASES)
def test_row_divergence_and_visits_on_the_full_skeleton(text, masked):
    g, m, q = setup(text, masked)
    P, Q = full_P(g, m), q.probabilities.array
    used = P > 0
    rows = measure.row_divergence(m, q)
    own = np.bincount(g.prod_rule, np.where(used, P * np.log(np.where(used, P, 1) / Q), 0.0), minlength=len(g.rules))
    for j, r in enumerate(g.rules):
        if r in m.grammar.rule_positions:
            assert rows[r] == pytest.approx(own[j], abs=1e-12)
        else:
            assert math.isnan(rows[r])                      # pruned: P has no row there
    M = np.zeros((len(g.rules),) * 2)
    for k, x in enumerate(g.productions):
        M[g.prod_rule[k]] += P[k] * g.C[k]
    v = np.linalg.solve((np.eye(len(g.rules)) - M).T, np.eye(len(g.rules))[g.start_index])
    keep = ~np.isnan(rows.array)
    assert measure.divergence(m, q) == pytest.approx(float(v[keep] @ rows.array[keep]), rel=1e-10, abs=1e-14)


@pytest.mark.parametrize("text,masked", CASES)
def test_two_law_sums_and_the_mass_the_mask_removes(text, masked):
    g, m, q = setup(text, masked)
    P, Q = full_P(g, m), q.probabilities.array
    for alpha in (0.0, 0.3, 0.7, 1.0):
        w = np.where(P > 0, P**alpha * Q ** (1 - alpha), 0.0)
        Z = measure.two_law_powered_sums(m, q, alpha)
        assert np.allclose(Z.array, own_two_law(g, w), rtol=1e-8, atol=1e-12)
        assert np.all(Z.array <= 1 + 1e-12)
    # Z_0(s) = Q-mass of the derivations P reaches = 1 - Q-mass of the derivations using a masked production
    gone = {body_key(x) for x in g.productions} - {body_key(x) for x in m.grammar.productions}
    law = enumerate_law(q, max_size=13)
    tail = 1 - sum(pr for _, pr in law)
    removed = sum(pr for d, pr in law if any(body_key(n.production) in gone for n in d.nodes()))
    Z0 = measure.two_law_powered_sums(m, q, 0.0)[g.start]
    assert Z0 < 1 and pytest.approx(1 - removed, abs=2 * tail + 1e-12) == Z0
    assert measure.renyi_divergence(m, q, 0.0) == pytest.approx(-math.log(Z0), rel=1e-10)


def test_the_reverse_direction_is_infinite_where_the_mask_has_zeros():
    text, masked = CASES[1]
    g, m, q = setup(text, masked)
    assert measure.divergence(q, m) == math.inf
    rows = measure.row_divergence(q, m)
    assert rows["A"] == math.inf and rows["B"] == math.inf and math.isfinite(rows["S"])
    # a start below the mask: q's own rows there agree in support -- finite, and equal to the forward
    # reading at the restriction's rows
    g2 = scfg.Grammar.from_text('S -> A B | "c"\nA -> "a1" | A "x"\nB -> "b1" | "b2" | B B')
    p2 = g2.price()
    m2 = p2.mask([("S", 1)]).priced
    q2 = g2.price(charge=scfg.UnitCharge())
    d = measure.divergence(q2, m2, start="B")
    assert math.isfinite(d) and d >= 0
    law = enumerate_law(q2, rule="B", max_size=11)
    def p_of(t):
        return math.prod(m2.probabilities[n.production.key] for n in t.nodes())
    assert d == pytest.approx(sum(pr * math.log(pr / p_of(t)) for t, pr in law), abs=1e-4)
    # nothing else is stated with a mask pricing second
    for call in (lambda: measure.two_law_powered_sums(q, m, 0.5), lambda: scfg.geometric_mix(q, m, 0.5),
                 lambda: measure.divergence_order(q, m)):
        with pytest.raises(scfg.InvalidArgument):
            call()


def test_a_pruned_start_is_refused_and_a_mask_of_a_mask_is_recognised():
    g, m, q = setup(*CASES[3])
    with pytest.raises(scfg.InvalidArgument):
        measure.divergence(m, q, start="A")
    assert measure.two_law_powered_sums(m, q, 0.5)["A"] == 0.0
    g1 = scfg.Grammar.from_text(CASES[1][0])
    p = g1.price()
    mm = p.mask([("A", 1)]).priced.mask([("B", 1)]).priced
    once = p.mask([("A", 1), ("B", 1)]).priced
    q1 = g1.price(charge=scfg.UnitCharge())
    assert measure.divergence(mm, q1) == pytest.approx(measure.divergence(once, q1), rel=1e-12)


def test_ambiguous_bodies_are_refused():
    g = scfg.Grammar.from_text('S -> "a" | "a" | S S')
    p = g.price()
    with pytest.raises(scfg.InvalidArgument, match="ambiguous"):
        measure.divergence(p.mask([("S", 1)]).priced, p)


@pytest.mark.parametrize("text,masked", CASES)
@pytest.mark.parametrize("alpha", [0.25, 0.6, 1.0])
def test_geometric_mix_with_a_mask_pricing_first(text, masked, alpha):
    """II.39 mask clause: the mixture lives on the restriction at m's charge, its rows strictly positive and
    proper there, installed as chart shares; every enumerated derivation has P^α Q^{1−α} / Z^{(α)}(s)."""
    g, m, q = setup(text, masked)
    mix = scfg.geometric_mix(m, q, alpha)
    assert mix.grammar is m.grammar or mix.grammar.rules == m.grammar.rules
    assert np.allclose(mix.charge.array, m.charge.array)
    R = mix.probabilities.array
    assert np.all(R > 0)
    assert np.allclose(np.bincount(mix.grammar.prod_rule, R), 1.0)
    assert mix.spectral_radius() < 1
    # installed as shares: re-pricing the restriction at those shares and that charge gives the same rows
    again = m.grammar.price(charge=mix.charge.array, shares=mix.shares.array)
    assert np.allclose(again.probabilities.array, R, rtol=1e-9)
    P, Q = full_P(g, m), q.probabilities.array
    Zs = own_two_law(g, np.where(P > 0, P**alpha * Q ** (1 - alpha), 0.0))[g.start_index]
    law = enumerate_law(m, max_size=11)
    for d, pr in law[:300]:
        want = pr**alpha * q_of(g, q, d) ** (1 - alpha) / Zs
        got = math.prod(mix.probabilities[n.production.key] for n in d.nodes())
        assert got == pytest.approx(want, rel=1e-8)
    if alpha == 1.0:
        assert np.allclose(R, m.probabilities.array, rtol=1e-9)


def test_geometric_mix_with_a_mask_pricing_refuses_alpha_zero():
    g, m, q = setup(*CASES[0])
    with pytest.raises(scfg.InvalidArgument):
        scfg.geometric_mix(m, q, 0.0)


@pytest.mark.parametrize("text,masked", [CASES[2], CASES[3]])
def test_divergence_order_reads_the_components_through_the_kept_productions(text, masked):
    """II.33 at a mask pricing: alpha_c from the library; my own iteration on the full skeleton (zeros on the
    masked productions) is finite just below it and diverges just above; the radius bound is above alpha_c."""
    g, m, q = setup(text, masked)
    P, Q = full_P(g, m), q.probabilities.array
    ac = measure.divergence_order(m, q)
    assert 1 < ac < math.inf
    assert measure.divergence_order_bound(m, q) >= ac * (1 - 1e-9)

    def iterate(alpha, iters=20000, cap=1e12):
        w = np.where(P > 0, P**alpha * Q ** (1 - alpha), 0.0)
        Z = np.zeros(len(g.rules))
        for _ in range(iters):
            Z = np.bincount(g.prod_rule, w * np.prod(Z[None, :] ** g.C, axis=1), minlength=len(g.rules))
            if Z[g.start_index] > cap:
                return math.inf
        return Z[g.start_index]

    assert math.isfinite(iterate(ac - 0.05))
    assert iterate(ac + 0.05) == math.inf
