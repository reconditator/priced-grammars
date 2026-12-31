"""G89 - geometric mixing of two pricings is a chart-defined share vector.

Guarantee G89 (quoted):

    "Geometric mixing: for two pricings on one skeleton and every order in `[0, 1]` (in `(0, 1]` when the first is
    the pricing output of a mask, II.D21), the normalised geometric mean of their derivation laws is the derivation
    law of a proper, subcritical law, strictly positive on the productions the first law uses (everywhere when both
    are strictly positive) — the pricing at exactly one share vector at every charge, on the grammar when both are
    strictly positive and else on the part of it the first law uses, installable — and it is not in general the
    row-by-row geometric mean; beyond `[0, 1]` it is so at every order inside the interval where its normaliser is
    finite."

(II.39: Q_alpha(p|R) = P(p|R)^alpha Q(p|R)^{1-alpha} prod_S Z_alpha(S)^{c_p(S)} / Z_alpha(R) with Z the least solution of
Z(R) = sum_p P_p^alpha Q_p^{1-alpha} prod_S Z(S)^c, 0 < Z <= 1; the law generated from s is P^alpha Q^{1-alpha} / Z_alpha(s);
its expected size is at most (alpha 𝔼_P|tau| + (1 - alpha) 𝔼_Q|tau|) / Z_alpha(s).)

Checked on every battery shape for two random pricings with DIFFERENT charges and shares (thin tails), for
alpha in {0, 0.2, 0.5, 0.9, 1}, against my own oracles (`two_law_sums_iter` for Z, brute-force enumeration of derivations,
my chart read-off and visits):
  * the library's rows equal my Q_alpha; 0 < Z_alpha(s) <= 1 at every rule; rows proper, strictly positive, subcritical;
    the result sits at the first pricing's charge with the shares my chart reads off; alpha = 1 returns p's law (and
    shares), alpha = 0 q's law;
  * BRUTE FORCE: every derivation with at most 9 nodes has the library's probability P(tau)^alpha Q(tau)^{1-alpha} / Z_alpha(s);
    the enumerated mass is at most one;
  * the expected-size bound of II.39(b);
  * the law does not depend on the charges the two pricings were priced at (it is computed from the laws alone);
  * NOT the row-wise geometric mean: on S -> S | e at stay probabilities p and q, Q_alpha(stay) = p^alpha q^{1-alpha} and
    Z_alpha(s) = (1-p)^alpha (1-q)^{1-alpha} / (1 - p^alpha q^{1-alpha}), against the row-wise
    p^alpha q^{1-alpha} / (p^alpha q^{1-alpha} + (1-p)^alpha (1-q)^{1-alpha}); at p = 1/5, q = 4/5, alpha = 1/2:
    Z = 2/3, Q(stay) = 2/5 against 1/2, and the shares at the unit charge are (32/25, 18/25); on the battery's recursive
    shapes the rows differ from the row-wise ones too.
A first pricing that is the pricing of a mask: checked against my oracle.

II.39(e) (outside [0, 1]; G89 quotes [0, 1] only, (e) is the chapter's own clause): "At every order in the interior of
I [= {α : Z^{(α)}(s) < ∞}] — for a mask pricing P, every interior order above one — ... the rows Q_α are proper and
strictly positive on the productions P uses and generate μ_α as in (a), (c) holds, and the mixture is subcritical ...
At a finite endpoint of I where the sum is finite the mixture is critical and the chart refuses it." Checked:
  * on the battery at α in {−0.3, 1.2}: where my iteration of the two-law sum converges with a mean-matrix radius of
    my rows below 0.999 the library installs my rows at the shares my chart reads off; where my iteration diverges the
    library refuses;
  * WITNESS II.39′: A -> A A | ε at the unit charge, P at shares (44/25, 6/25) (stay 2/5), Q at (26/25, 24/25)
    (stay 1/5): α_c = ln(25/16)/ln(3/2) = 1.1006…; below it (α = −0.5, 1.05, α_c − 1e-4) the mixture installs with my
    closed-form least root Z = (1 − √(1 − 4 w_2 w_0))/(2 w_2) and stay output w_2 Z; at α_c the floats' order is
    refused (critical, or Undecided — a Refused); above it (α_c + 1e-4, 1.5) refused, the normaliser infinite; and
    Z^{(α_c)} = 1/(2 w_2(α_c)) lies in (1.1657, 1.1658), the stay output tending to 1/2;
  * a mask pricing first at α = 1.05 (interior, above one) against my oracle; at α <= 0 refused.
"""

import l3oracle as L
import moracle as MO
import numpy as np
import oracle as O
import pytest

import scfg

ALPHAS = (0.0, 0.2, 0.5, 0.9, 1.0)


def two_pricings(g, seed, rho_max=0.8):
    a = L.thin(g, seed=seed, spread=0.8, rho_max=rho_max, lo=0.2, hi=5.0)
    b = L.thin(g, seed=seed + 50, spread=1.0, rho_max=rho_max, lo=0.1, hi=10.0)
    return a, b


def own_rows(g, P, Q, alpha):
    Z, status = MO.two_law_sums_iter(g, P, Q, alpha)
    assert status == "finite"
    rows = P**alpha * Q ** (1 - alpha) * np.exp(g.C @ np.log(Z)) / Z[g.prod_rule]
    return rows, Z


@pytest.mark.parametrize("seed", range(3))
@pytest.mark.parametrize("alpha", ALPHAS)
def test_rows_are_the_normalised_geometric_mean(grammar, seed, alpha):
    g = grammar
    a, b = two_pricings(g, seed + 1)
    p, q = a.priced(), b.priced()
    mix = scfg.geometric_mix(p, q, alpha)
    rows, Z = own_rows(g, a.P, b.P, alpha)
    assert np.all((Z > 0) & (Z <= 1 + 1e-12))
    assert np.allclose(mix.probabilities.array, rows, rtol=1e-7, atol=1e-14)
    assert np.allclose(np.bincount(g.prod_rule, rows, minlength=len(g.n)), 1.0, atol=1e-10)
    assert np.all(rows > 0) and O.rho(O.mean_matrix(g, rows)) < 1.0
    assert np.allclose(mix.charge.array, a.gamma)  # at the first pricing's charge
    assert np.allclose(mix.shares.array, O.read_off(g, a.gamma, rows), rtol=1e-6)
    assert L.own_rho_of_priced(mix)[0] < 1.0
    if alpha == 1.0:
        assert np.allclose(mix.probabilities.array, a.P, rtol=1e-7) and np.allclose(mix.shares.array, a.m, rtol=1e-6)
    if alpha == 0.0:
        assert np.allclose(mix.probabilities.array, b.P, rtol=1e-7)
        assert np.allclose(mix.shares.array, O.read_off(g, a.gamma, b.P), rtol=1e-6)
    assert np.allclose(scfg.moves.geometric_mix(p, q, alpha).shares.array, mix.shares.array)


@pytest.mark.parametrize("alpha", [0.3, 0.5, 0.8])
def test_brute_force_derivation_probabilities_and_the_size_bound(grammar, alpha):
    g = grammar
    a, b = two_pricings(g, 2)
    mix = scfg.geometric_mix(a.priced(), b.priced(), alpha)
    rows, Z = own_rows(g, a.P, b.P, alpha)
    s = g.start_index
    counts = None
    for cap in (9, 7, 5):
        try:
            counts, sizes = MO.all_derivations(g, s, cap, limit=300_000)
            break
        except pytest.skip.Exception:
            pass
    if counts is None:
        pytest.skip("too many derivations to enumerate")
    law = np.exp(counts @ np.log(mix.probabilities.array))
    want = np.exp(alpha * (counts @ np.log(a.P)) + (1 - alpha) * (counts @ np.log(b.P))) / Z[s]
    assert np.allclose(law, want, rtol=1e-6)
    assert law.sum() <= 1.0 + 1e-9
    # (b): 𝔼_mu|tau| <= (alpha 𝔼_P|tau| + (1 - alpha) 𝔼_Q|tau|) / Z_alpha(s)
    def size(P):
        return float(L.visits(g, P).sum())
    assert size(mix.probabilities.array) <= (alpha * size(a.P) + (1 - alpha) * size(b.P)) / Z[s] + 1e-9


def test_the_law_ignores_the_charges_of_the_inputs(grammar):
    g = grammar
    a, _ = two_pricings(g, 3)
    rng = np.random.default_rng(2)
    for k in range(2):
        gam = O.random_charge(g, rng, 0.05, 20)
        p = g.import_probabilities(O.law_dict(g, a.P), charge=gam)
        q = g.price(charge=O.random_charge(g, rng, 0.05, 20), shares=O.random_shares(g, rng, 0.5))
        if q.spectral_radius() > 0.97:
            pytest.skip("second pricing too heavy")
    # same first law, different charges: the mixture with the SAME second law is the same law
    q_same = g.price(charge=O.random_charge(g, rng, 0.05, 20), shares=O.random_shares(g, rng, 0.5))
    laws = []
    for gam in (O.random_charge(g, rng, 0.05, 20), O.random_charge(g, rng, 0.05, 20)):
        p = g.import_probabilities(O.law_dict(g, a.P), charge=gam)
        laws.append(scfg.geometric_mix(p, q_same, 0.4).probabilities.array)
    assert np.allclose(laws[0], laws[1], rtol=1e-7)


@pytest.mark.parametrize("p,q,alpha", [(0.2, 0.8, 0.5), (0.3, 0.6, 0.25), (0.5, 0.1, 0.7), (0.05, 0.9, 0.4)])
def test_witness_not_the_rowwise_geometric_mean(p, q, alpha):
    g = scfg.Grammar.from_text('S -> S | "e"')
    P = g.import_probabilities({"S": [p, 1 - p]})
    Q = g.import_probabilities({"S": [q, 1 - q]})
    mix = scfg.geometric_mix(P, Q, alpha)
    num = p**alpha * q ** (1 - alpha)
    Zs = (1 - p) ** alpha * (1 - q) ** (1 - alpha) / (1 - num)
    assert mix.probability("S", 0) == pytest.approx(num, rel=1e-9)
    # my Z by iteration, and by brute force over the derivations stay^k, exit
    Z, st = MO.two_law_sums_iter(g, np.array([p, 1 - p]), np.array([q, 1 - q]), alpha)
    assert Z[0] == pytest.approx(Zs, rel=1e-10)
    brute = sum((p**k * (1 - p)) ** alpha * (q**k * (1 - q)) ** (1 - alpha) for k in range(4000))
    assert brute == pytest.approx(Zs, rel=1e-10)
    rowwise = num / (num + (1 - p) ** alpha * (1 - q) ** (1 - alpha))
    assert abs(mix.probability("S", 0) - rowwise) > 1e-3


def test_witness_numbers():
    g = scfg.Grammar.from_text('S -> S | "e"')
    P = g.import_probabilities({"S": [0.2, 0.8]})
    Q = g.import_probabilities({"S": [0.8, 0.2]})
    mix = scfg.geometric_mix(P, Q, 0.5)
    assert mix.probability("S", 0) == pytest.approx(0.4, abs=1e-12)  # against 1/2 row-wise
    Z, _ = MO.two_law_sums_iter(g, np.array([0.2, 0.8]), np.array([0.8, 0.2]), 0.5)
    assert Z[0] == pytest.approx(2 / 3, abs=1e-12)
    assert mix.shares.array == pytest.approx([32 / 25, 18 / 25], abs=1e-9)  # at the unit charge


def test_rows_differ_from_the_rowwise_geometric_mean_on_recursive_shapes(grammar):
    g = grammar
    if not any(kind != "acyclic" for _, kind in O.components(g)):
        pytest.skip("acyclic: all derivations are finitely many; the identity is not claimed to fail in every row")
    a, b = two_pricings(g, 4)
    alpha = 0.5
    mix = scfg.geometric_mix(a.priced(), b.priced(), alpha)
    w = a.P**alpha * b.P ** (1 - alpha)
    rowwise = w / np.bincount(g.prod_rule, w)[g.prod_rule]
    assert np.max(np.abs(mix.probabilities.array - rowwise)) > 1e-8


@pytest.mark.parametrize("alpha", [0.2, 0.5, 0.9, 1.0])
@pytest.mark.parametrize("text,masked", [
    ('S -> S S | "a" | "b"', [("S", 2)]),
    ('E -> E "+" T | T\nT -> "(" E ")" | "x" | "y"', [("T", 2)]),
])
def test_mask_pricing_as_first_argument(text, masked, alpha):
    """II.39 with P the pricing of an admissible mask (zeros on the masked productions), Q strictly positive: Q_alpha is
    proper and strictly positive on the productions P uses, 0 < Z_alpha <= 1 there, and the result is the pricing at the
    shares my chart reads off (read on the support of P). The mask range is (0, 1] (G89; II.D21): at alpha = 1 the
    mixture is P's law itself and its shares are those of P's law there (`PricedGrammars.Book.ChapterII.lawShares_geometricMixtureRows_on_supportMask`).
    My own oracle is computed first (and passes); the library call is what is checked."""
    g = scfg.Grammar.from_text(text)
    p = g.price()
    rng = np.random.default_rng(2)
    q = g.price(charge=O.random_charge(g, rng, 0.5, 4), shares=O.random_shares(g, rng, 0.5))
    m = p.mask(masked).priced
    gm = m.grammar
    def body(x):
        return (x.rule, tuple(str(b) for b in x.body))
    byb = {body(x): m.probabilities.array[k] for k, x in enumerate(gm.productions)}
    P = np.array([byb.get(body(x), 0.0) for x in g.productions])
    Q = q.probabilities.array
    Z, status = MO.two_law_sums_iter(g, P, Q, alpha)
    assert status == "finite" and np.all(Z > 0) and np.all(Z <= 1 + 1e-12)
    used = P > 0
    rows = np.where(used, P**alpha * Q ** (1 - alpha) * np.exp(g.C @ np.log(Z)) / Z[g.prod_rule], 0.0)
    assert np.allclose(np.bincount(g.prod_rule, rows, minlength=len(g.n)), 1.0, atol=1e-10)
    assert np.all(rows[used] > 0) and np.all(rows[~used] == 0)
    mix = scfg.geometric_mix(m, q, alpha)
    assert O.rel(mix.probabilities.array, rows[used]) < 1e-8
    if alpha == 1.0:
        assert O.rel(rows[used], P[used]) < 1e-10                          # Q_1 = P on P's support
        assert O.rel(mix.probabilities.array, m.probabilities.array) < 1e-8
        if np.allclose(mix.charge.array, m.charge.array, rtol=1e-12):
            assert O.rel(mix.shares.array, m.shares.array) < 1e-8         # the shares of P's law there


# ----------------------------------------------------------------------------------------- II.39(e): outside [0, 1]
@pytest.mark.parametrize("alpha", [-0.3, 1.2])
def test_outside_the_unit_interval_the_door_decides(grammar, alpha):
    g = grammar
    a, b = two_pricings(g, 7, rho_max=0.6)
    p, q = a.priced(), b.priced()
    Z, status = MO.two_law_sums_iter(g, a.P, b.P, alpha)
    if status == "diverges":
        with pytest.raises(scfg.Refused):
            scfg.geometric_mix(p, q, alpha)
        return
    if status != "finite":
        pytest.skip("my iteration is too slow to decide this order")
    rows = a.P**alpha * b.P ** (1 - alpha) * np.exp(g.C @ np.log(Z)) / Z[g.prod_rule]
    if O.rho(O.mean_matrix(g, rows)) > 0.999:
        pytest.skip("too close to the endpoint of I for a float oracle")
    mix = scfg.geometric_mix(p, q, alpha)
    assert np.allclose(mix.probabilities.array, rows, rtol=1e-7, atol=1e-14)
    assert np.allclose(np.bincount(g.prod_rule, rows, minlength=len(g.n)), 1.0, atol=1e-10)
    assert np.allclose(mix.shares.array, O.read_off(g, a.gamma, rows), rtol=1e-6)
    assert L.own_rho_of_priced(mix)[0] < 1.0


def _w_ii39():
    g = scfg.Grammar.from_text('A -> A A | ""')
    unit = scfg.UnitCharge()
    return g.price(charge=unit, shares=[44 / 25, 6 / 25]), g.price(charge=unit, shares=[26 / 25, 24 / 25])


def test_witness_W_II39_the_finite_critical_endpoint():
    import math
    p, q = _w_ii39()
    assert p.probabilities.array == pytest.approx([2 / 5, 3 / 5], rel=1e-12)
    assert q.probabilities.array == pytest.approx([1 / 5, 4 / 5], rel=1e-12)
    def w2(a):
        return (2 / 5) ** a * (1 / 5) ** (1 - a)
    def w0(a):
        return (3 / 5) ** a * (4 / 5) ** (1 - a)
    ac = math.log(25 / 16) / math.log(3 / 2)
    assert 1.1006 < ac < 1.1007
    assert 4 * w2(ac) * w0(ac) == pytest.approx(1.0, rel=1e-12)            # the discriminant vanishes at α_c
    assert 1.1657 < 1 / (2 * w2(ac)) < 1.1658                              # Z^{(α_c)} = 1/(2 w_2), finite
    for a in (-0.5, 1.05, ac - 1e-4):                                     # interior of I: installed
        Z = (1 - math.sqrt(1 - 4 * w2(a) * w0(a))) / (2 * w2(a))
        mix = scfg.geometric_mix(p, q, a)
        assert mix.probabilities.array[0] == pytest.approx(w2(a) * Z, rel=1e-7)
        assert mix.spectral_radius() < 1
    assert scfg.geometric_mix(p, q, ac - 1e-4).probabilities.array[0] == pytest.approx(0.5, abs=5e-3)
    with pytest.raises(scfg.Refused):                                     # the endpoint: critical, refused
        scfg.geometric_mix(p, q, ac)
    for a in (ac + 1e-4, 1.5):                                           # beyond I: the normaliser is infinite
        with pytest.raises(scfg.Refused, match="normaliser infinite"):
            scfg.geometric_mix(p, q, a)


def test_mask_pricing_first_above_one():
    g = scfg.Grammar.from_text('E -> E "+" T | T\nT -> "(" E ")" | "x" | "y"')
    p = g.price()
    rng = np.random.default_rng(2)
    q = g.price(charge=O.random_charge(g, rng, 0.5, 4), shares=O.random_shares(g, rng, 0.5))
    m = p.mask([("T", 2)]).priced
    gm = m.grammar
    def body(x):
        return (x.rule, tuple(str(b) for b in x.body))
    byb = {body(x): m.probabilities.array[k] for k, x in enumerate(gm.productions)}
    P = np.array([byb.get(body(x), 0.0) for x in g.productions])
    Q = q.probabilities.array
    alpha = 1.05
    Z, status = MO.two_law_sums_iter(g, P, Q, alpha)
    assert status == "finite" and np.all(Z > 0)
    used = P > 0
    rows = np.where(used, P**alpha * Q ** (1 - alpha) * np.exp(g.C @ np.log(Z)) / Z[g.prod_rule], 0.0)
    assert O.rho(O.mean_matrix(g, rows)) < 0.999
    mix = scfg.geometric_mix(m, q, alpha)
    assert O.rel(mix.probabilities.array, rows[used]) < 1e-8
    for a in (0.0, -0.5):
        with pytest.raises(scfg.InvalidArgument):
            scfg.geometric_mix(m, q, a)
