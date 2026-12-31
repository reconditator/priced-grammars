"""G74 -- the exchange rate between accountings; code length as cross-entropy; description length.

Guarantee G74 (quoted):

    "One law read in two accountings has an exchange rate — the ratio of its expected charges, one
    linear solve each — multiplicative across three accountings; with the code-length charge of a second law the same
    solve gives the cross-entropy plus the expected base charge (the code-length charge on any positive charge, the
    step charge the instance), and the description length of a corpus's law, read on the productions the law uses (its
    support, preconditioned), exceeds its entropy by a divergence that vanishes exactly on the charges charge
    inference returns on that support."

Chapters 4 and 9: II.D19 (exchange rate xr_{γ→γ′} = 𝔼_P[Γ_{γ′}]/𝔼_P[Γ_γ]; "the code-length charge of Q′ on γ is γ + γ^code_{Q′},
γ^code_{Q′}(p) := −ln Q′(p|R)"), II.36 (a) xr_{γ→γ′} = h_γ/h_{γ′} whenever H(s) > 0, xr_{γ→γ′} xr_{γ′→γ} = 1,
e_{A->C} = xr_{γ→γ′} e_{B->C}, rescaling γ′ by c scales e by c; (b) "for a strictly positive Q′ on the skeleton and every
positive charge γ, the cross expected charge of P at the code-length charge of Q′ on γ is 𝔼_P[Γ_γ] + H(s) + KL_s(P ‖ Q′)"
(at γ ≡ 1: 𝔼_P|τ| + H(s) + KL_s(P ‖ Q′)); (c) for a proper subcritical Q̂ ("strictly positive or not") and a positive
charge γ, read on G_A, A = supp(Q̂), preconditioned: the description length of Q̂ in the code of the equal-share pricing
of G_A at γ exceeds its entropy by KL_s(Q̂ ‖ χ^{G_A}_γ(𝟙)), zero exactly on the inference cone 𝒢_{G_A}(Q̂); "a law with a
zero on a row it visits ... its excess in the code of χ_γ(𝟙) is positive at every charge: inference reads the support".

Oracles (independent): my own solve Γ̄^{γ′}_P = (I - M_P)^{-1} d^{γ′} from my pricing output; my own entropy and KL from the
rows (Shannon / ln P/Q) and visit-weighted sums; the cross-entropy by brute force over derivations (moments of the statistic
-ln Q'(p|R), `moracle.depth_moments`) and by the explicit derivation list; the candidate-charge formula
(sec. 2.4) for inferred charges.

Checked on every battery shape for 3 seeded pairs/triples of random charges and shares; (b) at the unit charge and at
random positive charges γ. Laws for (c) are strictly positive subcritical laws entered by `Grammar.import_probabilities`
(random Dirichlet rows, and perturbed equal-share laws that have a nonempty cone), and a law with a zero on a visited row
(imported onto its support). "Vanishes exactly on the inferred charges" is checked in both directions: zero on members of
the cone (Γ̄*, and a second member not proportional to it), strictly positive on random charges outside.
"""

import math

import moracle as X
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import measure

SEEDS = range(3)


def cross_expected_charge(g, I, B, s):
    d = np.bincount(g.prod_rule, I.P * B, minlength=len(g.n))
    return np.linalg.solve(np.eye(len(g.n)) - I.M, d)[s]


def gradings(g, seed, n=3):
    return [O.random_charge(g, np.random.default_rng([seed, k, 5]), 0.25, 4.0) for k in range(n)]


@pytest.mark.parametrize("seed", SEEDS)
def test_exchange_rate_is_the_ratio_of_expected_accumulated_charges(grammar, seed):
    """II.36(a): xr_{γ→γ′} = 𝔼[Γ_{γ′}]/𝔼[Γ_γ], from every start; xr_{γ→γ} = 1; reciprocal; scale: rescaling γ′ by c scales
    xr_{γ→γ′} by c, rescaling γ by c divides it by c."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    A, B, C = gradings(g, seed)
    for s, name in enumerate(g.rules):
        ea, eb = cross_expected_charge(g, I, A, s), cross_expected_charge(g, I, B, s)
        cross_expected_charge(g, I, C, s)
        e_ab = measure.exchange_rate(p, A, B, start=name)
        assert e_ab == pytest.approx(eb / ea, rel=1e-9)
        assert measure.exchange_rate(p, A, A, start=name) == pytest.approx(1.0, rel=1e-12)
        assert measure.exchange_rate(p, B, A, start=name) == pytest.approx(ea / eb, rel=1e-9)
        assert e_ab * measure.exchange_rate(p, B, A, start=name) == pytest.approx(1.0, rel=1e-12)
        # three accountings
        assert measure.exchange_rate(p, A, C, start=name) == pytest.approx(
            e_ab * measure.exchange_rate(p, B, C, start=name), rel=1e-12)
        for c in (0.1, 9.0):
            assert measure.exchange_rate(p, A, c * B, start=name) == pytest.approx(c * e_ab, rel=1e-10)
            assert measure.exchange_rate(p, c * A, B, start=name) == pytest.approx(e_ab / c, rel=1e-10)
        # the unit charge and the pricing's own charge are accountings too
        assert measure.exchange_rate(p, scfg.UnitCharge(), B, start=name) == pytest.approx(
            eb / measure.expected_size(p, start=name), rel=1e-9)
        assert measure.exchange_rate(p, p.charge.array, B, start=name) == pytest.approx(eb / I.solved_charge[s], rel=1e-9)


@pytest.mark.parametrize("seed", SEEDS)
def test_exchange_rate_is_the_ratio_of_the_entropy_rates(grammar, seed):
    """II.36(a): xr_{γ→γ′} = h_γ/h_{γ′} (whenever H(s) > 0: every battery grammar has a rule with two productions), h_{γ′} =
    H(s)/𝔼[Γ_{γ′}] (my entropy)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    A, B, _ = gradings(g, seed)
    s = g.start_index
    Hrow = -np.bincount(g.prod_rule, I.P * np.log(I.P), minlength=len(g.n))
    H = float(X.visits_oracle(g, I.M, s) @ Hrow)
    assert H > 0
    hA, hB = measure.entropy_rate(p, A), measure.entropy_rate(p, B)
    assert hA == pytest.approx(H / cross_expected_charge(g, I, A, s), rel=1e-9)
    assert measure.exchange_rate(p, A, B) == pytest.approx(hA / hB, rel=1e-9)


@pytest.mark.parametrize("seed", SEEDS)
def test_code_length_charge_and_cross_entropy(grammar, seed):
    """II.D19, II.36(b): the code-length charge of Q' is 1 - ln Q'(p|R) (my Q'); the cross-entropy of P in Q' is
    𝔼_P|tau| + H(s) + KL_s(P||Q') in the cross expected charge, equals 𝔼_P[-ln Q'(tau)] (brute force over derivations: moments of the
    statistic -ln Q'(p|R)), and KL = 𝔼_P[Gamma_{1+l}] - 𝔼_P|tau| - H(s)."""
    g = grammar
    A, B = X.make(g, seed), X.make(g, seed + 1000)
    p, q = A.priced(), B.priced()
    s = g.start_index
    cl = measure.code_length_charge(q)
    assert O.rel(cl.array, 1.0 - np.log(B.P)) < 1e-9
    assert np.all(cl.array > 1.0 - 1e-12)
    v = X.visits_oracle(g, A.M, s)
    Hrow = -np.bincount(g.prod_rule, A.P * np.log(A.P), minlength=len(g.n))
    klr = np.bincount(g.prod_rule, A.P * np.log(A.P / B.P), minlength=len(g.n))
    H, KL, size = float(v @ Hrow), float(v @ klr), float(v.sum())
    ce = measure.cross_entropy(p, q)
    assert ce == pytest.approx(H + KL, rel=1e-8)
    assert ce == pytest.approx(X.depth_moments(g, A.P, -np.log(B.P), K=1)[1][s], rel=1e-8)
    acc = measure.accumulated(p, cl)
    assert acc == pytest.approx(size + H + KL, rel=1e-8)
    assert acc - measure.accumulated(p, scfg.UnitCharge()) - measure.entropy(p) == pytest.approx(KL, rel=1e-6, abs=1e-9)
    assert measure.divergence(p, q) == pytest.approx(KL, rel=1e-8, abs=1e-12)
    assert ce >= measure.entropy(p) - 1e-12                                  # Gibbs
    assert measure.cross_entropy(p, p) == pytest.approx(measure.entropy(p), rel=1e-10)
    for s2, name in enumerate(g.rules):                                        # from every start
        v2 = X.visits_oracle(g, A.M, s2)
        assert measure.cross_entropy(p, q, start=name) == pytest.approx(float(v2 @ (Hrow + klr)), rel=1e-8)
        assert measure.exchange_rate(p, scfg.UnitCharge(), cl, start=name) == pytest.approx(
            1.0 + float(v2 @ (Hrow + klr)) / float(v2.sum()), rel=1e-8)


@pytest.mark.parametrize("seed", SEEDS)
def test_code_length_charge_on_a_general_charge(grammar, seed):
    """II.D19, II.36(b)′ at every positive charge γ: the code-length charge of Q' on γ is γ − ln Q'(p|R) (my Q'); its cross
    expected charge under P is 𝔼_P[Γ_γ] + H(s) + KL_s(P||Q') (my visit-weighted sums); the cross-entropy read at γ is the
    same number as at the unit charge."""
    g = grammar
    A, B = X.make(g, seed), X.make(g, seed + 1000)
    p, q = A.priced(), B.priced()
    for k in range(2):
        gam = O.random_charge(g, np.random.default_rng([seed, k, 41]), 0.05, 6.0)
        cl = measure.code_length_charge(q, gam)
        assert O.rel(cl.array, gam - np.log(B.P)) < 1e-9
        for s, name in enumerate(g.rules):
            v = X.visits_oracle(g, A.M, s)
            Hrow = -np.bincount(g.prod_rule, A.P * np.log(A.P), minlength=len(g.n))
            klr = np.bincount(g.prod_rule, A.P * np.log(A.P / B.P), minlength=len(g.n))
            eg = cross_expected_charge(g, A, gam, s)
            assert measure.accumulated(p, cl, start=name) == pytest.approx(eg + float(v @ (Hrow + klr)), rel=1e-8)
            ce = measure.cross_entropy(p, q, start=name, charge=gam)
            assert ce == pytest.approx(float(v @ (Hrow + klr)), rel=1e-7, abs=1e-10)
            assert ce == pytest.approx(measure.cross_entropy(p, q, start=name), rel=1e-7, abs=1e-10)


SMALL = ["acyclic", "right_linear", "middle_linear", "branching", "mutual_linear", "epsilon", "unit_chain"]


@pytest.mark.parametrize("name", SMALL)
def test_cross_entropy_by_explicit_enumeration(name):
    import grammars as G
    g = getattr(G, name)()
    for seed in range(12):
        A, B = X.make(g, seed, rho_max=0.5), X.make(g, seed + 700, rho_max=0.5)
        counts, _ = X.all_derivations(g, g.start_index, 14 if len(g.n) == 1 else 12)
        lp, lq = counts @ np.log(A.P), counts @ np.log(B.P)
        pr = np.exp(lp)
        if 1 - pr.sum() < 1e-6:
            break
    else:
        pytest.skip("no instance with a small enough tail")
    assert measure.cross_entropy(A.priced(), B.priced()) == pytest.approx(float(-(pr @ lq)), abs=5e-5 + 1e-4 * abs(float(-(pr @ lq))))


# --------------------------------------------------------------------------- description length (II.36(c))
def _law(g, seed):
    I = X.make(g, seed + 300, rho_max=0.7, equal_shares=True)
    rng = np.random.default_rng([seed, 11])
    P = I.P * np.exp(rng.normal(0, 0.08, len(I.P)))
    P = P / np.bincount(g.prod_rule, P)[g.prod_rule]
    return P


def _cone_charge(g, Q, gbar):
    return gbar[g.prod_rule] / (g.n[g.prod_rule] * Q) - g.C @ gbar


@pytest.mark.parametrize("seed", SEEDS)
def test_description_length_excess_is_a_divergence_zero_exactly_on_the_inferred_charges(grammar, seed):
    """II.36(c): for a strictly positive subcritical Q-hat (an imported law) and a positive charge gamma, the description
    size of Q-hat in the code of the equal-share pricing at gamma, cross_entropy(Q-hat, chi_gamma(1)), exceeds H(Q-hat)
    by KL_s(Q-hat || chi_gamma(1)) (my KL); the excess is 0 at Γ̄* and at a second, non-proportional, cone member; it is
    strictly positive at random charges outside the cone."""
    g = grammar
    Q = _law(g, seed)
    rmax, _ = X.max_selection_radius(g, Q)
    if rmax >= 1 - 1e-8:
        pytest.skip("empty cone for this law")
    ph = g.import_probabilities(O.law_dict(g, Q))
    s = g.start_index
    v = X.visits_oracle(g, O.mean_matrix(g, Q), s)
    Hq = float(v @ -np.bincount(g.prod_rule, Q * np.log(Q), minlength=len(g.n)))
    assert measure.entropy(ph) == pytest.approx(Hq, rel=1e-8)
    found = measure.infer_charge(ph)
    assert found.nonempty
    members = [found.charge.array]
    if len(g.n) > 1:
        gbar1 = found.solved_charge.array
        rng = np.random.default_rng(seed + 5)
        d = gbar1 * rng.normal(0, 1, len(gbar1))
        gd = _cone_charge(g, Q, d)
        neg = gd < 0
        t = 0.5 * min(1.0, float(np.min(members[0][neg] / -gd[neg])) if neg.any() else 1.0, float(np.min(0.5 * gbar1 / np.abs(d))))
        members.append(_cone_charge(g, Q, gbar1 + t * d))
        assert np.all(members[1] > 0)
    for gam in members:
        chi = g.price(charge=gam)                                               # equal-share pricing at the inferred charge
        assert measure.cross_entropy(ph, chi) == pytest.approx(Hq, rel=1e-7, abs=1e-9)    # excess 0
        assert measure.divergence(ph, chi) == pytest.approx(0.0, abs=1e-8)
    # a charge outside the cone: excess = KL > 0, and the excess formula holds with my KL
    if np.any(g.n > 1):
        for k in range(3):
            gam = O.random_charge(g, np.random.default_rng([seed, k, 77]), 0.25, 4.0)
            gbar = O.solve_fixed_point(g, gam, np.ones(len(gam)))
            Pchi, _ = O.output(g, gam, np.ones(len(gam)), gbar)
            kl = float(v @ np.bincount(g.prod_rule, Q * np.log(Q / Pchi), minlength=len(g.n)))
            ce = measure.cross_entropy(ph, g.price(charge=gam))
            assert ce - Hq == pytest.approx(kl, rel=1e-6, abs=1e-9)
            assert ce - Hq > 1e-7
            assert ce - measure.entropy(ph) == pytest.approx(measure.divergence(ph, g.price(charge=gam)), rel=1e-8, abs=1e-12)
    else:
        pytest.skip("one production per rule: the law is the only law, every charge prices it")


def test_the_charges_that_minimise_the_description_length_are_the_inferred_ones():
    """II.36(c) 'cheapest to describe': on a two-rule skeleton the description length of Q-hat over a grid of charges is
    minimised (to its entropy) exactly on the cone member Γ̄* and along the cone, not elsewhere."""
    g = scfg.Grammar.from_text('S -> A S | A | "e"\nA -> "a" | "b"')
    rng = np.random.default_rng(3)
    I = X.make(g, 0, rho_max=0.6, equal_shares=True)
    Q = I.P * np.exp(rng.normal(0, 0.1, len(I.P)))
    Q = Q / np.bincount(g.prod_rule, Q)[g.prod_rule]
    ph = g.import_probabilities(O.law_dict(g, Q))
    found = measure.infer_charge(ph)
    assert found.nonempty
    Hq = measure.entropy(ph)
    base = measure.cross_entropy(ph, g.price(charge=found.charge.array))
    assert base == pytest.approx(Hq, abs=1e-9)
    worst = []
    for k in range(40):
        gam = found.charge.array * np.exp(rng.normal(0, 0.3, len(Q)))
        worst.append(measure.cross_entropy(ph, g.price(charge=gam)) - Hq)
    assert min(worst) > 1e-9                                  # every perturbation off the cone costs nats
    for c in (0.5, 4.0):                                        # along the cone's ray (rescaling): still zero excess
        assert measure.cross_entropy(ph, g.price(charge=c * found.charge.array)) == pytest.approx(Hq, abs=1e-9)


def test_a_zero_on_a_visited_row_is_read_on_its_support():
    """II.36(c) with zeros: Q̂ on S -> A | B, A -> "a" A | "x", B -> "b" at rows (1, 0), (0.3, 0.7), (1) uses S -> A only at S;
    read on its support G_A (B pruned by preconditioning) it is strictly positive and its cone is nonempty; the excess
    in the code of χ^{G_A}_γ(𝟙) is 0 on that cone (two members); against the FULL skeleton's equal-share pricing the
    excess is positive at every charge tried (my KL from the rows, zero rows contributing nothing)."""
    g = scfg.Grammar.from_text('S -> A | B\nA -> "a" A | "x"\nB -> "b"')
    Q = np.array([1.0, 0.0, 0.3, 0.7, 1.0])
    qh = g.import_probabilities(O.law_dict(g, Q))
    gA = qh.grammar
    assert set(gA.rules) == {"S", "A"} and ("S", 1) not in [p.key for p in gA.productions]
    # my entropy of Q̂ from S: v(S) = 1, v(A) = 1/0.7 (geometric), rows' Shannon entropies
    vS, vA = 1.0, 1.0 / 0.7
    HA = -(0.3 * math.log(0.3) + 0.7 * math.log(0.7))
    Hq = vA * HA
    assert measure.entropy(qh) == pytest.approx(Hq, rel=1e-10)
    found = measure.infer_charge(qh)
    assert found.nonempty
    for c in (1.0, 3.5):                                        # the cone's ray: zero excess on G_A
        chi = gA.price(charge=c * found.charge.array)
        assert measure.cross_entropy(qh, chi) - Hq == pytest.approx(0.0, abs=1e-9)
    for k in range(6):                                          # the full skeleton: positive excess at every charge
        gam = O.random_charge(g, np.random.default_rng([k, 19]), 0.05, 8.0)
        gbar = O.solve_fixed_point(g, gam, np.ones(len(gam)))
        P, _ = O.output(g, gam, np.ones(len(gam)), gbar)
        kl = vS * math.log(1.0 / P[0]) + vA * (0.3 * math.log(0.3 / P[2]) + 0.7 * math.log(0.7 / P[3]))
        assert kl > 0
        assert measure.divergence(qh, g.price(charge=gam)) == pytest.approx(kl, rel=1e-8)
