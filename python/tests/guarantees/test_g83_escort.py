"""G83 - the escort: the derivation law raised to a power, renormalised, is the derivation law of a safe law; the discovery exponent is its abscissa of convergence.

Guarantee G83 (quoted):

    "The escort: at every priced grammar the derivation law raised to a power `β` and renormalised is, for every `β`
    above the discovery exponent, the derivation law of a proper, strictly positive, subcritical law — the pricing at
    exactly one share vector at every charge, installable — and the exponent is the abscissa of convergence of its
    normaliser; a checked supersolution of the powered system at a positive order with a margin above one certifies
    that order as above the exponent, and every order above the exponent has one; it is not in general the row-wise
    renormalised power."

(II.38: P_beta(tau) = P(tau)^beta / Y_beta(s); the rows Q_beta(p|R) = P(p|R)^beta prod_S Y_beta(S)^{c_p(S)} / Y_beta(R)
generate P_beta; the dressed matrix has radius < 1 for beta > beta* and tends to 1 as beta -> beta*; (e) the admission
certificate: a margin x > 1 and b >= 0 with T_{x P^beta}(b) <= b give Y_beta(s) <= b(s), the escort admitted and, at
beta > 0, beta > beta*; "conversely, for every beta > beta* such x and b exist"; the witness "beta = 0 admits a
certificate" on an acyclic reach.)

Checked with my own oracles (the powered system Y_beta by iteration from zero, brute-force enumeration of derivations
with their probabilities, my chart read-off, my spectral radius):
  * the library's escort rows equal my Q_beta computed from Y_beta for beta in {1.5, 2, 3.7} (and 0.5 and 0.8 where
    those exceed the exponent), on every shape at thin random pricings, at spectral radius <= 0.8 and <= 0.95; they are proper,
    strictly positive and subcritical; the shares equal my chart read-off of Q_beta at the pricing's charge; the charge is
    unchanged;
  * BRUTE FORCE: for every derivation with at most 9 nodes, the escort's derivation probability (product of the escort's
    rows) equals P(tau)^beta / Y_beta(s); the enumerated mass never exceeds one and, on the finite (acyclic) grammar,
    equals one;
  * beta = 1 returns the base; the escort's law does not depend on the charge the base was read at (same law from the
    same base law imported at two charges; the shares differ);
  * THE ABSCISSA: `discovery_exponent()` is validated by my powered system (finite just above it, diverging just below, on
    every shape with a branching cycle; zero, with an escort at every beta > 0, on acyclic and linear shapes; none at
    beta <= 0 on a linear (cyclic) reach, refused there; on an acyclic reach the beta = 0 escort exists (II.38(e), PricedGrammars.Book.ChapterII.escort_certificate) but
    the library admits only beta > beta*, and the test asserts no refusal there); on branching shapes `escort(beta)` is
    refused for beta <= beta* (including beta = beta* itself) and the message names beta*; as beta decreases to beta* the escort's spectral radius (mine) increases monotonically toward 1;
    square-root sampling beta = 1/2 is admitted exactly when beta* < 1/2 (away from a 3 % band around 1/2);
  * beta -> infinity: the probability of the most probable derivation increases with beta (and equals x(s)^beta / Y_beta(s));
  * ADMISSION CERTIFICATE (e), `scfg.moves.escort_certificate`: at beta above the abscissa (beta* + 0.05, beta* + 0.3, 1, 2;
    on the acyclic and linear shapes 0.05, 1, 2, and the witness beta = 0 on an acyclic reach) a certificate is found
    — the converse — and I check it myself: x > 1, my tree operator at the weights x P^beta (my rows) maps b = e^{log_b}
    below itself (relative 1e-12), and my powered sum Y_beta (iteration from zero) is at most b at every rule; at
    beta below the abscissa (0.9 beta*, beta* − 0.02) it is refused, my iteration diverging there;
  * NOT the row-wise power: on S -> S | e at stay probability q, Y_beta(s) = (1-q)^beta / (1-q^beta) (checked against
    the brute-force sum), Q_beta(stay) = q^beta, against the row-wise q^beta / (q^beta + (1-q)^beta): at q = 1/2, beta = 2:
    1/4 against 1/2; the escort is not the share softmax `temper` either.
"""


import l3oracle as L
import moracle as MO
import numpy as np
import oracle as O
import pytest

import scfg


def own_escort_rows(g, P, beta):
    Y, status = MO.powered_sums_iter(g, P, beta)
    assert status == "finite", status
    lnY = np.log(Y)
    rows = P**beta * np.exp(g.C @ lnY) / Y[g.prod_rule]
    return rows, Y


def make(g, seed, rho_max):
    return L.thin(g, seed=seed, spread=0.8, rho_max=rho_max)


@pytest.mark.parametrize("rho_max", [0.8, 0.95])
@pytest.mark.parametrize("beta", [1.5, 2.0, 3.7])
def test_escort_rows_are_the_powered_system(grammar, beta, rho_max):
    g = grammar
    inst = make(g, 2, rho_max)
    p = inst.priced()
    e = p.escort(beta)
    Q, Y = own_escort_rows(g, inst.P, beta)
    assert np.allclose(e.probabilities.array, Q, rtol=1e-7, atol=1e-14)
    assert np.allclose(np.bincount(g.prod_rule, Q, minlength=len(g.n)), 1.0, atol=1e-10)  # proper
    assert np.all(Q > 0)
    assert O.rho(O.mean_matrix(g, Q)) < 1.0  # subcritical (the dressed matrix)
    assert np.allclose(e.charge.array, inst.gamma)
    assert np.allclose(e.shares.array, O.read_off(g, inst.gamma, Q), rtol=1e-6)
    assert L.own_rho_of_priced(e)[0] < 1.0


@pytest.mark.parametrize("beta", [0.5, 0.8])
def test_escort_below_one_where_it_exists(grammar, beta):
    g = grammar
    inst = make(g, 4, 0.7)
    p = inst.priced()
    gs = p.discovery_exponent()
    Y, status = MO.powered_sums_iter(g, inst.P, beta)
    if beta > gs * 1.03:
        assert status == "finite"
        e = p.escort(beta)
        Q, _ = own_escort_rows(g, inst.P, beta)
        assert np.allclose(e.probabilities.array, Q, rtol=1e-6, atol=1e-13)
    elif beta < gs * 0.97:
        assert status != "finite"
        with pytest.raises(scfg.Refused):
            p.escort(beta)
    else:
        pytest.skip("beta within 3 % of the abscissa of convergence: the iteration cannot tell")


@pytest.mark.parametrize("beta", [1.5, 2.5])
def test_brute_force_derivation_laws(grammar, beta):
    g = grammar
    inst = make(g, 3, 0.8)
    e = inst.priced().escort(beta)
    Q, Y = own_escort_rows(g, inst.P, beta)
    s = g.start_index
    cap = 9
    for c in (cap, 7, 5):
        try:
            counts, sizes = MO.all_derivations(g, s, c, limit=300_000)
            break
        except pytest.skip.Exception:
            counts = None
    if counts is None:
        pytest.skip("too many derivations to enumerate")
    lawP = np.exp(counts @ np.log(inst.P))
    lawE = np.exp(counts @ np.log(e.probabilities.array))
    assert np.allclose(lawE, lawP**beta / Y[s], rtol=1e-6)
    assert lawE.sum() <= 1.0 + 1e-9
    if inst.rho == 0.0:  # the acyclic grammar: all derivations enumerated, total mass one
        assert lawE.sum() == pytest.approx(1.0, abs=1e-9)


def test_beta_one_is_the_base_and_the_law_is_charge_free(grammar):
    g = grammar
    inst = make(g, 5, 0.8)
    p = inst.priced()
    e1 = p.escort(1.0)
    assert np.allclose(e1.probabilities.array, inst.P, rtol=1e-7)
    assert np.allclose(e1.shares.array, inst.m, rtol=1e-6)
    rng = np.random.default_rng(1)
    laws, shares = [], []
    for k in range(2):
        gam = O.random_charge(g, rng, 0.1, 10)
        base = g.import_probabilities(O.law_dict(g, inst.P), charge=gam)
        e = base.escort(2.0)
        laws.append(e.probabilities.array)
        shares.append(e.shares.array)
        assert np.allclose(e.shares.array, O.read_off(g, gam, own_escort_rows(g, inst.P, 2.0)[0]), rtol=1e-6)
    assert np.allclose(laws[0], laws[1], rtol=1e-8)  # one law, whatever the charge it was read at
    assert not np.allclose(shares[0], shares[1], rtol=1e-3) or len(g.productions) == len(g.n)  # its shares are charge-specific


def _branching(g):
    """A branching cyclic component somewhere: the only shape with a positive abscissa of convergence (a linear or acyclic reach has
    p(n) <= poly(n) derivations per size... i.e. discovery exponent 0)."""
    return any(kind == "branching" for _, kind in O.components(g))


@pytest.mark.parametrize("seed", range(2))
def test_the_discovery_exponent_is_the_abscissa(grammar, seed):
    g = grammar
    inst = make(g, seed + 1, 0.8)
    p = inst.priced()
    gs = p.discovery_exponent()
    if not _branching(g):
        # acyclic or linear reach: the abscissa is at zero and every beta > 0 has an escort. At beta <= 0 a linear
        # (cyclic) reach has none (infinitely many derivations, each of weight >= 1: my powered sum diverges); on an
        # acyclic reach the beta = 0 escort EXISTS (II.38(e); PricedGrammars.Book.ChapterII.escort_certificate_order_zero, PricedGrammars.Book.ChapterII.escort_certificate) - the guarantee claims only
        # beta above the abscissa, so the library may refuse it there, and the test asserts refusal on linear reaches only.
        assert gs == pytest.approx(0.0, abs=1e-9)
        assert np.allclose(p.escort(0.05).probabilities.array, own_escort_rows(g, inst.P, 0.05)[0], rtol=1e-6)
        if any(kind == "linear" for _, kind in O.components(g)):
            assert MO.powered_sums_iter(g, inst.P, 0.0, maxit=3000)[1] != "finite"
            for b in (0.0, -1.0):
                with pytest.raises((scfg.Refused, scfg.InvalidArgument)):
                    p.escort(b)
        else:
            assert MO.powered_sums_iter(g, inst.P, 0.0)[1] == "finite"  # the beta = 0 escort exists (II.38(e), PricedGrammars.Book.ChapterII.escort_certificate)
        return
    assert gs > 0
    assert MO.powered_sums_iter(g, inst.P, gs * 1.05)[1] == "finite"
    assert MO.powered_sums_iter(g, inst.P, gs * 0.95)[1] != "finite"
    for b in (gs, gs * 0.9, gs * 0.5, gs * 0.99):
        with pytest.raises(scfg.Refused) as ei:
            p.escort(b)
        assert f"{gs:.6g}"[:5] in str(ei.value)  # the message names the abscissa
    # the radius climbs toward one as beta falls onto the abscissa
    rhos = []
    for d in (1.0, 0.3, 0.1, 0.03):
        beta = gs + d * (1.0 - gs) if gs < 1 else gs + d
        Q, _ = own_escort_rows(g, inst.P, beta)
        rhos.append(O.rho(O.mean_matrix(g, Q)))
    assert all(rhos[i + 1] > rhos[i] - 1e-12 for i in range(3)) and rhos[-1] < 1.0, rhos
    assert rhos[-1] > rhos[0]


def test_square_root_sampling_is_admitted_exactly_below_one_half(grammar):
    g = grammar
    tested = 0
    for seed in range(4):
        inst = make(g, seed + 10, 0.9)
        p = inst.priced()
        gs = p.discovery_exponent()
        if abs(gs - 0.5) < 0.03:
            continue
        tested += 1
        if gs < 0.5:
            e = p.escort(0.5)
            assert L.own_rho_of_priced(e)[0] < 1.0
            assert MO.powered_sums_iter(g, inst.P, 0.5)[1] == "finite"
        else:
            with pytest.raises(scfg.Refused):
                p.escort(0.5)
            assert MO.powered_sums_iter(g, inst.P, 0.5)[1] != "finite"
    if not tested:
        pytest.skip("every instance within 3 % of the abscissa of convergence")


def test_large_beta_concentrates_on_the_most_probable_derivation(grammar):
    g = grammar
    inst = make(g, 6, 0.8)
    p = inst.priced()
    x = MO.max_prob(g, inst.P)[g.start_index]
    probs = []
    for beta in (2.0, 5.0, 10.0, 30.0):
        Y, st = MO.powered_sums_iter(g, inst.P, beta)
        assert st == "finite"
        probs.append(x**beta / Y[g.start_index])
        e = p.escort(beta)
        assert L.own_rho_of_priced(e)[0] < 1.0
    assert all(probs[i + 1] >= probs[i] - 1e-12 for i in range(3))


@pytest.mark.parametrize("q", [0.2, 0.5, 0.8])
@pytest.mark.parametrize("beta", [1.5, 2.0, 3.0])
def test_witness_not_the_rowwise_power(q, beta):
    g = scfg.Grammar.from_text('S -> S | "e"')
    base = g.import_probabilities({"S": [q, 1 - q]})
    e = base.escort(beta)
    Yclosed = (1 - q) ** beta / (1 - q**beta)
    brute = sum((q**k * (1 - q)) ** beta for k in range(4000))  # sum over the derivations stay^k, exit
    assert brute == pytest.approx(Yclosed, rel=1e-12)
    assert e.probability("S", 0) == pytest.approx(q**beta, rel=1e-9)
    rowwise = q**beta / (q**beta + (1 - q) ** beta)
    assert abs(e.probability("S", 0) - rowwise) > 1e-3
    # and it is not the share softmax at temperature 1/beta either
    t = base.temper(1.0 / beta)
    assert abs(t.probability("S", 0) - e.probability("S", 0)) > 1e-4
    assert L.own_rho_of_priced(e)[0] < 1.0


def test_witness_numbers_at_one_half_beta_two():
    g = scfg.Grammar.from_text('S -> S | "e"')
    e = g.import_probabilities({"S": [0.5, 0.5]}).escort(2.0)
    assert e.probability("S", 0) == pytest.approx(0.25, abs=1e-12)  # against 1/2 row-wise


def _my_tree_operator(g, log_w, log_b):
    ch = MO.n_children(g)
    out = np.zeros(len(g.n))
    for p in range(len(g.productions)):
        out[g.prod_rule[p]] += np.exp(log_w[p] + sum(log_b[S] for S in ch[p]))
    return out


@pytest.mark.parametrize("seed", range(2))
def test_admission_certificate_above_the_abscissa_and_its_converse(grammar, seed):
    from scfg.moves import escort_certificate
    g = grammar
    inst = make(g, seed + 3, 0.8)
    p = inst.priced()
    gs = p.discovery_exponent()
    betas = (gs + 0.05, gs + 0.3, 1.0, 2.0) if gs > 0 else (0.05, 1.0, 2.0)
    for beta in betas:
        c = escort_certificate(p, beta)
        assert c.x > 1 and c.check_slack >= 0
        T = _my_tree_operator(g, np.log(c.x) + beta * np.log(inst.P), c.log_b)
        assert np.all(np.exp(c.log_b) * (1 + 1e-12) >= T)                    # T_{x P^beta}(b) <= b
        Y, status = MO.powered_sums_iter(g, inst.P, beta)
        assert status == "finite" and np.all(np.exp(c.log_b) * (1 + 1e-12) >= Y)
    if gs > 0:
        for beta in (0.9 * gs, gs - 0.02):
            with pytest.raises(scfg.Refused):
                escort_certificate(p, beta)
            assert MO.powered_sums_iter(g, inst.P, beta)[1] != "finite"


def test_admission_certificate_at_beta_zero_on_an_acyclic_reach():
    """II.38(e)'s witness that beta > 0 cannot be dropped: on an acyclic reach beta* = 0 and beta = 0 admits a certificate
    (b bounds the number of derivations, here 2 from S); on a cyclic reach beta = 0 has none."""
    from scfg.moves import escort_certificate
    g = scfg.Grammar.from_text('S -> A B\nA -> "a" | "b"\nB -> "c"')
    c = escort_certificate(g.price(), 0.0)
    assert c.x > 1 and np.exp(c.log_b[0]) >= 2.0
    assert np.all(_my_tree_operator(g, np.full(4, np.log(c.x)), c.log_b) <= np.exp(c.log_b) * (1 + 1e-12))
    with pytest.raises(scfg.Refused):
        escort_certificate(scfg.Grammar.from_text('S -> S S | "a"').price(), 0.0)
