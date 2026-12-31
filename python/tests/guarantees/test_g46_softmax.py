"""G46 - share softmax: every real parameter vector gives a subcritical grammar; the gauge is exactly the per-rule shifts.

Guarantee G46 (quoted):

    "Share softmax: every real parameter vector gives a subcritical grammar, and every share vector, so every proper,
    strictly positive and subcritical law, is reached; the gauge is exactly the per-rule shifts."

(VI.18; sigma(eta)_p = n_R e^{eta_p} / sum_{q in R} e^{eta_q}.)

Checked, on every battery shape at random charges (1e-3..1e3):
  * `softmax_shares` is my own sigma (rows sum to n_R, entries > 0), from arrays and from `{rule: [...]}`, also at
    logits of scale 30, 100 and 300 (no overflow);
  * every real logit vector prices to a proper, strictly positive, subcritical grammar: scales 0.5-5 are required
    to price and are judged by my own solver; at scales 15, 50 and 400 the logit gaps reach 30-1000 and the shares
    are indistinguishable from a face in float64, so the library may refuse with `SolveFailed` (its documented
    limit: the claim is for exact arithmetic). It must never return a grammar that fails my CERTIFICATE of its
    solved charges (my own operator's residual < 1e-8 at the library's Γ̄ and more than 100 times below the
    Collatz-Wielandt margin min d / max Γ̄ of I.13(c), and the Collatz-Wielandt ratio max (M Γ̄)/Γ̄ of my own mean
    matrix below one); a scale at which all three vectors are refused is SKIPPED, not passed. On the one-rule
    witness S -> (S S) | () gaps of 5, 10, 20 must price;
  * GAUGE: adding a constant to the logits of each rule changes neither the shares nor the law; a shift that is not
    constant on a rule changes that rule's output row (so the fibres of eta -> law are exactly the gauge orbits);
    `center_logits` returns the representative with sum e^eta = 1 per rule and the same shares; `to_logits` is that
    gauge representative of a pricing and `from_logits` inverts it (round trip exact);
  * SURJECTION onto the strictly positive subcritical laws: for random such laws Q (rejection from Dirichlet rows), the
    logits ln(m/n_R) of my own chart read-off price to exactly Q;
  * WITNESSES: the probability softmax reaches the critical rows (1/2, 1/2) on S -> (S S) | () (my own radius = 1 at
    equal logits) - it is no safe parametrisation - while the share softmax at the same logits is equal shares, with
    radius < 1; unnormalised shares are not share vectors and the library refuses them.
"""

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg


def own_row_softmax(g, eta):
    out = np.empty(len(eta))
    for r, ix in enumerate(L.rows_of(g)):
        e = np.exp(eta[ix] - eta[ix].max())
        out[ix] = g.n[r] * e / e.sum()
    return out


@pytest.mark.parametrize("scale", [1.0, 30.0, 300.0])
def test_softmax_is_sigma(grammar, scale):
    g = grammar
    rng = np.random.default_rng(1)
    eta = rng.normal(0, scale, len(g.productions))
    m = scfg.moves.softmax_shares(g, eta)
    assert np.allclose(m, own_row_softmax(g, eta), rtol=1e-12, atol=1e-300)
    assert L.is_share_vector(g, m) and np.all(m >= 0)
    d = {name: [float(eta[i]) for i in L.rows_of(g)[r]] for r, name in enumerate(g.rules)}
    assert np.allclose(scfg.moves.softmax_shares(g, d), m, rtol=1e-14, atol=0)


@pytest.mark.parametrize("scale", [0.5, 1.0, 3.0, 5.0])
@pytest.mark.parametrize("seed", range(3))
def test_every_real_vector_prices_safely(grammar, scale, seed):
    g = grammar
    rng = np.random.default_rng([seed, 5])
    p = g.price(charge=O.random_charge(g, rng, 1e-3, 1e3))
    eta = rng.normal(0, scale, len(g.productions))
    q = scfg.moves.from_logits(p, eta)
    assert np.allclose(q.shares.array, own_row_softmax(g, eta), rtol=1e-10)
    assert np.allclose(q.charge.array, p.charge.array)
    rho, P = L.own_rho_of_priced(q)  # my own solve
    assert rho < 1.0 and np.all(P > 0)


@pytest.mark.parametrize("scale", [15.0, 50.0, 400.0])
def test_extreme_vectors_never_return_a_supercritical_grammar(grammar, scale):
    g = grammar
    rng = np.random.default_rng(8)
    p = g.price()
    priced = 0
    for _ in range(3):
        eta = rng.normal(0, scale, len(g.productions))
        try:
            q = scfg.moves.from_logits(p, eta)
        except (scfg.SolveFailed, scfg.InvalidArgument):  # float64 limits, documented: a face is a limit, not a share vector
            continue
        priced += 1
        _certify_subcritical(q)
    if priced == 0:
        pytest.skip(f"the library refused all three logit vectors at scale {scale} (documented float64 limit)")


def _certify_subcritical(q):
    """My certificate that a returned pricing is subcritical: the residual of my operator at the library's Γ̄ is
    tiny AND well below the Collatz-Wielandt margin min d / max Γ̄ (with a residual r the margin certifies
    rho <= 1 - margin + O(r), so a margin below the residual certifies nothing), and the Collatz-Wielandt ratio
    max_R (M Γ̄)(R) / Γ̄(R) of my own mean matrix at the library's Γ̄, an upper bound on rho, is below one."""
    margin, resid = L.own_certificate(q)
    assert resid < 1e-8 and margin > 100 * resid, (margin, resid)
    gr = q.grammar
    gbar = q.solved_charge.array
    gamma, m = q.charge.array, q.shares.array
    P = m * gbar[gr.prod_rule] / (gr.n[gr.prod_rule] * O.through_of(gr, gamma, gbar))
    cw = np.max(O.mean_matrix(gr, P) @ gbar / gbar)
    assert cw < 1.0, cw


@pytest.mark.parametrize("seed", range(3))
def test_gauge_is_exactly_the_per_rule_shifts(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 6])
    gamma = O.random_charge(g, rng, 0.1, 10)
    p = g.price(charge=gamma)
    eta = rng.normal(0, 2, len(g.productions))
    shift = rng.normal(0, 5, len(g.rules))[g.prod_rule]
    a, b = scfg.moves.from_logits(p, eta), scfg.moves.from_logits(p, eta + shift)
    assert np.allclose(a.shares.array, b.shares.array, rtol=1e-12)
    assert np.allclose(a.probabilities.array, b.probabilities.array, rtol=1e-11)
    # a shift that is not constant on a rule changes that rule's row
    for r, ix in enumerate(L.rows_of(g)):
        if len(ix) < 2:
            continue
        e2 = eta.copy()
        e2[ix[0]] += 0.5
        c = scfg.moves.from_logits(p, e2)
        assert np.max(np.abs(c.probabilities.array[ix] - a.probabilities.array[ix])) > 1e-6
    # the centred representative: sum e^eta = 1 per rule, same shares
    ce = scfg.moves.center_logits(g, eta + shift)
    assert np.allclose(np.bincount(g.prod_rule, np.exp(ce), minlength=len(g.rules)), 1.0, atol=1e-12)
    assert np.allclose(scfg.moves.softmax_shares(g, ce), a.shares.array, rtol=1e-12)
    # to_logits is that representative; from_logits inverts it
    lg = np.asarray(scfg.moves.to_logits(a).array)
    assert np.allclose(np.bincount(g.prod_rule, np.exp(lg), minlength=len(g.rules)), 1.0, atol=1e-12)
    back = scfg.moves.from_logits(p, lg)
    assert np.allclose(back.shares.array, a.shares.array, rtol=1e-12)


@pytest.mark.parametrize("seed", range(4))
def test_surjection_onto_strictly_positive_subcritical_laws(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 12])
    Q = O.random_subcritical_law(g, rng)
    if Q is None:
        pytest.skip("no random subcritical law found by rejection on this shape")
    gamma = O.random_charge(g, rng, 0.1, 10)
    m = O.read_off(g, gamma, Q)
    assert m is not None and np.all(m > 0)
    eta = np.log(m / g.n[g.prod_rule])
    q = scfg.moves.from_logits(g.price(charge=gamma), eta)
    assert np.allclose(q.probabilities.array, Q, rtol=1e-7)


def test_witness_probability_softmax_is_critical_share_softmax_is_not():
    g = scfg.Grammar.from_text('S -> S S | ε')
    eta = np.zeros(2)
    prob_rows = np.exp(eta) / np.exp(eta).sum()  # the probability softmax at equal logits
    assert prob_rows == pytest.approx([0.5, 0.5])
    assert O.rho(O.mean_matrix(g, prob_rows)) == pytest.approx(1.0)  # critical: no finite expected size
    p = g.price()
    q = scfg.moves.from_logits(p, eta)
    assert q.shares.array == pytest.approx([1.0, 1.0])
    assert L.own_rho_of_priced(q)[0] < 1.0
    # and at every logit vector, however large: never reaches the face
    for e in (5.0, 10.0, 20.0):  # gaps the float64 solver can resolve: must price, subcritical
        _certify_subcritical(scfg.moves.from_logits(p, np.array([e, 0.0])))
    try:  # a gap of 40: Γ̄ ~ e^40, past float64; the library may refuse (documented) but never return a wrong grammar
        q = scfg.moves.from_logits(p, np.array([40.0, 0.0]))
    except scfg.SolveFailed:
        pass
    else:
        _certify_subcritical(q)


def test_unnormalised_shares_are_not_share_vectors():
    g = scfg.Grammar.from_text('S -> S S | ε')
    with pytest.raises(scfg.ScfgError):
        g.price(shares=np.array([2.0, 2.0]))  # unnormalised shares (not summing to n_R) can price supercritically (I.12(c))
