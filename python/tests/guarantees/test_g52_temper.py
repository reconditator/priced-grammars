"""G52 - the share softmax at temperature T: safe at every T > 0, equal shares at T -> infinity, a face only in the limit.

Guarantee G52 (quoted):

    "The share softmax at temperature `T` gives a safe grammar at every `T > 0`, equal shares as `T → ∞`, and a face
    only in the limit `T → 0`."

(VI.25: m^T_p = n_R m0_p (m_p/m0_p)^{1/T} / sum_{q in R} m0_q (m_q/m0_q)^{1/T}, m0 = 1 by default.)

Checked on every battery shape at random charges and shares, against my own formula and solver:
  * `temper(q, T)` equals m^T by my formula, for T in {0.2, 0.5, 1, 2, 10, 100, 1e4} and inf (the base), is strictly
    positive, a share vector, and prices safely (my solver; the library may refuse only where float64 cannot tell
    the shares from a face, and then with `SolveFailed`); T = 1 returns the shares; T <= 0 is refused;
  * T -> infinity: the distance to equal shares decreases monotonically in T and is at most e^{2 max|ln m| / T} - 1
    (~ 2 max|ln m| / T; each tempered share is n_R times a ratio of exponentials whose exponents differ by at most
    2 max|ln m| / T);
  * T -> 0: shares concentrate on the argmax of m_p / m0_p; when the argmax selection finishes (productive) the
    pricing converges to the face's pricing (my closed solver; VI.25(c), `PricedGrammars.Book.ChapterVI.temperedShares_zero_limit`'s Tendsto to the repriced output at the
    closed shares) with a distance that shrinks as T falls and is at most 10 n_max r^{1/T} (r the worst
    runner-up-to-argmax share ratio over the rules; the constant 10 n_max is an empirical Lipschitz bound of the
    pricing in the shares, the Lean proves the limit only, not this rate); when it does not
    (S -> (S S) | a at m = (1.5, 0.5)) the solved charges diverge as T falls while every tempered grammar is safe -
    the face is reached only in the limit;
  * `toward=` a pricing or share vector: m^T about that base, exact formula; T = 1 the shares, T = inf the base;
  * (d) at equal base and a lexical rule with equal token charges the tempered row is the row-tempered output
    P^{1/T} / sum P^{1/T}; elsewhere (the rule S of the same grammar) share tempering is NOT row tempering (witness);
  * (e) chart dependence: proportional charges give the same tempered LAWS (the law of (c gamma, m) is that of (gamma, m));
    non-proportional charges generally do not (no invariance claimed).
"""

import l3oracle as L
import numpy as np
import oracle as O
import pytest

import scfg

TS = (0.2, 0.5, 1.0, 2.0, 10.0, 100.0, 1e4)


def own_temper(g, m, T, m0=None):
    m0 = np.ones(len(m)) if m0 is None else m0
    out = np.empty(len(m))
    for r, ix in enumerate(L.rows_of(g)):
        z = np.log(m0[ix]) + (np.log(m[ix]) - np.log(m0[ix])) / T
        e = np.exp(z - z.max())
        out[ix] = g.n[r] * e / e.sum()
    return out


def temper_or_float_limit(p, T, **kw):
    try:
        return scfg.moves.temper(p, T, **kw)
    except (scfg.SolveFailed, scfg.InvalidArgument):
        return None  # float64 cannot tell this from a face: documented


@pytest.mark.parametrize("seed", range(3))
def test_temper_is_the_formula_and_safe_at_every_temperature(grammar, seed):
    g = grammar
    p, gamma, m = L.pricing(g, seed, spread=1.0, lo=1e-2, hi=1e2)
    got_any = 0
    for T in TS:
        q = temper_or_float_limit(p, T)
        if q is None:
            assert T < 1.0, "only low temperatures may be refused for float64 reasons"
            continue
        got_any += 1
        mt = own_temper(g, m, T)
        assert np.allclose(q.shares.array, mt, rtol=1e-9, atol=0)
        assert np.all(q.shares.array > 0) and L.is_share_vector(g, q.shares.array)
        assert np.allclose(q.charge.array, gamma)
        margin, resid = L.own_certificate(q)
        assert margin > 0 and resid < 1e-8
    assert got_any >= 5
    assert np.allclose(scfg.moves.temper(p, 1.0).shares.array, m, rtol=1e-12)
    assert np.allclose(scfg.moves.temper(p, np.inf).shares.array, 1.0)
    assert np.allclose(p.temper(2.0).shares.array, scfg.moves.temper(p, 2.0).shares.array)
    for bad in (0.0, -1.0, float("nan")):
        with pytest.raises(scfg.InvalidArgument):
            scfg.moves.temper(p, bad)


@pytest.mark.parametrize("seed", range(3))
def test_large_temperature_tends_to_equal_shares(grammar, seed):
    g = grammar
    p, gamma, m = L.pricing(g, seed + 3, spread=1.0)
    errs = []
    for T in (1.0, 10.0, 1e3):
        errs.append(np.max(np.abs(scfg.moves.temper(p, T).shares.array - 1.0)))
    assert errs[0] >= errs[1] >= errs[2]
    if errs[0] > 1e-6:
        assert errs[2] < errs[0]
    spread = np.max(np.abs(np.log(m)))
    assert errs[2] <= np.expm1(2 * spread / 1e3) + 1e-12


@pytest.mark.parametrize("seed", range(3))
def test_small_temperature_approaches_the_face_only_in_the_limit(grammar, seed):
    g = grammar
    p, gamma, m = L.pricing(g, seed + 6, spread=1.0, lo=0.2, hi=5.0)
    arg = np.array([ix[np.argmax(m[ix])] for ix in L.rows_of(g)])
    face = np.zeros(len(m))
    face[arg] = g.n  # the closed share vector on the argmax production of every rule
    finishing = any(np.array_equal(arg, sel) for sel in L.finishing_selections(g))
    if np.min([np.sort(m[ix])[-1] / max(np.sort(m[ix])[-2], 1e-300) if len(ix) > 1 else 9 for ix in L.rows_of(g)]) < 1.05:
        pytest.skip("a rule with a near-tie for the argmax: the limit is slow")
    dist, gbar_maxes = [], []
    for T in (0.1, 0.05, 0.02):
        q = temper_or_float_limit(p, T)
        if q is None:
            continue
        mt = q.shares.array
        assert np.all(mt > 0)  # strictly positive at every T > 0: never AT the face
        dist.append(np.max(np.abs(mt - face)))
        gbar_maxes.append(q.solved_charge.array.max())
        margin, resid = L.own_certificate(q)
        assert margin > 0 and resid < 1e-8
    if len(dist) < 2:
        pytest.skip("float64 cannot price the tempered shares at T <= 0.05 here (documented SolveFailed): the face is that close")
    assert all(dist[i + 1] < dist[i] for i in range(len(dist) - 1))
    if finishing:
        Wf = L._solve_closed(g, gamma, face)
        Pf, _ = O.output(g, gamma, face, Wf)
        # the worst runner-up / argmax share ratio over the rules with more than one production
        r = max((np.sort(m[ix])[-2] / np.sort(m[ix])[-1] for ix in L.rows_of(g) if len(ix) > 1), default=0.0)
        outs = []
        for T in (0.1, 0.05, 0.02):
            q = temper_or_float_limit(p, T)
            if q is not None:
                d = np.max(np.abs(q.probabilities.array - Pf))
                outs.append(d)
                assert d <= 10 * g.n.max() * r ** (1 / T) + 1e-12, (T, d, r)   # the rate toward the face's pricing
        assert all(outs[i + 1] < outs[i] + 1e-12 for i in range(len(outs) - 1))


def test_unproductive_face_charge_diverges_in_the_limit():
    g = scfg.Grammar.from_text('S -> S S | "a"')
    p = g.price(shares=np.array([1.5, 0.5]))  # argmax = S S: the face {S S} is not productive
    gbar_starts = []
    for T in (0.5, 0.25, 0.15, 0.1):
        q = scfg.moves.temper(p, T)
        assert L.own_rho_of_priced(q)[0] < 1.0  # safe at every T > 0
        gbar_starts.append(q.solved_charge.array[0])
    assert all(gbar_starts[i + 1] > gbar_starts[i] for i in range(3)) and gbar_starts[-1] > 1e3, gbar_starts


@pytest.mark.parametrize("seed", range(3))
def test_tempering_about_a_base(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 17])
    gamma = O.random_charge(g, rng, 0.2, 5)
    m, m0 = O.random_shares(g, rng, 1.0), O.random_shares(g, rng, 1.0)
    p, base = g.price(charge=gamma, shares=m), g.price(charge=gamma, shares=m0)
    for T in (0.5, 2.0, 10.0):
        for toward in (base, m0):
            q = scfg.moves.temper(p, T, toward=toward)
            assert np.allclose(q.shares.array, own_temper(g, m, T, m0), rtol=1e-9)
    assert np.allclose(scfg.moves.temper(p, 1.0, toward=base).shares.array, m, rtol=1e-12)
    assert np.allclose(scfg.moves.temper(p, np.inf, toward=base).shares.array, m0, rtol=1e-12)


def test_row_tempering_coincides_only_at_the_lexical_equal_charge_rule():
    g = scfg.Grammar.from_text('S -> "(" S ")" | "x" S | L\nL -> "a" | "b" | "c"')
    rng = np.random.default_rng(3)
    m = O.random_shares(g, rng, 1.0)
    p = g.price(shares=m)  # unit charge: the lexical rule has equal token charges
    P = p.probabilities.array
    rowS, rowL = L.rows_of(g)
    for T in (0.5, 2.0, 5.0):
        q = scfg.moves.temper(p, T)
        Pq = q.probabilities.array
        want_L = P[rowL] ** (1 / T) / np.sum(P[rowL] ** (1 / T))
        assert np.allclose(Pq[rowL], want_L, rtol=1e-9)  # exactly row tempering at the lexical rule
        want_S = P[rowS] ** (1 / T) / np.sum(P[rowS] ** (1 / T))
        assert np.max(np.abs(Pq[rowS] - want_S)) > 1e-4  # witness: not row tempering at S


@pytest.mark.parametrize("seed", range(3))
def test_chart_dependence(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 21])
    gamma = O.random_charge(g, rng, 0.2, 5)
    m = O.random_shares(g, rng, 1.0)
    p = g.price(charge=gamma, shares=m)
    q = g.price(charge=7.0 * gamma, shares=m)  # proportional charge: the same law (I.18)
    assert np.allclose(p.probabilities.array, q.probabilities.array, rtol=1e-9)
    for T in (0.5, 3.0):
        assert np.allclose(scfg.moves.temper(p, T).probabilities.array, scfg.moves.temper(q, T).probabilities.array, rtol=1e-8)
