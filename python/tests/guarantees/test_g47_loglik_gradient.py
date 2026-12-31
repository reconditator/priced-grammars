"""G47 -- the log-likelihood gradient in share logits: one adjoint solve, Fisher's identity, every step safe, a smooth model.

Guarantee G47 (quoted):

    "Tuning in share coordinates: gradients of the solved charge with respect to shares run through the
    adjoint of the solver Jacobian … A model of the share logits continuously differentiable in its parameters
    to some order gives a priced law as smooth in them, every value a share vector that prices safely, with the chain
    rule; where the model is differentiable the gradient of the log-likelihood in the parameters is the model's
    Jacobian, transposed, applied to the gradient in the share logits (VI.42(d))."

The quote's second sentence is VI.42(d); G47's entry has no sentence for VI.42(a)-(c), and the nearest is its first
sentence (quoted first): the gradient of the solved charge through the adjoint, which (a)'s adjoint part is.
Chapter 11, VI.42 (registry key; the cut arm by clause (C)):
  (a) `∂LL_cnt/∂η_q = [cnt(q) − cnt(R)·σ(η)_q/n_R] + P(q|R)(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹ ld)(R)`, the sum over each rule zero
      -- `test_logit_gradient_against_finite_differences_and_the_closed_form`, `test_cut_arm_logit_gradient`;
  (b) at observation data the gradient of the fit `ln L` is (a) at the E-step counts (Fisher's identity in shares)
      -- `test_fit_gradient_is_fishers_identity`, `test_fit_gradient_on_sentences`;
  (c) every logit vector is a share vector whose law is safe; every iterate of a step rule in `η` is safe
      -- `test_every_logit_vector_prices_safely`, `test_logit_ascent_iterates_are_safe`;
  (d) the derivative of `ι ↦ P_{γ,σ(η(ι))}` is `Dη(ι)` composed with the rows' derivative in `η`, every value a share
      vector that prices safely, and the parameter gradient of `LL_cnt(η(ι))` is `Dη(ι)ᵀ` applied to (a)
      -- `test_smooth_model_chain_rule`, `test_rows_jacobian_against_finite_differences`.
Lean: `PricedGrammars.Book.ChapterVI.cutIf_countLogLik_logitGradient`,
`PricedGrammars.Book.ChapterVI.hasDerivAt_log_emLikelihoodAt_logitGradient`,
`PricedGrammars.Book.ChapterVI.softmaxShare_isShareVector_pricesSafely`,
`PricedGrammars.Book.ChapterVI.contDiff_drawnChart_softmaxShare_comp`,
`PricedGrammars.Book.ChapterVI.fderiv_sum_mul_log_drawnChart_comp`.
Public entry: `scfg.moves.likelihood` (`count_log_likelihood`, `loglik_gradient`, `fit_gradient`, `rows_jacobian`,
`model_gradient`); (c) through `scfg.moves.softmax_shares`.

Coverage: every battery shape, at four charge families through `charge.resolve` (the step charge, the unit charge, a
random fixed charge, the Diversity charge — a component family, priced on its cut skeleton: the cut arm), at random
shares; counts nonnegative and signed (the statement carries no sign condition on `cnt`).

Oracles (independent): `oracle.py`'s own harmonic fixed point and pricing output, its own cut skeleton (`l4oracle`), my
own solver Jacobian and adjoint solve (`l3oracle.solver_jacobian`, `numpy.linalg.solve`), my own log-likelihood of the
rows, central finite differences of it along the logits at shares `σ(η ± h e_q)` (my own softmax), my own sampler of
derivations (`l3oracle.draw_corpus`) and my own E-step and fit of observation data (`l3oracle.Obs`), my own spectral
radius for safety.
NOT CHECKED: (d)'s smoothness to every order (a property of the maps, not a number: only the first derivative is
compared, by finite differences); (c)'s "every point a step rule produces" beyond the logit vectors drawn here (random
logits at spread 4 and gradient-ascent iterates; logits whose shares underflow a double are refused by `softmax_shares`,
not priced).
"""

import zlib

import l3oracle as L
import l4oracle as L4
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import charge
from scfg.errors import InvalidArgument
from scfg.families.diversity import DiversityCharge
from scfg.moves import likelihood as LK
from scfg.moves import softmax_shares

FULL = ("step", "unit", "fixed")
H = 1e-6


def charge_spec(g, kind, seed=0):
    rng = np.random.default_rng([seed, 47, zlib.crc32(g.to_text().encode())])
    return {"step": None, "unit": scfg.UnitCharge(), "fixed": O.random_charge(g, rng, 0.2, 5.0),
            "diversity": DiversityCharge()}[kind]


def instance(g, kind, seed, spread=0.8):
    """(pricing, gamma, m, skeleton of the oracle): the charge through `charge.resolve`, random shares."""
    rng = np.random.default_rng([seed, 4742, zlib.crc32(g.to_text().encode())])
    m = O.random_shares(g, rng, spread)
    spec = charge_spec(g, kind, seed)
    gamma = np.asarray(charge.resolve(spec, g).values, dtype=float)
    p = g.price(charge=spec, shares=m)
    go = L4.cut_grammar(g) if kind == "diversity" else g
    assert p.cut == (kind == "diversity")
    return p, gamma, m, go


def own_softmax(g, eta):
    w = np.exp(eta - eta.max())
    tot = np.bincount(g.prod_rule, w, minlength=len(g.n))
    return g.n[g.prod_rule] * w / tot[g.prod_rule]


def own_rows(go, gamma, m):
    gbar = O.solve_fixed_point(go, gamma, m)
    return O.output(go, gamma, m, gbar)


def own_ll(go, gamma, cnt, eta):
    P, _ = own_rows(go, gamma, own_softmax(go, eta))
    return float(cnt @ np.log(P))


def fd_gradient(f, x, h=H):
    return np.array([(f(x + h * e) - f(x - h * e)) / (2 * h) for e in np.eye(len(x))])


def own_closed_form(go, gamma, m, cnt):
    """VI.42(a)'s right side by my own solve, solver Jacobian and adjoint solve."""
    gbar = O.solve_fixed_point(go, gamma, m)
    P, through = O.output(go, gamma, m, gbar)
    r = go.prod_rule
    mass = np.bincount(r, cnt, minlength=len(go.n))
    ld = mass / gbar - go.C.T @ (cnt / through)
    J = L.solver_jacobian(go, gamma, m, gbar)
    u = np.linalg.solve((np.eye(len(go.n)) - J).T, ld)
    return cnt - mass[r] * m / go.n[r] + P * (through - gbar[r]) * u[r]


def counts(g, rng, signed):
    return rng.normal(0.0, 3.0, len(g.productions)) if signed else rng.uniform(0.0, 5.0, len(g.productions))


def safe_by_own(go, gamma, m):
    """σ is a share vector (positive, summing to n_R) and its pricing output is proper and subcritical (my own)."""
    tot = np.bincount(go.prod_rule, m, minlength=len(go.n))
    assert np.all(m > 0) and np.allclose(tot, go.n, rtol=1e-12)
    P, _ = own_rows(go, gamma, m)
    assert np.allclose(np.bincount(go.prod_rule, P, minlength=len(go.n)), 1.0, atol=1e-12)
    assert O.rho(O.mean_matrix(go, P)) < 1.0


# ------------------------------------------------------------------------------------------------- VI.42(a)
@pytest.mark.parametrize("kind", FULL)
@pytest.mark.parametrize("signed", [False, True], ids=["counts", "signed"])
def test_logit_gradient_against_finite_differences_and_the_closed_form(grammar, kind, signed):
    """VI.42(a): `loglik_gradient` equals central differences of my own `LL_cnt` along each logit (at the shares
    `σ(η ± h e_q)`, re-solved by my own solver) and my own closed form (one adjoint solve with my own `J`); per-rule
    sums vanish (the gauge); `count_log_likelihood` is my own `Σ cnt ln P`."""
    g = grammar
    p, gamma, m, go = instance(g, kind, 0)
    rng = np.random.default_rng([1, len(g.productions), signed])
    cnt = counts(g, rng, signed)
    got = LK.loglik_gradient(p, cnt).array
    eta = np.log(m / g.n[g.prod_rule])
    fd = fd_gradient(lambda e: own_ll(go, gamma, cnt, e), eta)
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(got - fd)) < 1e-6 * scale + 1e-8, np.max(np.abs(got - fd)) / scale
    want = own_closed_form(go, gamma, m, cnt)
    assert np.max(np.abs(got - want)) < 1e-9 * scale + 1e-12
    assert np.allclose(np.bincount(g.prod_rule, got, minlength=len(g.n)), 0.0, atol=1e-9 * scale)
    P, _ = own_rows(go, gamma, m)
    assert LK.count_log_likelihood(p, cnt) == pytest.approx(float(cnt @ np.log(P)), rel=1e-10, abs=1e-10)
    by_key = {pr.key: float(c) for pr, c in zip(g.productions, cnt)}
    assert np.allclose(LK.loglik_gradient(p, by_key).array, got, rtol=0, atol=1e-12 * scale)


@pytest.mark.parametrize("seed", range(2))
def test_cut_arm_logit_gradient(grammar, seed):
    """VI.42(a) by clause (C): at a cut pricing (the Diversity charge, frozen) the gradient is the closed form on the cut
    skeleton (my own `G_cut`, its solve, its solver Jacobian), equal to central differences of my own cut log-likelihood
    of the drawn rows; the package's rows are my own cut rows; per-rule sums vanish."""
    g = grammar
    p, gamma, m, go = instance(g, "diversity", seed)
    P, _ = own_rows(go, gamma, m)
    assert O.rel(p.probabilities.array, P) < 1e-10
    cnt = counts(g, np.random.default_rng([seed, 9]), seed == 1)
    got = LK.loglik_gradient(p, cnt).array
    eta = np.log(m / g.n[g.prod_rule])
    fd = fd_gradient(lambda e: own_ll(go, gamma, cnt, e), eta)
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(got - fd)) < 1e-6 * scale + 1e-8
    assert np.max(np.abs(got - own_closed_form(go, gamma, m, cnt))) < 1e-9 * scale + 1e-12
    assert np.allclose(np.bincount(g.prod_rule, got, minlength=len(g.n)), 0.0, atol=1e-9 * scale)


def test_counts_are_read_whole():
    """Inputs: a count vector of the wrong length or with a non-finite entry is refused (an `ScfgError`), and counts where a function is asked for."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    p = g.price()
    with pytest.raises(scfg.errors.ScfgError):
        LK.loglik_gradient(p, [1.0])
    with pytest.raises(InvalidArgument):
        LK.loglik_gradient(p, [1.0, np.nan])
    with pytest.raises(scfg.WrongType):
        LK.fit_gradient(p, [1.0, 2.0])


# ------------------------------------------------------------------------------------------------- VI.42(b)
def _observations(g, P, seed, n=6):
    """Observation data (VI.D11): `n` observations, each a set of 1-3 distinct derivations drawn by my own sampler
    (as production-count rows), with positive weights summing to one."""
    _, cnt, _ = L.draw_corpus(g, P, 3 * n, seed)
    rng = np.random.default_rng([seed, 11])
    items = []
    for i in range(n):
        rows = np.unique(cnt[3 * i:3 * i + int(rng.integers(1, 4))], axis=0)
        items.append((float(rng.uniform(0.5, 2.0)), rows))
    total = sum(a for a, _ in items)
    return [(a / total, C) for a, C in items]


def _own_fit(go, gamma, items, eta):
    P, _ = own_rows(go, gamma, own_softmax(go, eta))
    out = 0.0
    for a, C in items:
        lw = C @ np.log(P)
        mx = lw.max()
        out += a * (mx + np.log(np.exp(lw - mx).sum()))
    return out


def _own_estep(go, gamma, items):
    def counts_under(priced):
        P, _ = own_rows(go, gamma, priced.shares.array)
        N = np.zeros(len(go.productions))
        for a, C in items:
            lw = C @ np.log(P)
            q = np.exp(lw - lw.max())
            N += a * (q / q.sum()) @ C
        return N
    return counts_under


@pytest.mark.parametrize("kind", FULL + ("diversity",))
def test_fit_gradient_is_fishers_identity(grammar, kind):
    """VI.42(b): for observation data (sets of complete derivations, weighted), `fit_gradient` with my own E-step count
    function equals central differences of my own fit `Σ_i α_i ln P(O_i)` along each logit (Fisher's identity in
    shares); on the cut arm the fit, the E-step and the differences are of the drawn rows on my own cut skeleton."""
    g = grammar
    p, gamma, m, go = instance(g, kind, 2)
    P, _ = own_rows(go, gamma, m)
    items = _observations(g, P, 5)
    estep = _own_estep(go, gamma, items)
    got = LK.fit_gradient(p, estep).array
    eta = np.log(m / g.n[g.prod_rule])
    fd = fd_gradient(lambda e: _own_fit(go, gamma, items, e), eta)
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(got - fd)) < 1e-6 * scale + 1e-8, np.max(np.abs(got - fd)) / scale
    # the E-step counts are not the counts of any one derivation: the identity is not (a) at a complete corpus
    assert any(len(C) > 1 for _, C in items)


@pytest.mark.parametrize("name", ["right_linear", "mutual", "expression", "tangled"])
def test_fit_gradient_on_sentences(name):
    """VI.42(b) at the package's own E-step for strings (`parse_by_theorem.sentence_counts`, the span route): the
    gradient at its counts equals central differences, along each logit, of its own fit `Σ_i ω_i ln P(w_i)` (the
    pricing at `σ(η ± h e_q)`, re-solved)."""
    import grammars as G
    from scfg import parse_by_theorem

    g = getattr(G, name)()
    p, gamma, m, _ = instance(g, "fixed", 3)
    sentences = [d.tokens for d in p.sample(4, seed=np.random.default_rng(17))]
    f = parse_by_theorem.sentence_counts(sentences)
    got = LK.fit_gradient(p, f).array
    eta = np.log(m / g.n[g.prod_rule])
    fd = fd_gradient(lambda e: f.log_fit(g.price(charge=gamma, shares=own_softmax(g, e))), eta, h=1e-5)
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(got - fd)) < 1e-5 * scale + 1e-8, np.max(np.abs(got - fd)) / scale


# ------------------------------------------------------------------------------------------------- VI.42(c)
@pytest.mark.parametrize("kind", FULL + ("diversity",))
def test_every_logit_vector_prices_safely(grammar, kind):
    """VI.42(c), VI.18: at random logits of spread 4 (shares far from equal), `softmax_shares` is a share vector, and my
    own pricing output there (on my own cut skeleton for the Diversity charge) is proper and subcritical."""
    g = grammar
    _, gamma, _, go = instance(g, kind, 4)
    rng = np.random.default_rng([4, len(g.productions)])
    for _ in range(5):
        eta = rng.normal(0.0, 4.0, len(g.productions))
        m = softmax_shares(g, eta)
        assert np.allclose(m, own_softmax(g, eta), rtol=1e-12)
        safe_by_own(go, gamma, m)


@pytest.mark.parametrize("kind", ("step", "diversity"))
def test_logit_ascent_iterates_are_safe(grammar, kind):
    """VI.42(c): ten fixed-length steps along `loglik_gradient` (the counts of a corpus drawn by my own sampler from
    another law): every iterate is a share vector whose pricing is safe by my own oracle. VI.42(c) gives ascent for a
    short enough step only, so none is asserted at this fixed length."""
    g = grammar
    p, gamma, m, go = instance(g, kind, 5)
    Ptrue, _ = own_rows(go, gamma, O.random_shares(g, np.random.default_rng(6), 1.5))
    cnt = L.draw_corpus(g, Ptrue, 30, 7)[1].sum(axis=0)
    eta = np.log(m / g.n[g.prod_rule])
    for _ in range(10):
        grad = LK.loglik_gradient(p, cnt).array
        eta = eta + 0.5 * grad / (np.linalg.norm(grad) + 1e-300)
        p = scfg.moves.from_logits(p, eta)
        safe_by_own(go, gamma, p.shares.array)


# ------------------------------------------------------------------------------------------------- VI.42(d)
def _model(g, k, seed):
    """A smooth nonlinear model `η(ι) = A ι + b + 0.3 sin(B ι)` and its Jacobian, `k` parameters."""
    rng = np.random.default_rng([seed, 42, len(g.productions)])
    A, B = rng.normal(0, 0.7, (len(g.productions), k)), rng.normal(0, 1.0, (len(g.productions), k))
    b = rng.normal(0, 0.5, len(g.productions))

    def eta(x):
        return A @ x + b + 0.3 * np.sin(B @ x)

    def jac(x):
        return A + 0.3 * np.cos(B @ x)[:, None] * B

    return eta, jac


@pytest.mark.parametrize("kind", FULL + ("diversity",))
def test_smooth_model_chain_rule(grammar, kind):
    """VI.42(d): for a smooth nonlinear model of 3 parameters, (i) `model_gradient` equals central differences of my own
    `LL_cnt(η(ι))` in the parameters; (ii) `rows_jacobian @ Dη(ι)` equals central differences of my own rows
    `P_{γ,σ(η(ι))}` in the parameters; (iii) every `σ(η(ι))` met is a share vector that prices safely (my own)."""
    g = grammar
    _, gamma, _, go = instance(g, kind, 8)
    spec = charge_spec(g, kind, 8)
    eta, jac = _model(g, 3, 8)
    x = np.array([0.2, -0.4, 0.7])
    p = g.price(charge=spec, shares=softmax_shares(g, eta(x)))
    cnt = counts(g, np.random.default_rng(12), False)
    got = LK.model_gradient(p, cnt, jac(x))
    fd = fd_gradient(lambda y: own_ll(go, gamma, cnt, eta(y)), x)
    scale = np.max(np.abs(fd)) + 1e-12
    assert got.shape == (3,)
    assert np.max(np.abs(got - fd)) < 1e-6 * scale + 1e-8
    rows = LK.rows_jacobian(p) @ jac(x)
    fd_rows = np.array([(own_rows(go, gamma, own_softmax(g, eta(x + H * e)))[0]
                         - own_rows(go, gamma, own_softmax(g, eta(x - H * e)))[0]) / (2 * H) for e in np.eye(3)]).T
    scale_r = np.max(np.abs(fd_rows)) + 1e-12
    assert np.max(np.abs(rows - fd_rows)) < 1e-6 * scale_r + 1e-9
    for y in (x, x + 1.0, x - 2.0):
        safe_by_own(go, gamma, softmax_shares(g, eta(y)))


@pytest.mark.parametrize("kind", ("unit", "diversity"))
def test_rows_jacobian_against_finite_differences(grammar, kind):
    """VI.42(d)'s inner derivative: `rows_jacobian` is the derivative of my own rows in each logit (central
    differences), and its columns sum to zero over every rule (the rows stay proper)."""
    g = grammar
    p, gamma, m, go = instance(g, kind, 9)
    D = LK.rows_jacobian(p)
    eta = np.log(m / g.n[g.prod_rule])
    fd = np.array([(own_rows(go, gamma, own_softmax(g, eta + H * e))[0]
                    - own_rows(go, gamma, own_softmax(g, eta - H * e))[0]) / (2 * H) for e in np.eye(len(eta))]).T
    scale = np.max(np.abs(fd)) + 1e-12
    assert np.max(np.abs(D - fd)) < 1e-6 * scale + 1e-9
    per_rule = np.array([D[g.prod_rule == R].sum(axis=0) for R in range(len(g.n))])
    assert np.allclose(per_rule, 0.0, atol=1e-9 * scale)


def test_model_jacobian_is_read_whole():
    """Inputs: a model Jacobian with the wrong number of rows or a non-finite entry is refused."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    p = g.price()
    assert LK.model_gradient(p, [1.0, 2.0], np.array([1.0, -1.0])).shape == (1,)
    with pytest.raises(InvalidArgument):
        LK.model_gradient(p, [1.0, 2.0], np.ones((3, 2)))
    with pytest.raises(InvalidArgument):
        LK.model_gradient(p, [1.0, 2.0], np.array([[np.inf], [0.0]]))
