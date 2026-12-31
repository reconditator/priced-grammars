"""G3 -- the one visitation at any proper law; pointing is visitation.

Guarantee G3 (quoted):

    "The solved charge `Γ̄` is the expected charge of a derivation under the pricing output, and visitation is the Neumann
    series of its mean matrix; for a cut pricing drawn on the full grammar, `Γ̄` is the expectation over the piece
    inside each component, and the full-grammar expectation is read through the re-chart. Visitation is one object
    at every proper law, read at its true value (infinite included); where a derivation finishes with probability
    one, expected uses are visits times the row and the expectation of every nonnegative additive path statistic is
    visits times the row expectations, and at a subcritical law the same holds for every signed statistic."

Guarantee G3: the solved charge `Γ̄` is the expected charge of a derivation, and visitation is the Neumann series of
the mean matrix (quoted in full in `test_g03_expected_charge.py`).

Chapter 4: II.42 (one visitation: (a) true values at every proper law, (b) uses are visits times the row when the
law finishes, (c) the subcritical reading, (d) witnesses), II.43(a) (the additive contract at `f ≥ 0`), II.41(b),
(c) (the pointed law; a uniform node of a drawn derivation). Lean (`PricedGrammars.Book.ChapterII`): the theorems of
II.42(b), (c) and its witnesses, II.43(a), II.41(b), (c) and II.41(c)'s witness.

Oracles (independent): my own finishing probabilities `q = F(q)` by plain iteration from zero, and the marked
system `W_R = (I − J)^{-1}(𝟙_R q_R)` (the mass of the complete derivations with a marked `R`-node, `J` the Jacobian
of `F` at `q`), solved densely here — the true sums of II.42(a) by a route that never forms the conditioned law;
my own visitation iteration (`moracle.visits_oracle`) at subcritical laws; seeded draws for the uniform-node law.
Checked on every battery shape at random laws: subcritical (a pricing output), and supercritical rows (each row
sharpened toward its stays) where the shape allows.
"""

import math

import moracle as X
import numpy as np
import oracle as O
import pytest

from scfg import measure


def finishing_oracle(g, Q, iters=200000):
    C = g.C_sparse.toarray()
    q = np.zeros(len(g.rules))
    for _ in range(iters):
        new = np.bincount(g.prod_rule, Q * np.prod(q[None, :] ** C, axis=1), minlength=len(g.rules))
        if np.max(np.abs(new - q)) < 1e-16:
            return new
        q = new
    return q


def marked_oracle(g, Q, s):
    """`v_s(R) = Σ_τ Q(τ) N_R(τ)` over complete derivations, by the marked system at my own `q`."""
    C = g.C_sparse.toarray()
    q = finishing_oracle(g, Q)
    n = len(g.rules)
    J = np.zeros((n, n))
    for p, R in enumerate(g.prod_rule):
        for S in range(n):
            if C[p, S]:
                rest = C[p].copy()
                rest[S] -= 1
                J[R, S] += Q[p] * C[p, S] * np.prod(q ** rest)
    W = np.linalg.solve(np.eye(n) - J, np.diag(q))  # column R: the marked masses from every rule
    return W[s], q


def test_subcritical_reading_is_the_neumann_visitation(grammar):
    """II.42(c): at a pricing output, `law_visits` is my own visitation and `uses = visits × row` (II.42(b))."""
    I = X.make(grammar, 1, rho_max=0.9)
    p = I.priced()
    s = grammar.start_index
    lv = measure.law_visits(p)
    assert np.allclose(lv.visits.array, X.visits_oracle(grammar, I.M, s), rtol=1e-10)
    assert np.allclose(lv.uses.array, lv.visits.array[grammar.prod_rule] * I.P, rtol=1e-10)
    table = O.law_dict(grammar, I.P)
    assert np.allclose(measure.law_visits(grammar, table).visits.array, lv.visits.array, rtol=1e-9)


def test_supercritical_laws_read_at_their_true_values(grammar):
    """II.42(a): at a supercritical law the visits are the true sums over the complete derivations (my marked
    system), and II.43(a) at `f ≡ 1` is their total; (b) fails exactly as the finishing probability says."""
    C = grammar.C_sparse.toarray()
    stay = C.sum(axis=1) >= 2
    if not stay.any():
        return
    rng = np.random.default_rng(5)
    Q = rng.uniform(0.5, 1.5, len(grammar.productions)) * np.where(stay, 6.0, 1.0)
    Q = Q / np.bincount(grammar.prod_rule, Q)[grammar.prod_rule]
    if O.rho(O.mean_matrix(grammar, Q)) <= 1.0 + 1e-6:
        return
    s = grammar.start_index
    v_oracle, q = marked_oracle(grammar, Q, s)
    lv = measure.law_visits(grammar, O.law_dict(grammar, Q))
    assert np.allclose(lv.finishing.array, q, atol=1e-12)
    assert np.allclose(lv.visits.array, v_oracle, rtol=1e-8, atol=1e-12)
    assert lv.mean(np.ones(len(Q))) == pytest.approx(lv.visits.array.sum(), rel=1e-12)


def test_pointed_and_uniform_node_laws(grammar):
    """II.41(b): the pointed law is the visitation normalised; II.41(c): a uniform node of a drawn derivation,
    against 3000 seeded draws (5 SE), on the thin-tailed instances."""
    I = X.make(grammar, 3, rho_max=0.6)
    p = I.priced()
    pointed = measure.pointed_label_law(p)
    v = X.visits_oracle(grammar, I.M, grammar.start_index)
    assert np.allclose(pointed.array, v / v.sum(), rtol=1e-10)
    law = measure.uniform_node_label_law(p)
    assert law.array.sum() == pytest.approx(1.0, abs=1e-9)
    draws = p.sample(3000, seed=17)
    frac = np.array([[sum(1 for u in d.nodes() if u.rule == R) / d.size for R in grammar.rules] for d in draws])
    se = frac.std(axis=0, ddof=1) / math.sqrt(len(draws))
    assert np.all(np.abs(frac.mean(axis=0) - law.array) <= 5 * se + 1e-9)
