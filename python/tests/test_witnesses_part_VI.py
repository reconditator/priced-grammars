"""Chapters 10 and 11: the witness grammars and untested clauses.

Each test builds a labelled witness from `tests/witnesses/` and reproduces the numbers its statement gives:
  * VI.1 (the count system is solvable) and its witness (anchoring is needed): `S → ⟨S⟩ | ε` at `(1, 0)`;
  * VI.3(d), the acyclic-reach clause (`PricedGrammars.Book.ChapterVI.pooled_ae_tendsto_of_isAcyclicBelow`) and its block-weight witness on `S → ε | ⟨S⟩⟨S⟩`;
  * VI.9(f): the readings of (b) and (d) through strings, and W-VI.9(f) (`s → a | a`: not identifiable);
  * VI.17(c): the charge-aware margin, attained by the unit chain;
  * VI.31(e): W-VI.31(e), the doubled condition and its non-unique multiplier;
  * VI.35-SN1: the cut-arm witness of the copies;
  * VI.36(a)–(c): the wall on `S → ⟨S⟩⟨S⟩ | a` (`W_VI_36_c`): the charge diverges, the limit rows `(1/2, 1/2)` are
    critical and no pricing output;
  * VI.20(b), VI.21, VI.23 (the curves and the factor witnesses), VI.28(e): their witnesses, read with
    the shipped first-order names (`moves.charge_jacobian`, `estimation.fisher_information`) and the test-side
    gauge-quotient condition number `cond(∇²Obj)`; and the same witnesses through the second-order names (`moves.gradient.fisher_metric`,
    `charge_hessian`, `jacobian_conditioning`, `moves.tune.tune`, `moves.mixing.shrink_bound`).
VI.7(e) (the strict gap) is covered by `guarantees/test_g41_limit_covariance.py::test_strict_gap_witness`.
"""

import importlib
import itertools
import math

import numpy as np
import pytest
from witnesses import (
    W_VI_1,
    W_VI_21,
    W_VI_23,
    W_VI_35_SN1,
    W_VI_3_d_log,
    W_VI_9_f,
    W_VI_9_f_b,
    W_VI_9_f_d,
    W_VI_17_c,
    W_VI_20_b,
    W_VI_23_factors,
    W_VI_28_e,
    W_VI_31_e,
    W_VI_36_c,
)

import grammars
import scfg
from scfg import linear
from scfg.errors import Refused
from scfg.estimation import Corpus, Pooled, count_system, counts, em_round, estimate, fisher_information, refined_shares
from scfg.estimation.sharemap import rule_totals
from scfg.moves import charge_jacobian
from scfg.moves.gradient import _solver_jacobian
from scfg.parse_by_theorem import k_best_parses, recognised, sentence_counts, surprisal
from scfg.solve import structural_bound
from scfg.target import count_conditions

U = scfg.UnitCharge()


# -- test-side readings ---------------------------------------------------------------------------------------------


def count_matrix(g, N):
    """`M_N(R, S) = Σ_{p∈R} (N(p)/N(R)) c_p(S)`, the zero row at a rule with `N(R) = 0` (VI.D3)."""
    total = rule_totals(g, N)
    r = g.prod_rule
    ratio = np.where(total[r] > 0, N / np.where(total[r] > 0, total[r], 1.0), 0.0)
    return linear.mean_matrix(g, ratio)


def radius(M):
    return float(np.max(np.abs(np.linalg.eigvals(np.atleast_2d(M))))) if np.size(M) else 0.0


def gauge_basis(g):
    """An orthonormal basis of the gauge-fixed directions in logits: per rule, the vectors summing to zero."""
    cols = []
    for R in range(len(g.rules)):
        idx = np.flatnonzero(g.prod_rule == R)
        if len(idx) < 2:
            continue
        u = np.linalg.svd(np.eye(len(idx)) - 1.0 / len(idx))[0]
        for j in range(len(idx) - 1):
            v = np.zeros(len(g.productions))
            v[idx] = u[:, j]
            cols.append(v)
    return np.array(cols).T


def quotient_gains(p):
    """The singular values of `J_res = ∂Γ̄/∂η` on the gauge quotient."""
    return np.linalg.svd(charge_jacobian(p, wrt="logits") @ gauge_basis(p.grammar), compute_uv=False)


def hessian_cond(p):
    """`cond(∇²Obj)`: the largest over the least squared gain of `J_res` on the gauge quotient (VI.23's reading)."""
    s = quotient_gains(p)
    return float((s.max() / s.min()) ** 2)


def kappa_res(p):
    """`κ_res²`: the squared condition number of `(I − J)⁻¹`, `J` the solver Jacobian."""
    J = _solver_jacobian(p)
    s = np.linalg.svd(np.linalg.inv(np.eye(len(J)) - J), compute_uv=False)
    return float((s.max() / s.min()) ** 2)


def second_order(module: str, name: str):
    """A second-order callable of the tuning modules, by module and name."""
    return getattr(importlib.import_module(module), name)


# -- VI.1: the count system; anchoring is needed ----------------------------------------------------------------


@pytest.mark.parametrize("make", grammars.BATTERY, ids=lambda f: f.__name__)
def test_E_VI_1_count_system_of_a_corpus(make):
    """VI.1: anchored counts (a corpus's, VI.1 instances) have `ρ(M_N) < 1`; the count system's solution solves
    it, is positive and at least `γ_min`, at a charge that is not constant."""
    g = make()
    p = g.price()
    corpus = p.sample(40, seed=11)
    N = counts(g, corpus).array
    assert radius(count_matrix(g, N)) < 1
    gamma = 0.5 + np.arange(len(g.productions)) % 3          # γ_min = 1/2
    x = count_system(g, gamma, N)
    seen = rule_totals(g, N) > 0
    total = rule_totals(g, N)
    rhs = np.bincount(g.prod_rule, N * (gamma + g.C @ x), minlength=len(g.rules))
    np.testing.assert_allclose(x[seen] * total[seen], rhs[seen], rtol=1e-10)
    assert np.all(x[seen] > 0) and np.all(x[seen] >= 0.5 - 1e-12)


def test_E_VI_1_witness_anchoring_is_needed():
    """VI.1's witness (`PricedGrammars.Book.ChapterVI.witness_rigidSelfLoop_anchoring_needed`): `(1, 0)` on `S → ⟨S⟩ | ε` conserves flow with root mass zero, is not anchored, has a count
    matrix of radius one, and the count system refuses it; the grammar is admissible (it prices at unit charge)."""
    g, N = W_VI_1.grammar(), W_VI_1.counts()
    total = rule_totals(g, N)
    inflow = g.C.T @ N
    assert total[0] == inflow[0] == 1.0                      # flow conserved with root mass 0
    np.testing.assert_array_equal(count_matrix(g, N), [[1.0]])
    assert radius(count_matrix(g, N)) == 1.0
    with pytest.raises(Refused, match="no root mass"):
        count_system(g, np.ones(2), N)
    with pytest.raises(Refused, match="no root mass"):
        count_system(g, np.ones(2), N, root_mass=0.0)
    p = W_VI_1.priced()
    assert p.spectral_radius() < 1 and p.solved_charge["S"] == pytest.approx(math.sqrt(2), rel=1e-12)


# -- VI.3(d): the acyclic reach; the block-weight witness ---------------------------------------------------------


def test_E_VI_3_d_log_acyclic_reach_converges_at_slow_weights():
    """VI.3(d) (`PricedGrammars.Book.ChapterVI.pooled_ae_tendsto_of_isAcyclicBelow`): on an acyclic reach the pooled estimator converges once the effective sample size outgrows
    `ln n`. Weights `ω_i = (i + 1)^{−1/2}` (fixed, independent of the trees) have `max ω/Σ ω ≍ n^{−1/2}`, not
    `O(1/n)` (so VI.3(d)'s first clause does not apply) but an effective sample size `≍ n/ln n`; measured
    (three seeds): mean largest share error ≈ 0.46 at `n = 40`, ≈ 0.03 at `n = 40000`."""
    g = grammars.acyclic()
    truth = g.price(charge=U, shares={"S": [0.7, 1.3], "A": [0.5, 1.5], "B": [1.2, 0.3, 1.5]})
    base = g.price(charge=U)
    errors = {}
    for n in (40, 40000):
        w = 1.0 / np.sqrt(np.arange(1, n + 1))
        assert (w.sum() ** 2 / (w * w).sum()) / math.log(n + 2) > (2.0 if n > 40 else 1.0)
        errs = []
        for seed in range(3):
            fit = estimate(base, Corpus(truth.sample(n, seed=100 + seed), w), Pooled())
            errs.append(np.max(np.abs(fit.shares.array - truth.shares.array)))
        errors[n] = float(np.mean(errs))
    assert errors[40000] < 0.05 and errors[40000] < errors[40] / 5


@pytest.mark.parametrize("C", [0.5, 1.0, 2.0])
def test_E_VI_3_d_log_witness_block_weights(C):
    """VI.3(d)'s witness (`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_spikeBlock_not_consistent`): the block weights are positive, their effective sample size grows faster than
    `ln n` yet stays `≤ K ln(n + 2)²`; each spike carries the fraction `1/(L_l + 1)` of the weight up to it."""
    logw, spikes = W_VI_3_d_log.block_log_weights(C, 600)
    assert np.all(np.isfinite(logw))                         # every weight is positive (finite logarithm)
    n = np.arange(1, len(logw) + 1)
    s1, s2 = np.logaddexp.accumulate(logw), np.logaddexp.accumulate(2 * logw)
    ess = np.exp(2 * s1 - s2)
    ln = np.log(n + 2)
    assert np.max(ess / ln**2) <= 2 * C * C + 1              # of order (ln n)²
    ratio, N = ess / ln, len(logw)                           # outgrows ln n: its floor over later windows rises
    floors = [ratio[int(N * a):int(N * b)].min() for a, b in ((0.001, 0.01), (0.01, 0.1), (0.1, 0.5), (0.5, 1.0))]
    assert all(b > a for a, b in itertools.pairwise(floors))
    for l, k in enumerate(spikes[:50], start=1):
        L = C * math.log(l + 1)
        fraction = math.exp(logw[k] - s1[k])
        assert fraction == pytest.approx(1.0 / (L + 1.0), rel=1e-12)
    p = W_VI_3_d_log.priced()
    np.testing.assert_allclose(p.probabilities.array, [0.7, 0.3])
    assert p.solved_charge["S"] == pytest.approx(2.5)


# -- VI.9(f): strings ---------------------------------------------------------------------------------------------


@pytest.mark.parametrize("m", [(1.0, 1.0), (1.5, 0.5), (0.2, 1.8)])
def test_E_VI_9_f_witness_b_the_string_a_masks_the_binary_production(m):
    """VI.9(f)'s witness (b) (`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_tree_string_round`): read with bodies `S → S S | a`, the string `a` has the one-node derivation only, and
    EM's step from every fed share vector on data `a` is `(0, 2)`."""
    p = W_VI_9_f_b.priced(m)
    assert recognised(p, ["a"]) and len(k_best_parses(p, ["a"], 5)) == 1
    N = sentence_counts([["a"]])(p)
    np.testing.assert_allclose(N, [0.0, 1.0], atol=1e-12)
    np.testing.assert_array_equal(em_round(p, N).shares.array, [0.0, 2.0])


@pytest.mark.parametrize("m", [(1.0, 1.0), (1.5, 0.5), (0.2, 1.8)])
def test_E_VI_9_f_witness_d_every_positive_share_vector_is_fixed(m):
    """VI.9(f)'s witness (d) (`PricedGrammars.Book.ChapterVI.witness_rigidSelfLoop_string_fixed`): read with bodies `S → S | a`, every derivation yields `a` (the observation is
    everything, infinitely many derivations), so the string's counts are the unconditional expected uses and every
    strictly positive share vector is a fixed point."""
    p = W_VI_9_f_d.priced(m)
    N = sentence_counts([["a"]])(p)
    v = p.visits()["S"]
    np.testing.assert_allclose(N, v * p.probabilities.array, rtol=1e-10)
    np.testing.assert_allclose(sentence_counts([["a"]], route="yield")(p), N, rtol=1e-10)
    np.testing.assert_allclose(em_round(p, N).shares.array, m, rtol=1e-10)
    assert surprisal(p, ["a"]) == pytest.approx(0.0, abs=1e-12)


@pytest.mark.parametrize("charge", [None, {("s", 0): 1.0, ("s", 1): 3.0}])
def test_E_VI_9_f_witness_strings_shares_not_identifiable(charge):
    """VI.9(f), W-VI.9(f) (`PricedGrammars.Book.ChapterVI.witness_divGraph_strings_not_identifiable`): on `s → a | a`, `a` is in the language with two derivations; every
    share vector gives it probability one (so all give every word the same probability) while distinct share
    vectors give distinct derivation laws."""
    p, q = W_VI_9_f.priced((1.0, 1.0), charge), W_VI_9_f.priced((1.5, 0.5), charge)
    for r in (p, q):
        assert recognised(r, ["a"]) and not recognised(r, ["a", "a"]) and not recognised(r, [])
        assert surprisal(r, ["a"]) == pytest.approx(0.0, abs=1e-12)          # P(a) = 1
        assert len(k_best_parses(r, ["a"], 5)) == 2                           # ambiguous
    assert not np.allclose(p.probabilities.array, q.probabilities.array)
    assert p.divergence(q) > 0.05 and q.divergence(p) > 0.05


# -- VI.17(c): the charge-aware margin -----------------------------------------------------------------------------


@pytest.mark.parametrize("d,b", [(1, 1), (2, 1), (3, 2), (4, 3)])
@pytest.mark.parametrize("lam", [1.0, 0.5, 0.1])
def test_E_VI_17_c_witness_unit_chain_attains_the_bound(d, b, lam):
    """VI.17(c)'s witness (`PricedGrammars.Book.ChapterVI.witness_referenceChain_depthMax_iSup_structuralBound`): on the unit chain `max bnd_{𝟙,λ𝟙} = (1/λ) Σ_{j<d} (b/λ)^j`, with equality."""
    g = W_VI_17_c.grammar(d, b)
    bnd = structural_bound(g, np.ones(len(g.productions)), lam * np.ones(len(g.productions)))
    assert np.max(bnd) == pytest.approx(W_VI_17_c.attained(d, b, lam), rel=1e-12)


@pytest.mark.parametrize("make", grammars.BATTERY, ids=lambda f: f.__name__)
@pytest.mark.parametrize("lam", [1.0, 0.3])
def test_E_VI_17_c_charge_aware_margin(make, lam):
    """VI.17(c) (`PricedGrammars.Book.ChapterVI.shrinkToward_equalShares_chargeAwareMargins`): `Γ̄_{γ,m^sh} ≤ bnd_{γ,λ𝟙}`, `ρ(M) ≤ 1 − γ_min/max bnd_{γ,λ𝟙}`, the spread reading
    `γ_min/max bnd_γ ≥ (γ_min/γ_max)/max bnd_𝟙`, and on a grounded skeleton `max bnd_𝟙 ≤ n_max/λ`."""
    g = make()
    rng = np.random.default_rng(3)
    gamma = rng.uniform(0.5, 2.0, len(g.productions))
    m = np.concatenate([rng.dirichlet(np.ones(k)) * k for k in g.n])          # any share vector
    shrunk = g.price(charge=gamma, shares=m).shrink(lam)
    flat = lam * np.ones(len(g.productions))
    bnd = structural_bound(g, gamma, flat)
    bnd1 = structural_bound(g, np.ones(len(g.productions)), flat)
    assert np.all(shrunk.solved_charge.array <= bnd * (1 + 1e-10))
    gmin, gmax = gamma.min(), gamma.max()
    assert shrunk.spectral_radius() <= 1 - gmin / bnd.max() + 1e-12
    assert gmin / bnd.max() >= (gmin / gmax) / bnd1.max() * (1 - 1e-12)
    terminal = np.asarray(np.abs(g.C).sum(axis=1)).ravel() == 0
    if np.all(np.bincount(g.prod_rule, terminal, minlength=len(g.rules)) > 0):   # grounded
        assert bnd1.max() <= g.n.max() / lam * (1 + 1e-12)


def test_E_VI_17_c_shrink_bound():
    """VI.17(c) through `moves.mixing.shrink_bound`: on the unit chain the explicit bound is attained,
    `unit_bound = explicit_bound = (1/λ) Σ_{j<d} (b/λ)^j`, and the per-rule bound is the structural bound at `λ 𝟙`."""
    shrink_bound = second_order("scfg.moves.mixing", "shrink_bound")
    for d, b, lam in ((3, 2, 0.5), (4, 1, 0.1), (1, 3, 1.0)):
        g = W_VI_17_c.grammar(d, b)
        out = shrink_bound(g, lam, None, U)
        attained = W_VI_17_c.attained(d, b, lam)
        assert out.unit_bound == pytest.approx(attained, rel=1e-12)
        assert out.explicit_bound == pytest.approx(attained, rel=1e-12)
        np.testing.assert_allclose(out.bound.array, structural_bound(g, np.ones(d), lam * np.ones(d)), rtol=1e-12)
        assert out.margin == pytest.approx(1.0 / attained, rel=1e-12)


# -- VI.31(e): the doubled condition --------------------------------------------------------------------------------


def test_E_VI_31_e_witness_and_the_multiplier_is_not_unique():
    """VI.31(e), W-VI.31(e) (`PricedGrammars.Book.ChapterVI.witness_divGraph_doubled_condition_multiplier`, `PricedGrammars.Book.ChapterVI.countConditions_multiplier_not_unique`): `P⋆ = (1/4, 3/4)` (shares `(1/2, 3/2)`), `π = −ln(3/2)`,
    the doubled condition's multipliers sum to `ln 3`; the single condition gives the same law; and every split of
    `ln 3` between the two copies meets the row identity and the exponential form with the same `π`."""
    base = W_VI_31_e.base()
    answer = count_conditions(base, W_VI_31_e.doubled())
    single = count_conditions(base, [W_VI_31_e.condition()])
    np.testing.assert_allclose(answer.priced.probabilities.array, [0.25, 0.75], rtol=1e-9)
    np.testing.assert_allclose(answer.priced.shares.array, [0.5, 1.5], rtol=1e-9)
    np.testing.assert_allclose(single.priced.shares.array, answer.priced.shares.array, rtol=1e-9)
    assert not np.allclose(answer.priced.probabilities.array, base.probabilities.array)
    zeta = np.array(answer.multipliers)
    assert zeta.sum() == pytest.approx(math.log(3), rel=1e-9) and np.all(zeta >= 0)
    assert single.multipliers[0] == pytest.approx(math.log(3), rel=1e-9)
    pi = answer.potentials.array[0]
    assert pi == pytest.approx(-math.log(1.5), rel=1e-9)
    a = np.array([1.0, 0.0])                                    # the condition's coefficients: uses of `a`
    log_ratio = np.log(answer.priced.probabilities.array / base.probabilities.array)
    for split in ((math.log(3), 0.0), (0.0, math.log(3)), (0.25 * math.log(3), 0.75 * math.log(3)), tuple(zeta)):
        z = np.array(split)
        np.testing.assert_allclose(log_ratio, -(z[0] + z[1]) * a - pi, atol=1e-9)          # the row identity
        tilted = base.probabilities.array * np.exp(-(z[0] + z[1]) * a)
        np.testing.assert_allclose(tilted / tilted.sum(), answer.priced.probabilities.array, rtol=1e-9)
        assert math.log(tilted.sum()) == pytest.approx(pi, rel=1e-9)                       # e^π = Z_ζ(s)


# -- VI.35-SN1: the copies on the cut arm ---------------------------------------------------------------------------


@pytest.mark.parametrize("charge,shares", [(W_VI_35_SN1.CHARGE, W_VI_35_SN1.SHARES),
                                           (np.array([0.7, 1.0, 1.0]), {"s": [1.0], "A": [0.4, 1.6]})])
def test_E_VI_35_SN1_copies_agree_on_the_full_arm_only(charge, shares):
    """VI.35′ (`PricedGrammars.Book.ChapterVI.witness_wholeCopyCutGrammar_not_agreesAt_cut`): copying `A` by its occurrences with the same share row at both copies, the copies
    agree on the full arm; on the cut arm `A₀`'s row is `∝ (m_p/γ_p, m_a/γ_a)` and `A₁`'s `∝ (m_p/(γ_p + Γ̄), m_a/γ_a)`."""
    m_p, m_a = shares["A"]
    g_p, g_a = charge[1], charge[2]
    full = W_VI_35_SN1.priced(False, charge, shares).duplicate("A", "parent").priced
    rows = full.probabilities.array
    np.testing.assert_allclose(rows[1:3], rows[3:5], rtol=1e-12)
    cutp = W_VI_35_SN1.priced(True, charge, shares)
    copied = cutp.duplicate("A", "parent").priced
    assert copied.cut and copied.grammar.rules == ("s", "A_in_s", "A_in_A")
    np.testing.assert_allclose(copied.shares.array[1:3], copied.shares.array[3:5])       # the same share row
    x = cutp.solved_charge["A"]
    assert x > 0 and copied.solved_charge["A_in_A"] == pytest.approx(x, rel=1e-12)
    a0 = np.array([m_p / g_p, m_a / g_a])
    a1 = np.array([m_p / (g_p + x), m_a / g_a])
    P = copied.probabilities.array
    np.testing.assert_allclose(P[1:3], a0 / a0.sum(), rtol=1e-12)
    np.testing.assert_allclose(P[3:5], a1 / a1.sum(), rtol=1e-12)
    assert abs(P[1] - P[3]) > 1e-3                                                    # the copies differ


def test_E_VI_35_SN1_tied_refinement_is_not_the_uniform_refinement_on_the_cut_arm():
    """VI.35′ (`PricedGrammars.Book.ChapterVI.witness_wholeCopyCutGrammar_tiedShareLift_ne_spreadRows`): the closed form `m♯ = m` at both copies prices on the cut arm to rows other than the
    uniform refinement of `P_{γ,m}`; the refined shares are then the chart's read-off, not the closed form."""
    cutp = W_VI_35_SN1.priced(True)
    tied = cutp.duplicate("A", "parent").priced                    # the closed form: `m` at both copies
    spread = cutp.probabilities.array[[0, 1, 2, 1, 2]]             # the uniform refinement (k = 1)
    assert np.max(np.abs(tied.probabilities.array - spread)) > 1e-3
    refined = refined_shares(cutp, cutp.duplicate("A", "parent"))
    assert not refined.tied
    np.testing.assert_allclose(refined.priced.probabilities.array, spread, rtol=1e-10)
    assert np.max(np.abs(refined.priced.shares.array - tied.shares.array)) > 1e-3
    full = W_VI_35_SN1.priced(False)
    assert refined_shares(full, full.duplicate("A", "parent")).tied                  # full arm: the closed form


# -- VI.20(b): the metric couples rules ---------------------------------------------------------------------------


def test_E_VI_20_b_witness_the_pullback_couples_rules():
    """VI.20(b)'s witness (`PricedGrammars.Book.ChapterVI.witness_shareMixingGrammar_exists_cross_entry_ne_zero`): at equal shares `Γ̄ = (1 + √5)/2` at both rules and `DχᵀF_outDχ` has a nonzero entry
    between the two rules' coordinates."""
    p = W_VI_20_b.priced()
    golden = (1 + math.sqrt(5)) / 2
    np.testing.assert_allclose(p.solved_charge.array, [golden, golden], rtol=1e-12)
    info = fisher_information(p)
    rules = [key[0] for key in info.coordinates]
    assert rules == ["R1", "R2"]
    chi = info.chart_jacobian
    np.testing.assert_allclose(info.matrix, chi.T @ (info.output_fisher[:, None] * chi), rtol=1e-12)
    assert abs(info.matrix[0, 1]) > 1e-3 * np.max(np.abs(info.matrix))


def test_E_VI_20_fisher_metric_and_hessian():
    """VI.20(a) Hessian, (b) through `fisher_metric` and `charge_hessian`: the metric is symmetric,
    positive semidefinite and couples the two rules; at the target `Γ̄` itself the Hessian is `J_resᵀ J_res`."""
    fisher_metric = second_order("scfg.moves.gradient", "fisher_metric")
    charge_hessian = second_order("scfg.moves.gradient", "charge_hessian")
    p = W_VI_20_b.priced()
    g = p.grammar
    for coordinates in ("logits", "shares"):
        metric = fisher_metric(p, coordinates=coordinates)
        F = metric.matrix
        np.testing.assert_allclose(F, F.T, atol=1e-10)
        assert np.min(np.linalg.eigvalsh((F + F.T) / 2)) >= -1e-10
        rule = [key[0] for key in metric.index]
        assert any(abs(F[i, j]) > 1e-8 for i in range(len(F)) for j in range(len(F)) if rule[i] != rule[j])
    H = np.asarray(charge_hessian(p, dict(zip(g.rules, p.solved_charge.array))), dtype=float)
    J = charge_jacobian(p, wrt="logits")
    if H.shape == (len(g.productions),) * 2:
        np.testing.assert_allclose(H, J.T @ J, atol=1e-8)


# -- VI.21: the achievable range ----------------------------------------------------------------------------------


@pytest.mark.parametrize("y", [1.0 + 1e-6, 1.01, 2.0, 10.0, 1e4])
def test_E_VI_21_witness_every_value_above_one_is_achievable(y):
    """VI.21's witness (`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_range_momentMap_unitCharge`): at `m_ε = (1 + y)/y²` the pricing has `Γ̄(A) = y`; the range of `Γ̄(A)` is `(1, ∞)`."""
    p = W_VI_21.priced(W_VI_21.shares_for(y))
    assert p.solved_charge["A"] == pytest.approx(y, rel=1e-9)


def test_E_VI_21_witness_nothing_at_or_below_one():
    """VI.21's witness (`PricedGrammars.Book.ChapterVI.witness_treeSkeleton_range_momentMap_unitCharge`): over every share vector `Γ̄(A) > 1`, tending to `1` as `m_ε → 2` and to `∞` as `m_ε → 0`."""
    values = [W_VI_21.priced({"A": [2 - e, e]}).solved_charge["A"] for e in np.geomspace(1e-6, 2 - 1e-9, 60)]
    assert min(values) > 1 and min(values) < 1 + 1e-8 and max(values) > 1e5


def test_E_VI_21_tune_reaches_the_range_and_stops_at_its_boundary():
    """VI.21 through `moves.tune`: a target inside `(1, ∞)` is reached; a target `≤ 1` is not, and the
    run stays above one (every iterate safe)."""
    tune = second_order("scfg.moves.tune", "tune")
    p = W_VI_21.priced()
    run = tune(p, {"A": 3.0})
    assert run.converged and run.priced.solved_charge["A"] == pytest.approx(3.0, rel=1e-9)
    run = tune(p, {"A": 0.9})
    assert not run.converged and 1.0 < run.priced.solved_charge["A"] < 1.1


# -- VI.23: the conditioning is not a function of ρ ---------------------------------------------------------------


def test_E_VI_23_curve_one_holds_the_second_eigenvalue():
    """VI.23 (`PricedGrammars.Book.ChapterVI.witness_criticalGraph_hessianCond_not_function_of_radius`), curve one: `trace M − ρ = −1/3`, `ρ = 1 − e → 1`, `cond(∇²Obj)` bounded, `‖(I − M)⁻¹‖` diverging."""
    conds, norms = [], []
    for e in (1e-1, 1e-2, 1e-3, 1e-4):
        p = W_VI_23.priced(*W_VI_23.curve_one(e))
        M = p.mean_matrix()
        rho = p.spectral_radius()
        assert rho == pytest.approx(1 - e, rel=1e-10)
        assert np.trace(M) - rho == pytest.approx(-1 / 3, abs=1e-10)
        conds.append(hessian_cond(p))
        norms.append(np.abs(np.linalg.inv(np.eye(2) - M)).sum())
    assert max(conds) < 20 and norms[-1] > 1e4 and all(b > 9 * a for a, b in itertools.pairwise(norms))


def test_E_VI_23_curve_two_quarter_law():
    """VI.23 (`PricedGrammars.Book.ChapterVI.witness_criticalGraph_hessianCond_not_function_of_radius`), curve two: `ρ = 1 − e` and `cond(∇²Obj)·(1 − ρ)⁴ → 1/4`."""
    values = []
    for e in (1e-1, 1e-2, 3e-3):
        p = W_VI_23.priced(*W_VI_23.curve_two(e))
        rho = p.spectral_radius()
        assert rho == pytest.approx(1 - e, rel=1e-9)
        values.append(hessian_cond(p) * (1 - rho) ** 4)
    assert abs(values[-1] - 0.25) < 1e-3 and abs(values[-1] - 0.25) < abs(values[0] - 0.25)


def test_E_VI_23_W1_the_charge_spread_diverges_alone():
    """VI.23′ (`PricedGrammars.Book.ChapterVI.witness_spreadSolvedChargeGraph_tendsto_hessianCond`): `Γ̄(A) = 2`, `Γ̄(B) = 1/(1 − ε)`; `s_Γ̄ = (1 − ε)/ε → ∞`, `s_P` and `κ_res` bounded, `cond → ∞`."""
    conds = []
    for e in (1e-1, 1e-2, 1e-3):
        p = W_VI_23_factors.priced("W1", e)
        x = p.solved_charge.array
        assert x[1] == pytest.approx(2.0) and x[2] == pytest.approx(1 / (1 - e))
        assert abs(x[1] - 1) / abs(x[2] - 1) == pytest.approx((1 - e) / e, rel=1e-9)
        assert kappa_res(p) < 4
        conds.append(hessian_cond(p))
    assert conds[-1] > 1e5 and conds[-1] > 50 * conds[0]


def test_E_VI_23_W2_the_output_spread_diverges_alone():
    """VI.23′ (`PricedGrammars.Book.ChapterVI.witness_spreadPGraph_tendsto_hessianCond`): `Γ̄(B) = 2`, `Γ̄(A) = 3 − 2ε`, `Γ̄(S) = 1 + Γ̄(A)/2`; `s_P = 1/(2ε) → ∞`, `s_Γ̄`, `κ_res` bounded."""
    conds = []
    for e in (1e-1, 1e-2, 1e-3):
        p = W_VI_23_factors.priced("W2", e)
        x = p.solved_charge.array
        np.testing.assert_allclose(x, [1 + (3 - 2 * e) / 2, 3 - 2 * e, 2.0], rtol=1e-10)
        P = p.probabilities.array
        assert P[1] / P[3] == pytest.approx(1 / (2 * e), rel=1e-9)
        assert np.max(np.abs(x - 1)) / np.min(np.abs(x - 1)) < 3 and kappa_res(p) < 13
        conds.append(hessian_cond(p))
    assert conds[-1] > 1e5 and conds[-1] > 50 * conds[0]


def test_E_VI_23_W_kappa_the_resolvent_diverges_alone():
    """VI.23′ (`PricedGrammars.Book.ChapterVI.witness_resolventGraph_tendsto_hessianCond`): `κ_res² = ε⁻²`; both spreads are `1`; `cond(J_res) → ∞` with it."""
    for e in (1e-1, 1e-2, 1e-3):
        p = W_VI_23_factors.priced("KAPPA", e)
        assert kappa_res(p) == pytest.approx(e**-2, rel=1e-8)
        x = p.solved_charge.array
        assert x[0] == pytest.approx(x[1], rel=1e-12)
        assert hessian_cond(p) == pytest.approx(e**-2, rel=1e-6)


def test_E_VI_23_W_cancel_two_factors_cancel():
    """VI.23′ (`PricedGrammars.Book.ChapterVI.witness_cancelGraph_hessianCond_bounded`): `B`'s terminal output `ε → 0`; `s_P = 1/(2ε)` and `κ_res` diverge together, `cond(J_res)`
    stays bounded."""
    for e in (1e-1, 1e-2, 1e-3):
        p = W_VI_23_factors.priced("CANCEL", e)
        P = p.probabilities.array
        assert P[1] / P[3] == pytest.approx(1 / (2 * e), rel=1e-9)
        assert kappa_res(p) > 0.1 * e**-2
        assert hessian_cond(p) < 3


def test_E_VI_23_general_witness_rank_one():
    """VI.23″ (`PricedGrammars.Book.ChapterVI.witness_rankOneGraph_residualCondNZ_eq_one`): `J_res` has rank one and condition number `1` over its nonzero singular values on
    the gauge quotient, while `cond((I − J)⁻¹)` diverges."""
    for e in (1e-1, 1e-2, 1e-3):
        p = W_VI_23_factors.priced("RANK1", e)
        s = quotient_gains(p)
        nonzero = s[s > 1e-12 * s.max()]
        assert len(nonzero) == 1 and np.linalg.matrix_rank(charge_jacobian(p, wrt="logits")) == 1
        assert kappa_res(p) > 0.3 * e**-2


def test_E_VI_23_jacobian_conditioning():
    """VI.23 through `moves.gradient.jacobian_conditioning`: `cond**2` is the test-side `cond(∇²Obj)`
    along curve one (bounded); `cond_resolvent**2 = ε⁻²` on the resolvent witness; on the rank-one witness
    `rank = 1`, `cond_nonzero = 1` while `cond_resolvent` diverges."""
    jacobian_conditioning = second_order("scfg.moves.gradient", "jacobian_conditioning")
    for e in (1e-1, 1e-3):
        p = W_VI_23.priced(*W_VI_23.curve_one(e))
        assert jacobian_conditioning(p).cond ** 2 == pytest.approx(hessian_cond(p), rel=1e-6)
        p = W_VI_23_factors.priced("KAPPA", e)
        assert jacobian_conditioning(p).cond_resolvent ** 2 == pytest.approx(e**-2, rel=1e-6)
    resolvent = []
    for e in (1e-1, 1e-2, 1e-3):
        out = jacobian_conditioning(W_VI_23_factors.priced("RANK1", e))
        assert out.rank == 1 and out.cond_nonzero == pytest.approx(1.0, abs=1e-9)
        resolvent.append(out.cond_resolvent)
    assert all(b > 5 * a for a, b in itertools.pairwise(resolvent))


# -- VI.28(e): the hypothesis is wider than the condition ----------------------------------------------------------


@pytest.mark.parametrize("cut", [False, True])
def test_E_VI_28_e_witness_rank_zero_at_every_share_vector(cut):
    """VI.28(e)'s witness (`PricedGrammars.Book.ChapterVI.witness_constantRankGrammar_equalCharges_rank_zero`): `R` is not lexical, yet both of its productions carry the same solved charge through them (`2` on
    the full arm, `1` on the cut arm) and the residual Jacobian has rank zero at every share vector."""
    g = W_VI_28_e.grammar()
    assert g.C[0].tolist() != g.C[1].tolist()                                       # R is not lexical
    rng = np.random.default_rng(28)
    for _ in range(5):
        m = {"R": list(rng.dirichlet([1, 1]) * 2), "A": [1.0], "B": [1.0]}
        p = W_VI_28_e.priced(m, cut=cut)
        through = p.solved_charge_through.array
        assert through[0] == pytest.approx(through[1]) == pytest.approx(1.0 if cut else 2.0)
        np.testing.assert_allclose(charge_jacobian(p, wrt="logits"), 0.0, atol=1e-14)
        assert np.linalg.matrix_rank(charge_jacobian(p, wrt="logits"), tol=1e-12) == 0


def test_E_VI_28_tune_moves_nothing_at_rank_zero():
    """VI.28(e) through `moves.tune`: at rank zero the target `Γ̄` is met at the start and the run
    leaves the solved charges where they are."""
    tune = second_order("scfg.moves.tune", "tune")
    jacobian_conditioning = second_order("scfg.moves.gradient", "jacobian_conditioning")
    p = W_VI_28_e.priced({"R": [1.5, 0.5], "A": [1.0], "B": [1.0]})
    assert jacobian_conditioning(p).rank == 0
    for method in ("lm", "gauss_newton"):
        run = tune(p, dict(zip(p.grammar.rules, p.solved_charge.array)), method=method)
        np.testing.assert_allclose(run.priced.solved_charge.array, p.solved_charge.array, rtol=1e-12)
        np.testing.assert_allclose(run.priced.shares.array, p.shares.array, rtol=1e-12)




# -- VI.36: the wall at a face whose support is not productive ----------------------------------------------------


def test_E_VI_36_c_witness_share_zero_is_not_probability_zero():
    """VI.36(a), (c) (`PricedGrammars.Book.ChapterVI.tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub`, `PricedGrammars.Book.ChapterVI.witness_doubleStayExitGraph_critical_limit`):
    on `S → ⟨S⟩⟨S⟩ | a` at the unit charge, along `(2 − ε, ε) → (2, 0)` (a support not productive on the whole
    skeleton, I.24(c)) the solved charge diverges (`ε Γ̄(S) → 1`) and the rows converge to `(1/2, 1/2)`."""
    g = W_VI_36_c.grammar()
    closed = W_VI_36_c.face()
    support = closed > 0
    assert np.all(scfg.graph.productivity(g.C_sparse[np.flatnonzero(support)], g.prod_rule[support],
                                          len(g.rules))[0] < 0)                         # the face cannot finish
    previous = 0.0
    for eps in (1e-2, 1e-4, 1e-6):
        p = W_VI_36_c.priced(eps)
        gbar = p.solved_charge["S"]
        assert gbar > previous and eps * gbar == pytest.approx(1.0, abs=2 * eps)       # Γ̄ ≈ 1/ε → ∞
        previous = gbar
        np.testing.assert_allclose(p.probabilities.array, W_VI_36_c.LIMIT_ROWS, atol=eps)
        assert p.spectral_radius() < 1 and p.spectral_radius() == pytest.approx(1.0, abs=2 * eps)


def test_E_VI_36_b_the_limit_table_is_critical_and_no_pricing_output():
    """VI.36(b) (`PricedGrammars.Book.ChapterVI.isProperLaw_of_mapClusterPt_drawnChart`, `PricedGrammars.Book.ChapterVI.realRadius_meanMatrix_eq_one_of_mapClusterPt_drawnChart`,
    `PricedGrammars.Book.ChapterVI.pricingOutput_ne_of_mapClusterPt_drawnChart`): the limit rows `(1/2, 1/2)` are a proper table with
    `ρ(M_Q) = 1`; the chart reads a share vector off safe tables only (I.27), and IMPORT refuses this one. The closed
    vector itself is refused by `install` (its support fails the gate)."""
    from scfg.estimation.front import install

    g = W_VI_36_c.grammar()
    Q = W_VI_36_c.LIMIT_ROWS
    assert np.all(Q >= 0) and Q.sum() == 1.0                                            # proper
    assert radius(linear.mean_matrix(g, Q)) == pytest.approx(1.0, abs=1e-15)            # critical
    with pytest.raises(Refused, match="not a subcritical grammar"):
        g.import_probabilities({"S": list(Q)}, charge=U)
    with pytest.raises(Refused, match="fails the gate"):
        install(g.price(charge=U), W_VI_36_c.face())
