"""G86 -- the M-step is the moment-matching projection: a Pythagorean identity; the average of fitted grammars.

Guarantee G86 (quoted):

    "Under independent draws from any probability law on derivations of finite expected size, at every base and on
    either arm, the shares of the plug-in converge almost surely, at every production, to that probability law's
    M-step (VI.40(e))."

That is G86's one sentence for VI.40; clauses (a)–(d) have none in G86 or G97 (VI.40 belongs to both),
and the sentence is quoted as the nearest: it names the M-step `m⁺_μ` at a law `μ` that is not a grammar's, which (a)–(d)
are about.

Chapter 11: VI.40 at every charge `γ` (cut arm by (C)) and every law `μ` on `Der(s)` of finite expected size, `m⁺_μ` the
M-step at `μ` (`m⁰` on the rules `μ` never visits), `P⁺_μ` its pricing output: (a) `KL(μ ‖ P_m) = KL(μ ‖ P⁺_μ) + KL(P⁺_μ ‖ P_m)`
for every gated closed share vector `m` at every positive charge, `KL(μ ‖ P⁺_μ)` finite, unique on the rules `μ` visits;
(b) `t^{P⁺_μ}_s = t^μ_s`, so every statistic's mean, the expected charge at every charge and the expected size agree;
(c)(i) the plug-in's expected charge is the corpus's weighted mean accumulated charge at every charge, and under (DM)
`𝔼 Γ̂^pl(s) = Γ̄_{γ,m_true}(s)` at every sample size; (ii) EM's M-step, (iii) the merge back are instances; (iv) the average
of fitted grammars: `Σ_k fr_k t^{P_k}_s` conserves flow, its share map is `m⁺_μ` at the mixture, rows
`Σ_k fr_k v_k(R) P_k(p|R) / Σ_k fr_k v_k(R)`, expected charge `Σ_k fr_k Γ̄^{γ'}_{P_k}(s)`; (d) share mixing is not this average
(two witnesses, `tests/witnesses/W_VI_40_d.py`); (e) the plug-in at draws of `μ` converges to `m⁺_μ`, the base's row at a
rule `μ` never visits. Lean: `PricedGrammars.Book.ChapterVI.arm_mStep_pythagorean`,
`PricedGrammars.Book.ChapterVI.arm_mStep_moments`, `PricedGrammars.Book.ChapterVI.arm_plugIn_meanAccumulatedCharge`,
`PricedGrammars.Book.ChapterVI.posteriorMix_isProbabilityMeasure_hasFiniteMeanSize_of_isFed`,
`PricedGrammars.Book.ChapterVI.forgottenLaw_isProbabilityMeasure_hasFiniteMeanSize`,
`PricedGrammars.Book.ChapterVI.countSystemShares_mixture_theory`,
`PricedGrammars.Book.ChapterVI.witness_shareMixingGrammar_midpoint_ne_average`,
`PricedGrammars.Book.ChapterVI.witness_shareAverageChain_chargedLfp_midpoint_lt`,
`PricedGrammars.Book.ChapterVI.ae_tendsto_plugIn_mStep`, `PricedGrammars.Book.ChapterVI.arm_mStep_of_ruleMass_eq_zero`.
Public entries: `estimation.em_round(base, N_μ)` (the M-step at a law's expected uses), `target.from_expected_counts`
(the share map), `scfg.estimate` (the plug-in), `estimation.merge_back`.

Oracles (independent): my own visits `(I − Mᵀ)^{-1} 𝟙_s` and expected uses, my own expected charge of a law
(`oracle.expected_charge_of_law`), my own visit-weighted row divergences (II.28(a)) and, on the acyclic shape, EVERY
derivation enumerated (`moracle.all_derivations`) with exact divergences of laws on them (`μ` any probability vector on the
seven derivations, a grammar's law or not); my own corpus sums of accumulated charge; my own forgetting map for the merge
back; my own fixed point (`oracle.solve_fixed_point`) for the witnesses. Laws `μ` on the battery: mixtures of two or three
pricing outputs at different charges and arms (no grammar's law in general, II.40), with random proportions. Checked on
every battery shape at four charges through `charge.resolve` (unit, step, the Diversity family on its cut arm, a random
fixed charge), competitors at other charges and on closed faces (masks).
Monte Carlo (NARROWER than the almost-sure limits, which a finite sample cannot show): (c)(i)'s unbiasedness at
`n = 1, 4` over 300 replicate corpora, within 5 standard errors; (e) at 4000 draws, the plug-in's rows within 5 standard
errors of `P⁺_μ`'s (delta method on the count ratios) and its shares within 5 standard errors (my own Jacobian of my
read-off) of `m⁺_μ`, on the full arm at three charges (the cut arm: rows only).
NOT CHECKED: (a) at laws `μ` on infinite shapes other than mixtures of pricing outputs and the forgotten laws of (c)(iii)
(the identity's two sides read `μ` only through its expected uses, which the enumeration on the acyclic shape varies
freely); `KL(μ ‖ P⁺_μ)` itself on infinite shapes (its finiteness is shown by the convexity bound
`KL(Σ_k fr_k P_k ‖ P⁺) ≤ Σ_k fr_k KL(P_k ‖ P⁺)`); (c)(ii) on infinite shapes (EM's rounds are `test_g86_em.py`'s; here the
posterior mixture is built exactly on the acyclic shape); the almost-sure convergence itself (a limit; its finite form at
one sample size is checked).
"""

import math

import moracle as X
import numpy as np
import oracle as O
import pytest
from witnesses import W_VI_40_d

import scfg
from grammars import acyclic
from scfg import charge as charges
from scfg.estimation import Corpus, em_round, install, merge_back
from scfg.target import from_expected_counts

CHARGES = ("unit", "step", "diversity", "random")


def charge_spec(name, g, rng):
    return {"unit": scfg.UnitCharge(), "step": None, "diversity": scfg.DiversityCharge(),
            "random": O.random_charge(g, rng, 1e-2, 1e2)}[name]


def gamma_of(spec, g):
    return np.asarray(charges.resolve(spec, g).values, dtype=float)


# ------------------------------------------------------------------------------------------------- my oracles
def visits_mine(g, P):
    e = np.zeros(len(g.n))
    e[g.start_index] = 1.0
    return np.linalg.solve(np.eye(len(g.n)) - O.mean_matrix(g, P).T, e)


def uses_mine(g, P):
    return visits_mine(g, P)[g.prod_rule] * P


def kl_rows_mine(g, P, Q):
    """`KL_s(P ‖ Q) = Σ_R v^P(R) KL_R(P ‖ Q)` (II.28(a)); inf when `P` uses a production `Q` does not."""
    if np.any((P > 0) & (Q <= 0)):
        return math.inf
    used = P > 0
    terms = np.zeros(len(P))
    terms[used] = P[used] * np.log(P[used] / Q[used])
    return float(visits_mine(g, P) @ np.bincount(g.prod_rule, terms, minlength=len(g.n)))


def cross_gap(N, P_plus, Q):
    """`KL(μ ‖ Q) − KL(μ ‖ P⁺) = Σ_p t^μ(p) ln(P⁺(p|R)/Q(p|R))`: linearity of the expectation of `ln P(τ) = Σ_u ln P(p_u)`."""
    if np.any((N > 0) & (Q <= 0)):
        return math.inf
    used = N > 0
    return float(N[used] @ (np.log(P_plus[used]) - np.log(Q[used])))


def full_rows(est, g):
    """An Estimate's (or ClosestLaw's) output on the original skeleton: zero at masked productions and pruned rules."""
    P = np.zeros(len(g.productions))
    P[est.kept] = est.priced.probabilities.array
    return P


def mixture(g, rng, K=None):
    """(proportions, [rows of P_k]): two or three pricing outputs at random shares and different charges and arms."""
    K = K or int(rng.integers(2, 4))
    fr = rng.dirichlet(np.ones(K))
    rows = []
    for k in range(K):
        spec = charge_spec(CHARGES[k % len(CHARGES)], g, rng)
        rows.append(g.price(charge=spec, shares=O.random_shares(g, rng, 1.2)).probabilities.array)
    return fr, rows


# ------------------------------------------------------------------------------------------- (a), (b), (c)(iv)
@pytest.mark.parametrize("family", CHARGES)
def test_the_m_step_at_a_mixture_matches_moments_and_is_the_closest_pricing(grammar, family):
    """(b): `t^{P⁺} = Σ_k fr_k t^{P_k}` (my visits), the expected charge at four charges and the expected size equal the
    mixture's (my `Γ̄^{γ'}_{P_k}`); (c)(iv): the count vector conserves flow, its share map (`from_expected_counts`) is the
    M-step `em_round` (one law at every charge), with rows `Σ_k fr_k v_k(R) P_k(p|R) / Σ_k fr_k v_k(R)`; (a): for competitors at
    random share vectors at other charges and on closed faces, `KL(μ ‖ P_m) − KL(μ ‖ P⁺) = KL(P⁺ ‖ P_m)` (both sides inf when
    the face masks a production `μ` uses), positive unless the rows agree, and `KL(μ ‖ P⁺) ≤ Σ_k fr_k KL(P_k ‖ P⁺) < ∞`."""
    g = grammar
    rng = np.random.default_rng([40, len(g.productions), CHARGES.index(family)])
    fr, laws = mixture(g, rng)
    N = sum(f * uses_mine(g, P) for f, P in zip(fr, laws))
    F = np.zeros((len(g.n), len(N)))
    np.add.at(F, (g.prod_rule, np.arange(len(N))), 1.0)
    F -= g.C.T
    net = F @ N
    assert net == pytest.approx(np.eye(1, len(g.n), g.start_index).ravel(), abs=1e-9)  # flow, root mass 𝟙_s
    spec = charge_spec(family, g, rng)
    base = g.price(charge=spec, shares=O.random_shares(g, rng))
    est = em_round(base, g.production_map(N))
    P_plus = full_rows(est, g)
    assert uses_mine(g, P_plus) == pytest.approx(N, rel=1e-8, abs=1e-12)  # (b)
    s = g.start_index
    for other in ("unit", "step", "random"):
        gp = gamma_of(charge_spec(other, g, rng), g)
        mix = sum(f * O.expected_charge_of_law(g, gp, P)[s] for f, P in zip(fr, laws))
        assert O.expected_charge_of_law(g, gp, P_plus)[s] == pytest.approx(mix, rel=1e-8)
    f_stat = rng.normal(size=len(N))  # a bounded statistic X^f = Σ_u f(p_u)
    assert uses_mine(g, P_plus) @ f_stat == pytest.approx(N @ f_stat, rel=1e-8, abs=1e-10)
    v = [visits_mine(g, P) for P in laws]
    num = sum(f * vk[g.prod_rule] * P for f, vk, P in zip(fr, v, laws))
    den = sum(f * vk[g.prod_rule] for f, vk in zip(fr, v))
    assert P_plus == pytest.approx(num / den, rel=1e-8)  # (c)(iv)'s rows
    share_map = from_expected_counts(g, g.production_map(N), charge=spec)
    assert share_map.probabilities.array == pytest.approx(P_plus, rel=1e-8)
    assert share_map.shares.array == pytest.approx(est.shares.array, rel=1e-7)
    elsewhere = em_round(g.price(charge=charge_spec("random", g, rng)), g.production_map(N))
    assert full_rows(elsewhere, g) == pytest.approx(P_plus, rel=1e-8)  # one law at every charge
    for P in laws:  # KL(μ ‖ P⁺) is finite: joint convexity
        assert math.isfinite(kl_rows_mine(g, P, P_plus))
    for k in range(6):  # (a): competitors at other charges, strictly positive or on a closed face
        other = charge_spec(CHARGES[k % 4], g, rng)
        comp = g.price(charge=other, shares=O.random_shares(g, rng, 1.5))
        Q = comp.probabilities.array
        if k >= 4:
            closed = comp.shares.array.copy()
            rows_with_two = [R for R in range(len(g.n)) if np.sum(g.prod_rule == R) >= 2]
            if not rows_with_two:
                continue
            R = rows_with_two[int(rng.integers(len(rows_with_two)))]
            p = np.flatnonzero(g.prod_rule == R)[int(rng.integers(np.sum(g.prod_rule == R)))]
            closed[p] = 0.0
            closed[g.prod_rule == R] *= g.n[R] / closed[g.prod_rule == R].sum()
            try:
                Q = full_rows(install(comp, closed), g)
            except scfg.Refused:
                continue  # the face fails the gate: no closed share vector there
        gap, kl = cross_gap(N, P_plus, Q), kl_rows_mine(g, P_plus, Q)
        if math.isinf(gap) or math.isinf(kl):
            assert math.isinf(gap) and math.isinf(kl)
            continue
        assert gap == pytest.approx(kl, rel=1e-7, abs=1e-10)
        assert kl > 1e-12 or np.allclose(Q, P_plus, atol=1e-6)
        if k < 4:
            assert comp.divergence(est.priced) >= 0  # the package's own reading exists; mine is the oracle
            assert scfg.measure.divergence(est.priced, comp) == pytest.approx(kl, rel=1e-6, abs=1e-10)


@pytest.mark.parametrize("family", CHARGES)
def test_every_law_on_a_finite_language(family):
    """(a), (b) against laws that are no grammar's: on the acyclic shape, `μ` a random probability vector on its seven
    derivations (some with zero mass, so some rules may go unvisited): exact divergences by enumeration satisfy the
    Pythagorean identity for every competitor; `P⁺`'s derivation law has `μ`'s expected uses and every statistic's mean;
    `KL(μ ‖ P⁺)` is finite; at a rule `μ` never visits the M-step keeps the base's row (VI.40(e)'s last clause), and a
    competitor differing only there is exactly as close (uniqueness only on the visited rules)."""
    g = acyclic()
    counts, _ = X.all_derivations(g, g.start_index, 3)
    assert len(counts) == 7
    rng = np.random.default_rng([4040, CHARGES.index(family)])
    spec = charge_spec(family, g, rng)

    def law_on(P):  # P(τ) = Π_u P(p_u), zero on a derivation using a production of probability zero
        dead = (counts[:, P <= 0] > 0).any(axis=1)
        return np.where(dead, 0.0, np.exp(counts @ np.log(np.where(P > 0, P, 1.0))))

    def kl(a, b):
        used = a > 0
        if np.any(used & (b <= 0)):
            return math.inf
        return float(a[used] @ np.log(a[used] / b[used]))

    for trial in range(6):
        mu = rng.dirichlet(np.ones(7)) * (rng.uniform(size=7) < 0.7)
        if trial == 0:  # `S → c` alone: `A` and `B` go unvisited
            mu = counts[:, 1].astype(float)
        if mu.sum() == 0:
            mu[0] = 1.0
        mu /= mu.sum()
        N = mu @ counts
        base = g.price(charge=spec, shares=O.random_shares(g, rng))
        est = em_round(base, g.production_map(N))
        P_plus = full_rows(est, g)
        lp = law_on(P_plus)
        assert lp.sum() == pytest.approx(1.0, abs=1e-12)
        assert lp @ counts == pytest.approx(N, abs=1e-12)  # (b)
        assert math.isfinite(kl(mu, lp))
        unvisited = np.bincount(g.prod_rule, N, minlength=len(g.n)) == 0
        assert unvisited.sum() == (2 if trial == 0 else 0)
        assert est.shares.array[unvisited[g.prod_rule]] == pytest.approx(base.shares.array[unvisited[g.prod_rule]])
        for k in range(5):
            Q = g.price(charge=charge_spec(CHARGES[k % 4], g, rng), shares=O.random_shares(g, rng)).probabilities.array
            lq = law_on(Q)
            assert kl(mu, lq) == pytest.approx(kl(mu, lp) + kl(lp, lq), rel=1e-10, abs=1e-12)
            if unvisited.any():  # Q agreeing with P⁺ on the visited rules is exactly as close
                Q2 = np.where(unvisited[g.prod_rule], Q, P_plus)
                assert kl(mu, law_on(Q2)) == pytest.approx(kl(mu, lp), rel=1e-10, abs=1e-12)


def test_em_s_m_step_at_the_posterior_mixture_is_an_instance():
    """(c)(ii): on the acyclic shape, observations (sets of derivations, weights `α`) at a pricing `P_m`: the posterior mixture
    `μ = Σ_i α_i P_m(· | O_i) / Σ α`, enumerated; EM's round (`em_round` at the posterior counts) has `μ`'s expected uses and
    satisfies the Pythagorean identity at `μ` exactly."""
    g = acyclic()
    counts, _ = X.all_derivations(g, g.start_index, 3)
    rng = np.random.default_rng(402)
    for _ in range(4):
        priced = g.price(charge=O.random_charge(g, rng, 0.1, 10), shares=O.random_shares(g, rng))
        lp_m = np.exp(counts @ np.log(priced.probabilities.array))
        mu = np.zeros(7)
        for _ in range(3):
            obs = rng.uniform(size=7) < 0.5
            if obs.any():
                mu += rng.uniform(0.5, 2) * np.where(obs, lp_m, 0.0) / lp_m[obs].sum()
        mu /= mu.sum()
        N = mu @ counts
        P_plus = full_rows(em_round(priced, g.production_map(N)), g)
        lp = np.exp(counts @ np.log(np.where(P_plus > 0, P_plus, 1e-300)))
        assert lp @ counts == pytest.approx(N, abs=1e-12)
        Q = g.price(shares=O.random_shares(g, rng)).probabilities.array
        lq = np.exp(counts @ np.log(Q))
        used = mu > 0
        lhs = float(mu[used] @ np.log(mu[used] / lq[used]))
        rhs = float(mu[used] @ np.log(mu[used] / lp[used])) + float(lp[lp > 0] @ np.log(lp[lp > 0] / lq[lp > 0]))
        assert lhs == pytest.approx(rhs, rel=1e-10)


@pytest.mark.parametrize("family", ["unit", "random"])
def test_the_merge_back_is_an_instance(grammar, family):
    """(c)(iii): the forgotten law `μ = φ_* P♯` of an annotated pricing (every coarse production's expected uses the sum of
    its copies', by my own forgetting map): `merge_back` is the M-step there, `t^{P⁺} = t^μ`, and the Pythagorean identity
    holds for competitors on the coarse grammar. Shapes with one rule are skipped (only the start, whose annotation would
    split it: no refinement here)."""
    g = grammar
    rest = [R for R in g.rules if g.start != R]
    if not rest:
        assert len(g.rules) == 1
        pytest.skip("one rule: the start is never annotated")
    rng = np.random.default_rng([4033, len(g.productions)])
    p = g.price(charge=charge_spec(family, g, rng), shares=O.random_shares(g, rng))
    change = p.annotate({rest[0]: 2})
    fine = change.grammar
    pos = g.production_positions
    over = np.array([pos[change.correspondence[q.key][0]] for q in fine.productions])
    pf = fine.price(charge=charge_spec(family, fine, rng), shares=O.random_shares(fine, rng, 1.5))
    Pf = pf.probabilities.array
    N = np.bincount(over, uses_mine(fine, Pf), minlength=len(g.productions))
    mb = merge_back(pf, change, base_shares=p)
    assert mb.forgotten_counts.array == pytest.approx(N, rel=1e-9, abs=1e-14)
    P_plus = full_rows(mb.estimate, g)
    assert uses_mine(g, P_plus) == pytest.approx(N, rel=1e-8, abs=1e-12)
    for _ in range(3):
        Q = g.price(charge=charge_spec("step", g, rng), shares=O.random_shares(g, rng, 1.5)).probabilities.array
        assert cross_gap(N, P_plus, Q) == pytest.approx(kl_rows_mine(g, P_plus, Q), rel=1e-7, abs=1e-10)


# ------------------------------------------------------------------------------------------------- (c)(i)
@pytest.mark.parametrize("family", CHARGES)
def test_the_plug_in_reproduces_the_weighted_mean_accumulated_charge(grammar, family):
    """(c)(i), first sentence: at a weighted corpus the plug-in's output has, at every charge `γ'` (four tried), expected
    charge `Σ_i ω_i Γ_{γ'}(τ_i) / Σ_i ω_i` (my own sum over the corpus's nodes)."""
    g = grammar
    rng = np.random.default_rng([401, len(g.productions), CHARGES.index(family)])
    truth = X.make(g, 3, rho_max=0.7).priced()
    corpus = truth.sample(60, seed=np.random.default_rng(11))
    omega = rng.uniform(0.2, 3.0, len(corpus))
    est = scfg.estimate(g.price(charge=charge_spec(family, g, rng)), Corpus(corpus, omega))
    P = full_rows(est, g)
    for other in CHARGES:
        gp = gamma_of(charge_spec(other, g, rng), g)
        keyed = {q.key: gp[k] for k, q in enumerate(g.productions)}
        mean = sum(w * d.accumulated_charge(keyed) for d, w in zip(corpus, omega)) / omega.sum()
        assert O.expected_charge_of_law(g, gp, P)[g.start_index] == pytest.approx(mean, rel=1e-9)


@pytest.mark.slow
@pytest.mark.parametrize("family", ["step", "diversity"])
def test_the_plug_in_s_expected_charge_is_unbiased_at_every_sample_size(grammar, family):
    """(c)(i), second sentence (Monte Carlo): unweighted draws from `m_true` at `γ`; over 300 replicate corpora of `n = 1` and
    `n = 4` draws the mean of `Γ̂^pl(s)` (the expected charge at `γ` of the plug-in's output) lies within 5 standard errors of
    `Γ̄_{γ,m_true}(s)`."""
    g = grammar
    rng = np.random.default_rng([4011, len(g.productions)])
    spec = charge_spec(family, g, rng)
    gamma = gamma_of(spec, g)
    inst = X.make(g, 5, rho_max=0.6)
    truth = g.import_probabilities(g.production_map(inst.P), charge=spec)
    target = O.expected_charge_of_law(g, gamma, truth.probabilities.array)[g.start_index]
    base = g.price(charge=spec)
    for n in (1, 4):
        draws = truth.sample(300 * n, seed=np.random.default_rng([n, 17]))
        values = np.array([O.expected_charge_of_law(g, gamma, full_rows(scfg.estimate(base, draws[i * n:(i + 1) * n]),
                                                                        g))[g.start_index] for i in range(300)])
        assert abs(values.mean() - target) <= 5 * values.std(ddof=1) / math.sqrt(300) + 1e-12


# ------------------------------------------------------------------------------------------------- (d)
def test_witness_share_mixing_is_not_the_average_at_two_charges():
    """(d)(i): `P_A = (0.9, 0.1; 0.2, 0.8)` and its mirror; the midpoint of their share vectors read off at each charge prices
    `P(R₁ → ⟨R₂⟩⟨R₂⟩ | R₁) ≈ 0.426` (< 11/20) at the unit charge and `≈ 0.587` (> 11/20) at `(1, 3; 1, 0.5)`; the average of
    (c)(iv) at equal proportions from `R₁` (my visits formula, and `em_round` at the averaged uses) is `11/20` at both."""
    W = W_VI_40_d
    g = W.share_mixing()
    pA = g.price(charge=scfg.UnitCharge(), shares=W.SHARES_A)
    pB = g.price(charge=scfg.UnitCharge(), shares=W.SHARES_B)
    assert pA.probabilities.array == pytest.approx(W.ROWS_A, abs=1e-12)
    assert pB.probabilities.array == pytest.approx(W.ROWS_B, abs=1e-12)
    PA, PB = pA.probabilities.array, pB.probabilities.array
    vA, vB = visits_mine(g, PA)[0], visits_mine(g, PB)[0]
    assert (vA * PA[0] + vB * PB[0]) / (vA + vB) == pytest.approx(W.AVERAGE_I, abs=1e-12)
    N = (uses_mine(g, PA) + uses_mine(g, PB)) / 2
    for charge, mid_value, side in ((scfg.UnitCharge(), W.MIDPOINT_UNIT_I, -1), (W.charge_i(), W.MIDPOINT_CHARGE_I, 1)):
        mA = g.import_probabilities(g.production_map(PA), charge=charge).shares.array
        mB = g.import_probabilities(g.production_map(PB), charge=charge).shares.array
        mid = g.price(charge=charge, shares=(mA + mB) / 2).probabilities.array[0]
        assert mid == pytest.approx(mid_value, abs=5e-4)
        assert (mid - W.AVERAGE_I) * side > 0
        avg = em_round(g.price(charge=charge), g.production_map(N)).priced.probabilities.array[0]
        assert avg == pytest.approx(W.AVERAGE_I, abs=1e-10)


def test_witness_the_share_midpoint_falls_below_both_ends():
    """(d)(ii): `Γ̄(S) ≈ 3.996`, `≈ 4.023` at the ends and `≈ 3.446` at the share midpoint (the package and my own fixed
    point), below both; the average of (c)(iv) at equal proportions has `Γ̄(S)` the mean of the ends, between them."""
    W = W_VI_40_d
    g = W.share_average_chain()
    ends = []
    for sh in (W.SHARES_FIRST, W.SHARES_SECOND):
        p = g.price(charge=scfg.UnitCharge(), shares=sh)
        mine = O.solve_fixed_point(g, np.ones(4), p.shares.array)[0]
        assert p.solved_charge.array[0] == pytest.approx(mine, rel=1e-9)
        ends.append(p)
    assert [e.solved_charge.array[0] for e in ends] == pytest.approx(list(W.ENDS_II), abs=5e-4)
    mid = g.price(charge=scfg.UnitCharge(), shares=(ends[0].shares.array + ends[1].shares.array) / 2)
    assert mid.solved_charge.array[0] == pytest.approx(W.MIDPOINT_II, abs=5e-4)
    assert mid.solved_charge.array[0] < min(e.solved_charge.array[0] for e in ends)
    N = (uses_mine(g, ends[0].probabilities.array) + uses_mine(g, ends[1].probabilities.array)) / 2
    avg = from_expected_counts(g, g.production_map(N), charge=scfg.UnitCharge())
    assert avg.solved_charge.array[0] == pytest.approx(np.mean([e.solved_charge.array[0] for e in ends]), rel=1e-9)


# ------------------------------------------------------------------------------------------------- (e)
def read_off_mine(g, gamma, P):
    return O.read_off(g, gamma, P)


@pytest.mark.parametrize("family", CHARGES)
def test_the_plug_in_at_draws_of_a_mixture_tends_to_its_m_step(grammar, family):
    """(e), Monte Carlo at 4000 draws from a mixture `μ` of two pricing outputs (no grammar's law in general): the plug-in's
    rows lie within 5 standard errors of `P⁺_μ`'s at every production (delta method on the count ratios); on the full arm
    its shares lie within 5 standard errors of `m⁺_μ` (my own read-off's Jacobian applied to the rows' influence)."""
    g = grammar
    rng = np.random.default_rng([4050, len(g.productions), CHARGES.index(family)])
    laws = [g.import_probabilities(g.production_map(X.make(g, seed, rho_max=0.6).P)) for seed in (1, 2)]
    fr = np.array([0.35, 0.65])
    N = sum(f * uses_mine(g, P.probabilities.array) for f, P in zip(fr, laws))
    spec = charge_spec(family, g, rng)
    base = g.price(charge=spec, shares=O.random_shares(g, rng))
    plus = em_round(base, g.production_map(N))
    P_plus = full_rows(plus, g)
    n = 4000
    which = rng.uniform(size=n) < fr[0]
    draws = list(laws[0].sample(int(which.sum()), seed=np.random.default_rng(1))) + list(
        laws[1].sample(int(n - which.sum()), seed=np.random.default_rng(2)))
    pos = g.production_positions
    Xc = np.zeros((n, len(g.productions)))
    for i, d in enumerate(draws):
        for node in d.nodes():
            Xc[i, pos[node.production.key]] += 1
    est = scfg.estimate(base, draws)
    rows = full_rows(est, g)
    XR = np.zeros_like(Xc)
    for R in range(len(g.n)):
        XR[:, g.prod_rule == R] = Xc[:, g.prod_rule == R].sum(axis=1, keepdims=True)
    mean_R = XR.mean(axis=0)
    influence = (Xc - P_plus * XR) / np.where(mean_R > 0, mean_R, 1.0)
    se = influence.std(axis=0, ddof=1) / math.sqrt(n)
    assert np.all(np.abs(rows - P_plus) <= 5 * se + 1e-12)
    if family == "diversity":
        return
    gamma = gamma_of(spec, g)
    assert read_off_mine(g, gamma, P_plus) == pytest.approx(plus.shares.array, rel=1e-7)
    assert read_off_mine(g, gamma, rows) == pytest.approx(est.shares.array, rel=1e-7)
    J = np.zeros((len(rows), len(rows)))
    h = 1e-6
    for p in range(len(rows)):
        bump = P_plus.copy()
        bump[p] += h
        bump[g.prod_rule == g.prod_rule[p]] /= bump[g.prod_rule == g.prod_rule[p]].sum()
        J[:, p] = (read_off_mine(g, gamma, bump) - plus.shares.array) / h
    se_m = (influence @ J.T).std(axis=0, ddof=1) / math.sqrt(n)
    assert np.all(np.abs(est.shares.array - plus.shares.array) <= 5 * se_m + 1e-9)


def test_the_plug_in_keeps_the_base_row_at_a_rule_the_law_never_visits():
    """(e), last clause (`arm_mStep_of_ruleMass_eq_zero`): draws from a law on the acyclic shape that never leaves the start
    (`S → c` always): the plug-in of any number of draws, and the M-step at that law, keep the base's rows at `A` and `B`."""
    g = acyclic()
    rng = np.random.default_rng(406)
    base = g.price(charge=O.random_charge(g, rng, 0.1, 10), shares=O.random_shares(g, rng))
    exit_at_once = scfg.Derivation(g.productions[1])  # S → c: the one derivation of the law
    draws = [exit_at_once] * 50
    N = np.zeros(len(g.productions))
    N[1] = 1.0
    plus = em_round(base, g.production_map(N))
    off = g.prod_rule != g.start_index
    for n in (1, 10, 50):
        est = scfg.estimate(base, draws[:n])
        assert est.shares.array[off] == pytest.approx(base.shares.array[off], rel=1e-12)
    assert plus.shares.array[off] == pytest.approx(base.shares.array[off], rel=1e-12)
