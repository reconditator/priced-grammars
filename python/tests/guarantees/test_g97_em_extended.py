"""G97 - EM in shares extended: the MAP round and the generalised round.

Guarantee G97 (quoted):

    "EM in shares extended. The MAP round adds a prior's pseudo-counts — a base pricing's expected uses, G87's prior
    — to every round's guessed counts: every round is then a strictly positive share vector (no production is ever
    zeroed), the augmented fit never falls, and on finite observations every limit point of the rounds is strictly
    positive, so only the ridge case of EM's convergence remains open there; a uniform pseudo-count, read as
    frequencies, can tip a grammar with a cyclic component out of the safe zone, and the flow-conserving prior never
    can (VI.33). The generalised round: any candidate share vector (a closed one where it is gated) that scores the
    guessed counts at least as well as the current one does not lower the fit, so damped, averaged and smoothed
    rounds, and partial rounds in shares, are offered with that check; without it a damped round can lower the fit (a
    stated witness; VI.34)."

Guarantee G97 (VI.33, VI.34): the MAP round adds a prior's pseudo-counts (a base pricing's expected uses, G87's) to
each round's guessed counts; every round is strictly positive and the augmented fit never falls; on finite observations
every limit point is strictly positive. A damped, averaged, smoothed or partial round is taken only when it scores the
guessed counts at least as well (Q_m(m') >= Q_m(m)), and then its fit rises too; a partial round is taken in shares
(the plain round's share rows on the chosen rules, the current share rows elsewhere): a share vector, so it is always
subcritical, offered with the same check.

Checked, against my own E-step (`l3oracle.Obs`), expected uses, count system, share map and fit:
  * THE MAP ROUND (VI.33(a)): on every battery shape, the round's shares are my share map at the count system of
    N_m + N^pr t0_s; strictly positive; output N^pr_m(p) / N^pr_m(R) at every rule;
  * MAP-EM ON RANDOM GRAMMARS (VI.33(b),(c)): from random strictly positive starts, random partly seen data, random
    bases and strengths (0.1, 1, 10): every round strictly positive (no mask), LL^pr (my own: the observations' fit
    plus N^pr sum t0 ln P) nondecreasing to 1e-12, every output row above N^pr t0(p) / (N^pr v0(R) + W B) (W the total
    observation weight, B the largest derivation size among the observations; the book's W = 1), the last of 60
    rounds included (the limit points are strictly positive);
  * WITNESS VI.33(d): on S -> <S><S><S> | a at the unit charge with the observation "a": the uniform pseudo-count row
    c/(2c+1) - THE COMMUNITY'S SMOOTHING, A ROW COMPUTED IN THIS TEST ONLY AND NEVER INSTALLED (IMPORT refuses it) - has
    mean 3c/(2c+1): radius one at c = 1, above one beyond; the MAP round at equal shares gives
    P(stay) = N^pr t0(stay) / (N^pr v0(S) + 1) <= P0(stay) = Γ̄/(2(1+3Γ̄)) ≈ 0.13962 at every strength, Γ̄(S) = (2+√10)/3,
    and MAP-EM keeps P(stay) below 1/3 at every round;
  * THE CHECK (VI.34(a),(b)): VI.9(e)(ii)'s damped round (9/10) m + (1/10) m+ fails the check
    (ln Q_m(damped) ≈ -1.5094 < ln Q_m(m) ≈ -1.4705) and its fit falls (0.4439 -> 0.4270); the iteration offered it
    takes the plain round instead. On random grammars every candidate passing the check (random share vectors, share
    mixtures, partial rounds) raises the fit to 1e-10, and every candidate whose fit falls fails the check;
  * THE PARTIAL ROUND IN SHARES (VI.34(b),(c)): on random grammars its shares are the plain round's on the
    chosen rules and the current iterate's elsewhere; it always prices (my own solve: proper rows, radius below one);
    my own Q_m of its output is the offer's, and it is accepted exactly when my own check passes; `generalised_em`
    with partial proposals never lowers my own fit. THE SPLICE WITNESS, MEASURED (VI.34(c)): S -> <A><A> | a,
    A -> <S> | b with the laws (0.9, 0.1; 0.1, 0.9) and (0.1, 0.9; 0.9, 0.1) (radius √0.18 each): the spliced ROWS
    (S's from the first, A's from the second) have radius √1.62 ≈ 1.27 — ROWS COMPUTED IN THIS TEST ONLY, NEVER
    OFFERED; the partial round in shares on {A} from the first law at counts whose ratios are the second prices with
    radius 0.9005, Q_m from -3.04809 to -1.31705 (accepted); on {S}, radius 0.2286, Q_m -0.80331; on {S, A}, the
    plain round (radius √0.18), Q_m -0.47573; `generalised_em` alternating {A} and {S} on the observations "a" (1)
    and "b b" (2) raises my own fit -2.93475 -> -2.66225 -> -1.90954 and holds it (never lower). On random grammars
    some single-rule partial rounds fail the check and are reported, not taken (4 of 105).
"""

import itertools
import math

import l3oracle as L
import moracle as MO
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import Derivation
from scfg.estimation import (
    complete_counts,
    em_round,
    expected_fit,
    generalised_em,
    map_em,
    map_round,
    map_row_bound,
    offer,
    offer_mixture,
    offer_partial,
    prior_counts,
)


class ObsCounts:
    """My E-step as a count function that also reads its fit (the `log_fit` protocol of `em`)."""

    def __init__(self, obs):
        self.obs = obs

    def __call__(self, priced):
        return self.obs.estep(priced)

    def log_fit(self, pricing, original, kept):
        return self.obs.log_fit(pricing)


def observations(g, rng, max_size):
    D = None
    for cap in (max_size, 5, 4, 3):
        try:
            D = MO.enumerate_counts(g, cap, limit=60_000)
            break
        except pytest.skip.Exception:
            pass
    if D is None:
        pytest.skip("too many derivations")
    rows = np.concatenate([D[g.start_index][n] for n in range(1, cap + 1) if len(D[g.start_index][n])]).astype(float)
    items = []
    for _ in range(int(rng.integers(2, 5))):
        k = int(rng.integers(1, min(len(rows), 12) + 1))
        sel = rng.choice(len(rows), size=k, replace=False)
        items.append((float(np.exp(rng.normal(0, 0.7))), rows[sel]))
    return items


def own_prior_term(g, P, U0, strength):
    return float(strength * np.dot(U0, np.log(P)))


# ------------------------------------------------------------------------------------------------ the MAP round
@pytest.mark.parametrize("seed", range(2))
def test_map_round_is_the_share_map_of_the_augmented_counts(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 97])
    base = L.thin(g, seed=seed + 1, rho_max=0.85)
    cur = L.thin(g, seed=seed + 20, spread=1.2, rho_max=0.85)
    obs = L.Obs(g, observations(g, rng, 5))
    p = g.price(charge=base.gamma, shares=cur.m)
    N = obs.estep(p)
    U0 = L.uses(g, base.P)
    for strength in (0.1, 1.0, 10.0):
        est = map_round(p, N, strength, prior=base.priced())
        assert est.masked == () and np.all(est.shares.array > 0)
        plus = N + strength * U0
        assert np.allclose(prior_counts(base.priced(), strength), strength * U0, rtol=1e-8, atol=1e-12)
        gbar, _ = L.count_system(g, base.gamma, plus)
        assert np.allclose(est.shares.array, L.share_map(g, base.gamma, plus, gbar, base.m), rtol=1e-8)
        NR = np.bincount(g.prod_rule, plus, minlength=len(g.n))
        assert est.priced.probabilities.array == pytest.approx(plus / NR[g.prod_rule], rel=1e-7)


@pytest.mark.parametrize("seed", range(2))
@pytest.mark.parametrize("strength", [0.1, 1.0, 10.0])
def test_map_em_strictly_positive_augmented_fit_never_falls_rows_bounded(grammar, seed, strength):
    g = grammar
    rng = np.random.default_rng([seed, 33])
    base = L.thin(g, seed=seed + 3, rho_max=0.85)
    start = g.price(charge=base.gamma, shares=O.random_shares(g, rng, 1.0))
    items = observations(g, rng, 5)
    obs = L.Obs(g, items)
    B = max(float(C.sum(axis=1).max()) for _, C in items)  # the largest derivation size among the observations
    W = sum(a for a, _ in items)
    run = map_em(start, ObsCounts(obs), rounds=60, strength=strength, prior=base.priced(), max_size=B)
    U0 = L.uses(g, base.P)
    v0 = L.visits(g, base.P)
    bound = strength * U0 / (strength * v0[g.prod_rule] + W * B)
    assert np.allclose(map_row_bound(base.priced(), strength, B, W), bound, rtol=1e-8)
    prev = obs.log_fit(start) + own_prior_term(g, start.probabilities.array, U0, strength)
    assert run.fits[0] == pytest.approx(prev, rel=1e-9)
    for est, reported in zip(run.rounds, run.fits[1:]):
        assert est.masked == () and np.all(est.shares.array > 0)        # strictly positive: no mask
        assert L.is_share_vector(g, est.shares.array)
        assert L.own_certificate(est.priced)[0] > 0                      # it is subcritical
        P = est.priced.probabilities.array
        assert np.all(bound * (1 - 1e-9) <= P)                           # VI.33(c)'s bound
        cur = obs.log_fit(est.priced) + own_prior_term(g, P, U0, strength)
        assert cur >= prev - 1e-12, (cur, prev)                          # LL^pr never falls
        assert reported == pytest.approx(cur, rel=1e-9)
        prev = cur
    last = run.rounds[-1].priced.probabilities.array
    assert last.min() > 0 and np.all(last >= bound * (1 - 1e-9))         # the limit points stay strictly positive


def test_map_em_on_complete_data_never_masks():
    """A production the data never uses is masked by a plain round (VI.9(b)) and never by a MAP round."""
    g = scfg.Grammar.from_text('S -> "a" | "b" | "c"')
    trees = [Derivation(g.production("S", 1)), Derivation(g.production("S", 2))]
    run = map_em(g.price(), complete_counts(scfg.Corpus(trees)), rounds=3, strength=1.0, max_size=1)
    for est in run.rounds:
        assert est.masked == ()
        # output (cnt + N^pr t0) / (cnt(R) + N^pr): (0 + 1/3, 1 + 1/3, 1 + 1/3) / 3
        assert est.priced.probabilities.array == pytest.approx([1 / 9, 4 / 9, 4 / 9])
    assert np.all(np.diff(run.fits) >= -1e-12)


# ------------------------------------------------------------------------------------------- witness VI.33(d)
TRIPLE = scfg.Grammar.from_text('S -> S S S | "a"')


def test_witness_uniform_pseudocount_tips_out_the_map_round_never_does():
    g = TRIPLE
    # THE COMMUNITY'S SMOOTHING (witness only, never installed): the one-node observation "a" plus the same
    # pseudo-count c on both productions, read as frequencies: the row (c, 1 + c) / (2c + 1)
    for c, expect in ((0.5, "sub"), (1.0, "critical"), (2.0, "super"), (10.0, "super")):
        row = np.array([c, 1.0 + c]) / (2 * c + 1)
        assert row[0] == pytest.approx(c / (2 * c + 1))
        radius = O.rho(O.mean_matrix(g, row))
        assert radius == pytest.approx(3 * c / (2 * c + 1), rel=1e-12)
        if expect == "critical":
            assert radius == pytest.approx(1.0, abs=1e-12)
        elif expect == "super":
            assert radius > 1.0
        if expect != "sub":
            with pytest.raises(scfg.Refused):  # IMPORT's test refuses the row: nothing installs it
                g.import_probabilities(row)
    # the flow-conserving prior at m0 = equal shares, unit charge: subcritical at every strength
    p0 = g.price()
    assert np.all(p0.charge.array == 1.0)
    gbar = (2 + math.sqrt(10)) / 3
    assert 3 * gbar**2 - 4 * gbar - 2 == pytest.approx(0.0, abs=1e-12)
    assert p0.solved_charge.array[0] == pytest.approx(gbar, rel=1e-10)
    P0 = gbar / (2 * (1 + 3 * gbar))
    assert pytest.approx(0.13962, abs=1e-5) == P0 and p0.probabilities.array[0] == pytest.approx(P0, rel=1e-10)
    v0 = L.visits(g, p0.probabilities.array)[0]
    t0 = v0 * P0
    N = np.array([0.0, 1.0])  # the one-node derivation `a`, weight one
    for strength in (1e-3, 0.1, 1.0, 10.0, 1e3, 1e6):
        est = map_round(p0, N, strength)
        stay = est.priced.probabilities.array[0]
        assert stay == pytest.approx(strength * t0 / (strength * v0 + 1), rel=1e-9)
        assert 0 < stay <= P0 < 1 / 3
        assert 3 * stay < 1  # the mean: subcritical
    # MAP-EM from m0 on that observation: every round keeps P(stay) below P0 and the augmented fit rises
    count_fn = complete_counts(scfg.Corpus([Derivation(g.production("S", 1))]))
    for strength in (0.1, 1.0, 10.0):
        run = map_em(p0, count_fn, rounds=20, strength=strength, max_size=1)
        assert all(0 < e.priced.probabilities.array[0] <= P0 + 1e-12 for e in run.rounds)
        assert np.all(np.diff(run.fits) >= -1e-12)


# ----------------------------------------------------------------------------------------- the check (VI.34)
DAMP = scfg.Grammar.from_text('S -> A A | ε [cost=49] | A [cost=49]\nA -> ε | ε [cost=49]')
DAMP_GAMMA = np.array([1.0, 50.0, 50.0, 1.0, 50.0])
DAMP_M = np.array([0.5, 1.5, 1.0, 0.5, 1.5])


def damp_obs():
    return L.Obs(DAMP, [(1.0, [np.array([0, 1, 0, 0, 0.0]), np.array([0, 0, 1, 1, 0.0])])])


def test_witness_damped_round_fails_the_check_and_its_fit_falls():
    g, obs = DAMP, damp_obs()
    p = g.price(charge=DAMP_GAMMA, shares=DAMP_M)
    N = obs.estep(p)
    damped = offer_mixture(p, N, 0.9)  # (1 - 9/10) m+ + (9/10) m: the damped round of VI.9(e)(ii)
    assert damped.candidate.shares.array == pytest.approx([9 / 20, 2799 / 1820, 921 / 910, 13 / 20, 27 / 20], abs=1e-9)
    assert damped.q_current == pytest.approx(-1.4705, abs=1e-4)
    assert damped.q_candidate == pytest.approx(-1.5094, abs=1e-4)
    assert not damped.accepted and "not taken" in damped.reason
    Q = expected_fit(p, N)
    assert Q(damped.candidate) == pytest.approx(damped.q_candidate) and Q.at_current == pytest.approx(damped.q_current)
    # my own Q_m: the guessed counts against the candidate's output
    _, P = L.own_rho_of_priced(damped.candidate.priced)
    assert damped.q_candidate == pytest.approx(float(np.dot(N, np.log(P))), rel=1e-9)
    fit0 = np.exp(obs.log_fit(p))
    fit_d = np.exp(L.log_fit_shares(g, DAMP_GAMMA, damped.candidate.shares.array, obs.items))
    assert fit0 == pytest.approx(0.4439, abs=1e-4) and fit_d == pytest.approx(0.4270, abs=1e-4) and fit_d < fit0
    # the plain round passes (it is the maximiser of Q_m), and the iteration offered the damped round takes it instead
    plain = offer(p, N, em_round(p, N))
    assert plain.accepted and plain.q_candidate > damped.q_current
    run = generalised_em(p, ObsCounts(obs), rounds=1, propose=lambda cur, n, step: offer_mixture(cur, n, 0.9, step=step))
    assert not run.offers[0].accepted
    assert run.rounds[0].shares.array == pytest.approx([0, 171 / 91, 102 / 91, 2, 0.0], abs=1e-9)
    assert np.exp(obs.log_fit(run.priced)) == pytest.approx(1.0)


@pytest.mark.parametrize("seed", range(3))
def test_every_candidate_passing_the_check_raises_the_fit(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 34])
    inst = L.thin(g, seed=seed + 1, spread=1.0, rho_max=0.9)
    items = observations(g, rng, 5)
    obs = L.Obs(g, items)
    p = inst.priced()
    N = obs.estep(p)
    fit0 = L.log_fit_shares(g, inst.gamma, inst.m, items)
    step = em_round(p, N)
    candidates = []
    for spread in (0.05, 0.3, 1.0):
        for _ in range(4):
            candidates.append(offer(p, N, O.random_shares(g, rng, spread)))
            near = (1 - 0.1) * step.shares.array + 0.1 * O.random_shares(g, rng, spread)
            candidates.append(offer(p, N, near))
    for theta in (0.0, 0.1, 0.5, 0.9, 0.99):
        candidates.append(offer_mixture(p, N, theta, step=step))
        candidates.append(offer_mixture(p, N, theta, other=O.random_shares(g, rng, 1.0), step=step))
    rules = list(g.rules)
    for _ in range(6):
        pick = [r for r in rules if rng.random() < 0.5] or [rules[0]]
        part = offer_partial(p, N, pick, step=step)
        assert part.kind == "partial" and part.candidate is not None  # a share vector: it always prices
        check_partial_in_shares(g, inst.gamma, inst.m, inst.P, N, step, pick, part)
        candidates.append(part)
    passed = 0
    for c in candidates:
        if c.candidate is None:
            continue
        fit = L.log_fit_shares(g, inst.gamma, c.candidate.shares.array, items)
        if c.accepted:
            passed += 1
            assert fit >= fit0 - 1e-10, (c.kind, fit, fit0)   # VI.34(a)
        if fit < fit0 - 1e-10:
            assert not c.accepted                              # a falling fit fails the check
    assert passed >= 3


def test_generalised_em_takes_only_passing_rounds(grammar):
    g = grammar
    rng = np.random.default_rng(7)
    inst = L.thin(g, seed=2, spread=1.0, rho_max=0.9)
    obs = L.Obs(g, observations(g, rng, 5))
    run = generalised_em(inst.priced(), ObsCounts(obs), rounds=6,
                         propose=lambda cur, n, step: offer_mixture(cur, n, 0.5, step=step))
    prev = obs.log_fit(inst.priced())
    for est, off in zip(run.rounds, run.offers):
        cur = obs.log_fit(est.priced)
        assert cur >= prev - 1e-9
        prev = cur
        if off.accepted:
            assert est is off.candidate


# ------------------------------------------------------------------------------------------ the partial round
def check_partial_in_shares(g, gamma, m, P, N, step, pick, part):
    """The partial round in shares against my own pricing: the plain round's share rows on `pick`, the current
    ones elsewhere; it prices (proper rows, radius below one); my own Q_m; accepted exactly when my check passes."""
    chosen = np.isin(g.prod_rule, [g.rules.index(r) for r in pick])
    want = np.where(chosen, step.shares.array, m)
    assert part.candidate.shares.array == pytest.approx(want, rel=1e-12, abs=1e-15)
    rho, _ = L.own_rho_of_priced(part.candidate.priced)
    assert rho < 1                                                         # it is subcritical: no sign check
    _, Pc = L.zero_safe_pricing(g, gamma, want)
    q0, q = L.finite_loglik(P, N), L.finite_loglik(Pc, N)
    assert part.q_current == pytest.approx(q0, rel=1e-9, abs=1e-12)
    assert part.q_candidate == pytest.approx(q, rel=1e-7, abs=1e-10)
    margin = abs(q - q0) > 1e-7 * (1 + abs(q0))
    if margin:
        assert part.accepted == (q >= q0)                                  # accepted exactly when the check passes
    return q0, q, rho


SPLICE = scfg.Grammar.from_text('S -> A A | "a"\nA -> S | "b"')
FIRST = np.array([0.9, 0.1, 0.1, 0.9])
SECOND = np.array([0.1, 0.9, 0.9, 0.1])


def test_witness_splice_is_measured_and_the_partial_round_in_shares_prices():
    g = SPLICE
    assert O.rho(O.mean_matrix(g, FIRST)) == pytest.approx(math.sqrt(0.18), rel=1e-9)
    assert O.rho(O.mean_matrix(g, SECOND)) == pytest.approx(math.sqrt(0.18), rel=1e-9)
    splice = np.concatenate([FIRST[:2], SECOND[2:]])  # THE WITNESS, MEASURED: rows computed here, never offered
    assert O.rho(O.mean_matrix(g, splice)) == pytest.approx(math.sqrt(1.62), rel=1e-9) and math.sqrt(1.62) > 1
    current = g.import_probabilities(FIRST)
    N = L.uses(g, SECOND)  # guessed counts whose ratios are the second law
    step = em_round(current, N)
    assert step.priced.probabilities.array == pytest.approx(SECOND, rel=1e-9)
    measured = {}
    for pick in (["A"], ["S"], ["S", "A"]):
        part = offer_partial(current, N, pick)
        assert part.candidate is not None and part.accepted
        measured[tuple(pick)] = check_partial_in_shares(g, current.charge.array, current.shares.array, FIRST, N,
                                                         step, pick, part)
    q0, qA, rhoA = measured[("A",)]
    assert q0 == pytest.approx(-3.0480917, abs=1e-6) and qA == pytest.approx(-1.3170462, abs=1e-6)
    assert rhoA == pytest.approx(0.9005025, abs=1e-6)              # the same choice of rules: it is subcritical
    assert measured[("S",)][1:] == pytest.approx((-0.8033134, 0.2286088), abs=1e-6)
    assert measured[("S", "A")][1:] == pytest.approx((-0.4757312, math.sqrt(0.18)), abs=1e-6)


def test_the_partial_round_in_shares_can_fail_the_check():
    """A share mixture per rule is not the count ratios on the chosen rules: on random grammars some partial rounds
    fail the check, and each is reported, not taken (accepted exactly when my own check passes, as above). Measured:
    105 single-rule offers over the battery, 4 fail."""
    failed = 0
    from grammars import BATTERY
    for make in BATTERY:
        g = make()
        for seed in range(3):
            rng = np.random.default_rng([seed, 341])
            try:
                inst = L.thin(g, seed=seed + 11, spread=1.5, rho_max=0.9)
                items = observations(g, rng, 4)
            except pytest.skip.Exception:
                continue
            obs = L.Obs(g, items)
            p = inst.priced()
            N = obs.estep(p)
            step = em_round(p, N)
            for R in g.rules:
                part = offer_partial(p, N, [R], step=step)
                check_partial_in_shares(g, inst.gamma, inst.m, inst.P, N, step, [R], part)
                failed += not part.accepted
    assert failed > 0


def test_generalised_em_with_partial_rounds_never_lowers_the_fit():
    """Measured on the splice grammar from the first law, with observations "a" (weight 1) and "b b" under S -> A A
    (weight 2), partial rounds alternating {A} and {S}: my own fit after each round."""
    g = SPLICE
    start = g.import_probabilities(FIRST)
    leaf_a = np.array([0, 1, 0, 0.0])                         # S -> a
    pair_b = np.array([1, 0, 0, 2.0])                         # S -> A A, A -> b twice
    obs = L.Obs(g, [(1.0, np.array([leaf_a])), (2.0, np.array([pair_b]))])
    picks = iter([["A"], ["S"]] * 4)
    run = generalised_em(start, ObsCounts(obs), rounds=8,
                         propose=lambda cur, n, step: offer_partial(cur, n, next(picks), step=step))
    fits = [obs.log_fit(start)] + [obs.log_fit(r.priced) for r in run.rounds]
    assert all(b >= a - 1e-10 for a, b in itertools.pairwise(fits))
    assert all(o is not None and o.kind == "partial" for o in run.offers)
    for est, off in zip(run.rounds, run.offers):
        if off.accepted:
            assert est is off.candidate
    assert fits[:3] == pytest.approx([-2.9347482, -2.6622502, -1.9095425], abs=1e-6)   # {A} then {S}: both accepted
    assert fits[-1] == pytest.approx(-1.9095425, abs=1e-6)
