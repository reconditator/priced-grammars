"""G86 - EM in shares: every round is subcritical, the fit never falls; damped rounds are too but their fit can fall.

Guarantee G86 (quoted):

    "EM in shares. When learning from partly seen derivations or from strings, each round guesses the hidden
    derivations by conditioning the current pricing on what was seen and re-estimates the shares from the guessed
    counts, re-solving the pricing equation. Every round is a closed share vector, so its grammar is subcritical (a
    production that no guessed derivation uses is masked), and the fit to the data never falls from one round to the
    next. Damped, averaged and smoothed rounds are share mixtures and subcritical too, but their fit can fall (a witness). A
    string enters as the set of derivations whose ordered yield it is, and no parser enters the statement. Every strictly
    positive fixed point is a stationary point of the fit, and every strictly positive limit point of the rounds is such a
    fixed point (VI.9(d)). The rounds have a limit point among the closed share vectors; at a strictly positive limit
    point the fit converges to the fit there; the iterates converge to a strictly positive limit point whenever it is
    isolated among the strictly positive fixed points, in particular whenever the round has finitely many of those
    (VI.9(d)). … Convergence when the strictly positive
    fixed points near a limit point form a ridge, or when the iterates head to a face, is OPEN."

VI.9(d)′, Convergence (quoted): "From every fed start the rounds have a limit point among the closed share vectors ... At
every strictly positive limit point m̄ the fit's limit ((c)) is the fit at m̄. If moreover m̄ is isolated among the
strictly positive fixed points of the round ..., the share iterates converge to m̄ ... In particular, when the round has
finitely many strictly positive fixed points, every run with a strictly positive limit point converges. Not claimed:
convergence when the strictly positive fixed points near a limit point form a continuum (a ridge: the witness below), and
convergence toward a face."

(VI.9; the E-step is the caller's count function: here my own `l3oracle.Obs.estep` conditions the current pricing on
finite sets of derivations; the fit is ℓ(m) = prod_i P_m(O_i)^{alpha_i}.)

Checked, against my own E-step, share map, fit and solver:
  * M-STEP (a): for a law q of finite mean size (random thin pricings; also with a production at zero, and with root mass 3.5)
    the expected counts N_q are read through `em_round`: the result's shares equal my share map at the solution of the
    count system; its pricing output on every visited rule is N(p)/N(R); it is the fixed-point form m_p proportional to
    N(p) Γ̄_m(p) within each visited rule; unvisited rules keep the current shares (the base);
  * EVERY ROUND IS SUBCRITICAL, THE FIT NEVER FALLS (b, c): on every battery shape, from random strictly positive starts, partly seen
    data (random subsets of the derivations of size <= 6 as observations, random provenance weights), 10 rounds through
    `em`: each iterate is a closed share vector (rows sum to n_R, zeros allowed), its re-priced grammar is proper and
    subcritical (my certificate), productions once masked stay masked, and ln L(m_t) is non-decreasing (1e-9);
  * COMPLETE DATA (e)(i): with singleton observations one round from ANY start is the plug-in estimate (`estimate` with
    that start as the base), and `em` with the complete-data count function is stationary after one round, a masking round
    included;
  * STRINGS (f): observations are all derivations with a given ordered yield, on the ambiguous grammar
    S -> A S | B S | x, A -> a | b, B -> a | c (several derivations per string, genuinely different counts): rounds
    are subcritical and the string fit never falls; on S -> S S | a the data "a" is the one-node derivation;
  * WITNESSES: (b) on S -> S S | eps with the observation "the one-node derivation": from every start the step is
    m+ = (0, 2) and from m = (5/4, 3/4) the fit rises from 3/4 to 1; (d) on S -> S | eps with the observation "every
    derivation" every strictly positive share vector is fixed, e.g. m = (3/2, 1/2): output (1/2, 1/2), Γ̄ = 2, N = (1, 1),
    Γ̄_N = 2; (e)(ii) the damped round on S -> A A | eps | A, A -> eps | eps at charges (1, 50, 50; 1, 50) from
    m = (1/2, 3/2, 1; 1/2, 3/2): fit 40921/92177, the step (0, 171/91, 102/91; 2, 0) has fit 1, the damped round
    (9/10) m + (1/10) m+ has fit 1665107099/3899563151 = 0.4270 < 0.4439 - the fit FALLS; share mixtures of a round
    with strictly positive shares are strictly positive, so they are subcritical;
  * `em`'s final pricing is its last round's.
  * CONVERGENCE (d), a witness of the clauses on one enumerated grammar: S -> a S | T, T -> a T | b with the strings
    a^k b (k = 0..4, weights 3, 2, 3, 2, 1) as observations, each the k + 1 derivations of its yield (enumerated by
    hand). From three strictly positive starts 600 rounds: the fit is nondecreasing and its last increments vanish (the
    fit converges), the share iterates converge (last step below 1e-10) to a strictly positive share vector which one
    more round leaves fixed; there my closed-form fit LL(s, t) = Σ_k w_k ln Σ_j s^j (1−s) t^{k−j} (1−t) (s, t the stay
    outputs) has zero gradient and a negative definite Hessian, so the limit is an isolated stationary point, hence
    isolated among the strictly positive fixed points; and the fit's limit equals the fit at the limit.
NOT CLAIMED, NOT TESTED: convergence on a ridge or toward a face (OPEN). NOT TESTED: VI.9(d)'s stationarity of
strictly positive fixed points in general (a derivative; checked at the convergence witness only). (e)(iii), the local
(pooled) variant (`estimation.local_round`), is tested in `test_g86_local_round.py`.
"""

import collections

import l3oracle as L
import moracle as MO
import numpy as np
import oracle as O
import pytest

import scfg
from scfg import Derivation
from scfg.estimation import complete_counts, em, em_round


def _vec(g, d):
    return L.counts_of(g, [d])


# ----------------------------------------------------------------------------------------------- M-step
@pytest.mark.parametrize("seed", range(3))
@pytest.mark.parametrize("root", [1.0, 3.5])
def test_m_step_is_the_share_map_at_the_count_system(grammar, seed, root):
    g = grammar
    base, q = L.thin(g, seed=seed + 1, rho_max=0.85), L.thin(g, seed=seed + 30, spread=1.3, rho_max=0.85)
    p = base.priced()
    N = root * L.uses(g, q.P)
    est = em_round(p, N)
    gbar_N, vis = L.count_system(g, base.gamma, N)
    want = L.share_map(g, base.gamma, N, gbar_N, base.m)
    assert np.allclose(est.shares.array, want, rtol=1e-8, atol=1e-12)
    assert L.is_share_vector(g, est.shares.array)
    NR = np.bincount(g.prod_rule, N, minlength=len(g.n))
    _, P = L.own_rho_of_priced(est.priced)
    idx = list(est.kept)
    for j, i in enumerate(idx):
        if NR[g.prod_rule[i]] > 0:
            assert P[j] == pytest.approx(N[i] / NR[g.prod_rule[i]], rel=1e-7)
    # the fixed-point form: m_p proportional to N(p) Γ̄_m(p) within each visited rule
    gbar = L.robust_solve(est.priced.grammar, est.priced.charge.array, est.priced.shares.array)
    gbar_prod = O.through_of(est.priced.grammar, est.priced.charge.array, gbar)
    gr = est.priced.grammar
    for r in range(len(gr.n)):
        ix = np.flatnonzero(gr.prod_rule == r)
        a = est.priced.shares.array[ix] / (N[[idx[j] for j in ix]] * gbar_prod[ix])
        assert np.allclose(a, a[0], rtol=1e-6)


@pytest.mark.parametrize("seed", range(6))
def test_m_step_with_zero_counts_masks_and_keeps_the_base_elsewhere(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 1, rho_max=0.8)
    rng = np.random.default_rng(seed)
    multi = [ix for ix in L.rows_of(g) if len(ix) > 1]
    if not multi:
        pytest.skip("no rule with two productions")
    ix = multi[rng.integers(len(multi))]
    Q = inst.P.copy()
    Q[int(rng.choice(ix))] = 0.0
    Q[ix] /= Q[ix].sum()
    if O.rho(O.mean_matrix(g, Q)) > 0.99:
        pytest.skip("the masked law does not finish")
    N = L.uses(g, Q)
    if np.max(np.abs(L.flow_residual(g, N))) > 1e-8:
        pytest.skip("the masked law does not finish")
    est = em_round(inst.priced(), N)
    zero = {i for i in range(len(N)) if N[i] < 1e-14}
    NR = np.bincount(g.prod_rule, N, minlength=len(g.n))
    for i in zero:
        if NR[g.prod_rule[i]] > 0:
            assert est.shares.array[i] == 0.0  # a production no guessed derivation uses is masked
        else:
            assert est.shares.array[i] == pytest.approx(inst.m[i], rel=1e-12)  # unvisited rule: the base's share
    margin, resid = L.own_certificate(est.priced)
    assert margin > 0 and resid < 1e-8


# ------------------------------------------------------------------ every round is subcritical; the fit never falls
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


def run_em(g, p, obs, rounds):
    """My own iteration of `em_round` (the E-step reads the current restricted pricing)."""
    cur, hist = p, []
    for _ in range(rounds):
        est = em_round(cur, obs.estep(cur))
        hist.append(est)
        cur = est.priced
    return hist


@pytest.mark.parametrize("seed", range(3))
def test_every_round_finishes_and_the_fit_never_falls(grammar, seed):
    g = grammar
    rng = np.random.default_rng([seed, 86])
    inst = L.thin(g, seed=seed + 1, spread=1.0, rho_max=0.9)
    items = observations(g, rng, 6)
    obs = L.Obs(g, items)
    p = inst.priced()
    hist = run_em(g, p, obs, 10)
    prev = obs.log_fit(p)
    alive = np.arange(len(g.productions))  # original indices of the productions of the current skeleton
    for est in hist:
        # each round's shares live on the skeleton it was run on (the previous round's mask); zeros are the new masks
        assert len(est.shares.array) == len(alive)
        assert len(est.kept) + len(est.masked) == len(alive)
        assert np.all(est.shares.array[est.kept] > 0)
        grc = est.priced.grammar  # the re-priced grammar: a share vector of its own skeleton, proper, subcritical
        assert L.is_share_vector(grc, est.priced.shares.array)
        margin, resid = L.own_certificate(est.priced)
        assert margin > 0 and resid < 1e-8
        _, P = L.own_rho_of_priced(est.priced)
        new_alive = alive[est.kept]
        assert set(new_alive) <= set(alive)  # once masked, masked
        alive = new_alive
        cur = obs.log_fit(est.priced)
        assert cur >= prev - 1e-9, (cur, prev)  # the fit never falls
        prev = cur
    # `em` is the same iteration; its final pricing is the last round's
    run = em(p, obs.estep, rounds=4)
    assert np.allclose(run.rounds[3].priced.shares.array, hist[3].priced.shares.array, rtol=1e-9, atol=1e-12)
    assert run.priced.shares.array == pytest.approx(run.rounds[-1].priced.shares.array)


@pytest.mark.parametrize("seed", range(3))
def test_every_start_in_the_simplex_has_a_step(grammar, seed):
    """(b): the map m -> m+ sends every strictly positive share vector into the closed simplex."""
    g = grammar
    rng = np.random.default_rng([seed, 5])
    items = observations(g, rng, 5)
    obs = L.Obs(g, items)
    for spread in (0.5, 2.0):
        inst = L.thin(g, seed=seed + 7, spread=spread, rho_max=0.9)
        p = inst.priced()
        est = em_round(p, obs.estep(p))
        assert L.is_share_vector(g, est.shares.array)
        assert L.own_certificate(est.priced)[0] > 0


# ------------------------------------------------------------------------------------------------ complete data
@pytest.mark.parametrize("seed", range(3))
def test_complete_data_one_round_is_the_plugin(grammar, seed):
    g = grammar
    inst = L.thin(g, seed=seed + 1, rho_max=0.85)
    trees, cnt, _ = L.draw_corpus(g, inst.P, 25, 9 + seed, inst.gamma)
    rng = np.random.default_rng(seed)
    start = g.price(charge=inst.gamma, shares=O.random_shares(g, rng, 1.2))
    count_fn = complete_counts(scfg.Corpus(trees))  # the count function: from the current pricing to counts
    est = em_round(start, count_fn(start))
    plug = scfg.estimate(start, trees)  # the base is the start: same shares at unvisited rules
    assert np.allclose(est.shares.array, plug.shares.array, rtol=1e-9, atol=1e-12)
    assert np.allclose(est.shares.array, L.plugin_shares(g, inst.gamma, cnt.sum(0), start.shares.array), rtol=1e-8, atol=1e-12)
    # weighted complete data: the observation weights are the tree weights
    om = np.exp(rng.normal(0, 0.8, len(trees)))
    est_w = em_round(start, complete_counts(scfg.Corpus(trees, omega=om))(start))
    assert np.allclose(est_w.shares.array, L.plugin_shares(g, inst.gamma, om @ cnt, start.shares.array), rtol=1e-8, atol=1e-12)
    # the complete-data count function: a fixed point after one round, a masking round included (later rounds run on the masked
    # skeleton, so the comparison is of the re-priced law, production by production of that skeleton)
    run = em(start, count_fn, rounds=3)
    for e in run.rounds:
        assert np.allclose(e.priced.probabilities.array, est.priced.probabilities.array, rtol=1e-9, atol=1e-12)
    assert np.allclose(run.rounds[0].shares.array, est.shares.array, rtol=1e-9, atol=1e-12)


def test_complete_data_door_after_a_masking_round():
    """G86 (e)(i): on completely seen derivations one round is the plug-in estimate and further rounds change nothing.
    On S -> a | b | c with a corpus that never uses `a`, round 1 masks S->a; round 2 must read the same counts."""
    g = scfg.Grammar.from_text('S -> "a" | "b" | "c"')
    trees = [Derivation(g.production("S", 1)), Derivation(g.production("S", 2)), Derivation(g.production("S", 2))]
    run = em(g.price(), complete_counts(scfg.Corpus(trees)), rounds=2)
    assert run.priced.probabilities.array == pytest.approx([1 / 3, 2 / 3])


# ---------------------------------------------------------------------------------------------------- strings
STRINGS = scfg.Grammar.from_text('S -> A S | B S | "x"\nA -> "a" | "b"\nB -> "a" | "c"')


def string_observations(g, rng, k):
    ds = list(scfg.enumerate(g, first=0, count=6000))
    last = ds[-1].size
    by = collections.defaultdict(list)
    for d in ds:
        if d.size < last:  # every derivation of this size has been enumerated
            by[d.tokens].append(d)
    ambiguous = [w for w, v in by.items() if len(v) >= 2]
    pick = [ambiguous[i] for i in rng.choice(len(ambiguous), size=k, replace=False)]
    return pick, [(float(np.exp(rng.normal(0, 0.6))), np.array([_vec(g, d) for d in by[w]])) for w in pick]


@pytest.mark.parametrize("seed", range(5))
def test_strings_every_round_finishes_and_the_string_fit_never_falls(seed):
    g = STRINGS
    rng = np.random.default_rng([seed, 99])
    words, items = string_observations(g, rng, 4)
    assert all(len(C) >= 2 for _, C in items)  # genuinely ambiguous: the E-step has work to do
    obs = L.Obs(g, items)
    p, gamma, m = L.pricing(g, seed + 1, spread=1.0)
    hist = run_em(g, p, obs, 25)
    prev = obs.log_fit(p)
    for est in hist:
        assert L.is_share_vector(est.priced.grammar, est.priced.shares.array)
        assert L.own_certificate(est.priced)[0] > 0
        cur = obs.log_fit(est.priced)
        assert cur >= prev - 1e-9
        prev = cur
    assert prev > obs.log_fit(p) + 1e-6  # and it actually improves on this data


def test_strings_witness_s_ss_a():
    """Read with bodies S -> S S | a: the data 'a' has one derivation (the one-node one): the witness of (b)."""
    g = scfg.Grammar.from_text('S -> S S | "a"')
    ds = [d for d in scfg.enumerate(g, first=0, count=6) if d.tokens == ("a",)]
    assert len(ds) == 1 and ds[0].size == 1
    obs = L.Obs(g, [(1.0, [_vec(g, ds[0])])])
    for m in ([1.25, 0.75], [0.3, 1.7]):
        p = g.price(shares=np.array(m))
        est = em_round(p, obs.estep(p))
        assert est.shares.array == pytest.approx([0.0, 2.0])


# ----------------------------------------------------------------------------------------------------- witnesses
def test_witness_b_step_is_zero_two_and_the_fit_rises():
    g = scfg.Grammar.from_text('S -> S S | ε')
    obs = L.Obs(g, [(1.0, [[0, 1]])])  # the one-node derivation S -> ε
    rng = np.random.default_rng(0)
    starts = [[1.25, 0.75]] + [list(O.random_shares(g, rng, 1.0)) for _ in range(6)]
    for m in starts:
        p = g.price(shares=np.array(m))
        est = em_round(p, obs.estep(p))
        assert est.shares.array == pytest.approx([0.0, 2.0], abs=1e-12)
        assert est.masked == (("S", 0),)
        assert np.exp(obs.log_fit(est.priced)) == pytest.approx(1.0)
    p = g.price(shares=np.array([1.25, 0.75]))
    assert p.probabilities.array == pytest.approx([0.25, 0.75]) and p.solved_charge.array[0] == pytest.approx(2.0)
    assert np.exp(obs.log_fit(p)) == pytest.approx(0.75)  # the fit rises from 3/4 to 1
    run = em(p, obs.estep, rounds=3)
    assert [e.shares.array.tolist() for e in run.rounds] == [[0.0, 2.0]] * 3


def test_witness_d_every_strictly_positive_share_vector_is_fixed():
    g = scfg.Grammar.from_text('S -> S | ε')
    for m in ([1.5, 0.5], [0.2, 1.8], [1.0, 1.0], [1.99, 0.01]):
        p = g.price(shares=np.array(m))
        N = L.uses(g, p.probabilities.array)  # "every derivation": P^post_m = P_m, N_m = the expected uses
        est = em_round(p, N)
        assert est.shares.array == pytest.approx(m, rel=1e-8)
    p = g.price(shares=np.array([1.5, 0.5]))
    assert p.probabilities.array == pytest.approx([0.5, 0.5]) and p.solved_charge.array[0] == pytest.approx(2.0)
    N = L.uses(g, p.probabilities.array)
    assert pytest.approx([1.0, 1.0]) == N
    gbar_N, _ = L.count_system(g, np.ones(2), N)
    assert gbar_N[0] == pytest.approx(2.0)


def test_witness_e_ii_damped_round_can_fall():
    g = scfg.Grammar.from_text('S -> A A | ε [cost=49] | A [cost=49]\nA -> ε | ε [cost=49]')
    gamma = np.array([1.0, 50.0, 50.0, 1.0, 50.0])
    assert g.price().charge.array == pytest.approx(gamma)
    # the observation {S -> (); S -> (A) with A -> a}: production counts over (p1, p2, p3; a, b)
    O1, O2 = np.array([0, 1, 0, 0, 0.0]), np.array([0, 0, 1, 1, 0.0])
    obs = L.Obs(g, [(1.0, [O1, O2])])
    m = np.array([0.5, 1.5, 1.0, 0.5, 1.5])
    p = g.price(charge=gamma, shares=m)
    fit0 = np.exp(obs.log_fit(p))
    assert fit0 == pytest.approx(40921 / 92177, rel=1e-9) and fit0 == pytest.approx(0.4439, abs=1e-4)
    est = em_round(p, obs.estep(p))
    step = np.array([0, 171 / 91, 102 / 91, 2, 0.0])
    assert est.shares.array == pytest.approx(step, abs=1e-9)
    assert np.exp(obs.log_fit(est.priced)) == pytest.approx(1.0)
    assert np.exp(L.log_fit_shares(g, gamma, step, obs.items)) == pytest.approx(1.0)  # my own solve on the closed vector
    damped = 0.9 * m + 0.1 * step
    assert damped == pytest.approx([9 / 20, 2799 / 1820, 921 / 910, 13 / 20, 27 / 20], abs=1e-12)
    fit_d = np.exp(L.log_fit_shares(g, gamma, damped, obs.items))
    assert fit_d == pytest.approx(1665107099 / 3899563151, rel=1e-9) and fit_d == pytest.approx(0.4270, abs=1e-4)
    assert fit_d < fit0  # the fit FALLS under damping
    # the cause: moving A toward the cheap a lowers Γ̄(A) from 200/53 to 2000/677
    assert L.robust_solve(g, gamma, m)[1] == pytest.approx(200 / 53, rel=1e-9)
    assert L.robust_solve(g, gamma, damped)[1] == pytest.approx(2000 / 677, rel=1e-9)
    # damped, averaged, smoothed rounds are share mixtures with strictly positive shares: they are subcritical
    for theta in (0.05, 0.5, 0.9):
        for other in (m, np.ones(5), np.array([1.0, 1.0, 1.0, 1.0, 1.0])):
            mix = (1 - theta) * step + theta * other
            assert np.all(mix > 0) and L.is_share_vector(g, mix)
            assert L.own_rho_of_priced(g.price(charge=gamma, shares=mix))[0] < 1.0


# ---------------------------------------------------------------------------------------------- convergence (d)
CONVERGE = scfg.Grammar.from_text('S -> "a" S | T\nT -> "a" T | "b"')
CONVERGE_WEIGHTS = {0: 3.0, 1: 2.0, 2: 3.0, 3: 2.0, 4: 1.0}


def _converge_fit(x):
    s, t = x
    return sum(w * np.log(sum(s**j * (1 - s) * t ** (k - j) * (1 - t) for j in range(k + 1)))
               for k, w in CONVERGE_WEIGHTS.items())


@pytest.mark.parametrize("start", [[1.5, 0.5, 0.6, 1.4], [0.4, 1.6, 1.0, 1.0], [1.0, 1.0, 1.8, 0.2]])
def test_rounds_converge_to_an_isolated_strictly_positive_fixed_point(start):
    """VI.9(d)′ Convergence: the fit converges; the iterates converge to a strictly positive limit isolated among the
    strictly positive fixed points (my closed-form fit's Hessian there is negative definite); the fit's limit is the
    fit at the limit."""
    g = CONVERGE
    items = [(w, np.array([[j, 1, k - j, 1] for j in range(k + 1)], dtype=float)) for k, w in CONVERGE_WEIGHTS.items()]
    obs = L.Obs(g, items)
    cur = g.price(shares=np.array(start))
    fits, shares = [obs.log_fit(cur)], []
    for _ in range(600):
        est = em_round(cur, obs.estep(cur))
        cur = est.priced
        fits.append(obs.log_fit(cur))
        shares.append(cur.shares.array.copy())
    assert np.all(np.diff(fits) >= -1e-9)                                   # (c): never falls
    assert abs(fits[-1] - fits[-2]) < 1e-12                                 # the fit converges
    assert np.max(np.abs(shares[-1] - shares[-2])) < 1e-10                  # the iterates converge
    limit = shares[-1]
    assert np.all(limit > 0) and len(cur.grammar.productions) == 4          # a strictly positive limit
    again = em_round(cur, obs.estep(cur))
    assert np.allclose(again.shares.array, limit, rtol=1e-9)                # a fixed point of the round
    P = cur.probabilities.array
    x = np.array([P[0], P[2]])                                              # the stay outputs (s, t)
    h = 1e-5
    grad = [(_converge_fit(x + h * e) - _converge_fit(x - h * e)) / (2 * h) for e in np.eye(2)]
    assert np.max(np.abs(grad)) < 1e-4                                      # stationary (my fit)
    H = np.array([[(_converge_fit(x + h * a + h * b) - _converge_fit(x + h * a - h * b)
                    - _converge_fit(x - h * a + h * b) + _converge_fit(x - h * a - h * b)) / (4 * h * h)
                   for b in np.eye(2)] for a in np.eye(2)])
    assert np.max(np.linalg.eigvalsh((H + H.T) / 2)) < -1.0                 # isolated: negative definite
    assert fits[-1] == pytest.approx(_converge_fit(x), abs=1e-9)            # the fit's limit is the fit there
