"""G97 - split-merge training in shares (VI.D18, VI.35): a split loses no fit; the merge back is exact when the copies
agree, otherwise the closest pricing, measured.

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

Guarantee G97 (VI.35). Checked against my own forgetting map (the change's own production
correspondence), my own uniform refinement, chart (`oracle.read_off`), visits (a dense solve of my own mean
matrix), fibre enumeration (every value assignment on the tree's shape, listed), fits and divergences:
  * THE REFINED SHARES (VI.35(b)): on every battery shape, annotated (every rule but the start, two values; the start
    alone is never copied, so a one-rule grammar is its own refinement) at a random charge and random shares: the
    refinement prices to P(p|R)/k_{R'}(p) (to 1e-9), the tied closed form m_p n_{R'}/(n_R k_{R'}(p)) is installed at
    the carried charge and equals LAW's annotation; at a charge that is not carried (the unit charge on `costs`) the
    shares are my chart read-off of the uniform refinement;
  * NOT A REFINEMENT (VI.D18): two copies of the start, a rule with no copy, a copy lacking a production, references
    not over the coarse ones, a mask read as a refinement: each refused with its reason;
  * THE FIBRE COUNT FUNCTION (VI.35(c)): on every battery shape, at a random pricing of the refinement, its expected
    counts and ln P#(fibre) equal my enumeration of every fine derivation forgetting to the tree (to 1e-12), for
    single trees and for a set of two trees (the union of the fibres);
  * A SPLIT LOSES NO FIT (VI.35(b)): the refined shares' fit on the fibre data is the base's fit on the trees (1e-12);
  * EM ON THE REFINEMENT (VI.35(c)): from the refined shares the fit never falls and equals, round by round, EM on the
    coarse grammar (the copies stay exchangeable), so it is never below the base's fit;
  * THE MERGE BACK (VI.35(d)): after EM from the refined shares the visited copies agree, the spread is 0 and the merge
    back's law is the forgotten law (masses equal to 1e-10 on sampled derivations; fit after = fit before). After EM
    from a share mixture of the refined shares with another share vector (copies disagree) the merge back's rows are
    N_mu(p)/N_mu(R) with my N_mu, its cross-entropy -sum N_mu ln P is below every random share vector's, and on the
    acyclic shape (7 derivations) the exact KL_s(mu || P_mb) lies in [0, spread];
  * SHARE MIXTURES (VI.35(d)(iii)): visit-weighted, equal and random copy weights: excess >= 0, and on the acyclic
    shape the exact KL of the mixture is the merge back's plus the excess (1e-10);
  * FROM THE DATA (VI.35(d)(iv)): one VI.9(a) round at the fibre totals of the posterior counts;
  * WITNESS VI.35(e): s -> A A, A -> a | a' with A given two values at (2/5, 1/10, 1/10, 2/5), (9/10, 1/10),
    (1/10, 9/10): the forgotten masses are 173/500, 77/500, 77/500, 173/500; every pricing of G has
    P(a,a)P(a',a') = P(a,a')P(a',a) and 173^2 != 77^2; the merge back gives A the row (1/2, 1/2); KL = 0.075656 <=
    spread = 2(0.9 ln 1.8 + 0.1 ln 0.2) = 0.736128;
  * THE WHOLE ROUND TRIP (VI.35(f)): 150 trees forgotten from an annotated law whose copies disagree; annotate, refined shares
    (fit -9.4964 = the coarse plug-in's), EM from a share mixture (fit rises to -9.2683 in 40 rounds, never falls),
    MEASURE (spread 1.0564), merge back (copies disagree; fit -9.4964, at most the plug-in's, which is the best fit of
    any pricing of G on complete trees), mixtures measured (excess 0.0815 at the visits, 0.0491 at equal weights,
    fits -9.5780, -9.5455); partial forgetting
    (four values onto two, `Refinement.by_rules`): the split from a two-value pricing loses no fit, EM keeps the pairs
    agreeing, the merge back onto the two-value annotation is exact (fit after = fit before to 1e-10). A duplication
    (`split` by parent) and the cut arm (the Diversity charge) run the same identities.
"""

import itertools
import math

import numpy as np
import oracle as O
import pytest

import scfg
from scfg import Derivation
from scfg.estimation import (
    FibreCounts,
    complete_counts,
    em,
    em_round,
    fibre_counts,
    merge_back,
    merge_back_from_data,
    mixture_merge,
    refined_shares,
)
from scfg.structure import Annotate, Law, Refinement

MAX_FINE = 400  # annotate only the first non-start rule when every rule would give more fine productions


def annotated(p):
    """The annotation of every rule but the start by two values (or of the first such rule), as a Change."""
    g = p.grammar
    rest = [R for R in g.rules if g.start != R]
    change = p.annotate(dict.fromkeys(rest, 2))
    if len(change.grammar.productions) > MAX_FINE:
        change = p.annotate({rest[0]: 2})
    return change


def over_of(change, g):
    """My forgetting map on productions: each fine production's coarse position, from the change's correspondence."""
    pos = g.production_positions
    return np.array([pos[change.correspondence[q.key][0]] for q in change.grammar.productions])


def copy_of(change, g, over):
    fine = change.grammar
    out = np.empty(len(fine.rules), dtype=int)
    for k, q in enumerate(fine.productions):
        out[fine.rule_index(q.rule)] = g.prod_rule[over[k]]
    return out


def multiplicity(fine, over):
    k = np.zeros(len(over))
    for i in range(len(over)):
        k[i] = np.sum((fine.prod_rule == fine.prod_rule[i]) & (over == over[i]))
    return k


def own_visits(g, P):
    M = O.mean_matrix(g, P)
    e = np.zeros(len(g.rules))
    e[g.start_index] = 1.0
    return np.linalg.solve(np.eye(len(g.rules)) - M.T, e)


def own_log_mass(p, d):
    """ln P(d) under a pricing, or under an Estimate (its masked productions at probability zero)."""
    if isinstance(p, scfg.Estimate):
        g = p.base.grammar
        P = np.zeros(len(g.productions))
        P[p.kept] = p.priced.probabilities.array
    else:
        g, P = p.grammar, p.probabilities.array
    pos = g.production_positions
    with np.errstate(divide="ignore"):
        return float(sum(np.log(P[pos[n.production.key]]) for n in d.nodes()))


def fibre_list(fine, over, g, tree, rule):
    """Every fine derivation from `rule` forgetting to `tree`: (fine positions used, in preorder)."""
    k_tree = g.production_positions[tree.production.key]
    out = []
    for k, q in enumerate(fine.productions):
        if q.rule != rule or over[k] != k_tree:
            continue
        subs = [fibre_list(fine, over, g, c, r) for c, r in zip(tree.children, q.refs)]
        for combo in itertools.product(*subs):
            out.append((k,) + tuple(x for c in combo for x in c))
    return out


def enumerated(fine, over, g, P, trees):
    """My posterior counts on the fine productions and ln P#(union of the fibres of `trees`)."""
    members = [m for t in trees for m in fibre_list(fine, over, g, t, fine.start)]
    masses = np.array([np.prod(P[list(m)]) for m in members])
    N = np.zeros(len(P))
    for m, w in zip(members, masses):
        np.add.at(N, list(m), w)
    return N / masses.sum(), math.log(masses.sum())


def small_trees(p, n, max_size=7, seed=5):
    seen = []
    for d in p.sample(400, seed=seed):
        if d.size <= max_size and d not in seen:
            seen.append(d)
        if len(seen) == n:
            break
    return seen


def setting(g, seed):
    rng = np.random.default_rng([seed, 35])
    return rng, g.price(charge=O.random_charge(g, rng, 0.1, 10.0), shares=O.random_shares(g, rng))


# ------------------------------------------------------------------------------------------ the refined shares
@pytest.mark.parametrize("seed", range(2))
def test_refined_shares_price_to_the_uniform_refinement(grammar, seed):
    g = grammar
    rng, p = setting(g, seed)
    change = annotated(p)
    fine = change.grammar
    over = over_of(change, g)
    k = multiplicity(fine, over)
    rs = refined_shares(p, change)
    assert rs.tied and rs.law_error <= 1e-9
    assert rs.priced.probabilities.array == pytest.approx(p.probabilities.array[over] / k, rel=1e-9)
    cop = copy_of(change, g, over)
    closed = p.shares.array[over] * fine.n[fine.prod_rule] / (g.n[cop[fine.prod_rule]] * k)
    assert rs.shares.array == pytest.approx(closed, rel=1e-12)
    law = Annotate(change.change.values).apply(p, Law()).priced
    assert law.shares.array == pytest.approx(rs.shares.array, rel=1e-8)


def test_refined_shares_at_a_charge_not_carried_is_the_chart_of_the_uniform_refinement():
    g = scfg.Grammar.from_text('''
        E -> E "+" T [cost=0.5] | T
        T -> T "*" F [cost=2] | F
        F -> "(" E ")" [cost=1.25] | "x" | "y" [cost=3]
    ''')
    rng = np.random.default_rng(7)
    p = g.price(shares=O.random_shares(g, rng))
    change = p.annotate({"T": 2, "F": 3})
    fine, over = change.grammar, over_of(change, g)
    Q = p.probabilities.array[over] / multiplicity(fine, over)
    rs = refined_shares(p, change, charge=scfg.UnitCharge())
    assert not rs.tied
    assert rs.priced.probabilities.array == pytest.approx(Q, rel=1e-9)
    assert rs.shares.array == pytest.approx(O.read_off(fine, np.ones(len(Q)), Q), rel=1e-8)


def test_not_a_refinement_is_refused():
    g = scfg.Grammar.from_text('S -> A A | "s"\nA -> "a" | "b"')
    fine = scfg.Grammar.from_text('S -> A1 A2 | "s"\nA1 -> "a" | "b"\nA2 -> "a"')
    with pytest.raises(scfg.Refused, match="not onto"):
        Refinement.by_rules(fine, g, {"A1": "A", "A2": "A"})
    with pytest.raises(scfg.Refused, match="no copy"):
        Refinement.by_rules(scfg.Grammar.from_text('S -> "s"'), g)
    swapped = scfg.Grammar.from_text('S -> B A | "s"\nA -> "a" | "b"\nB -> "x" | "y"')
    coarse = scfg.Grammar.from_text('S -> A B | "s"\nA -> "a" | "b"\nB -> "x" | "y"')
    with pytest.raises(scfg.Refused):
        Refinement.by_rules(swapped, coarse)
    cyclic = scfg.Grammar.from_text('S -> A A | "s"\nA -> "a" | S')
    fine2 = scfg.Grammar.from_text('S -> A A | "s"\nT -> A A | "s"\nA -> "a" | T')
    with pytest.raises(scfg.Refused, match="copies"):
        Refinement.by_rules(fine2, cyclic, {"T": "S"})
    with pytest.raises(scfg.Refused, match="not a refinement"):
        Refinement.of(g.price().mask(("A", 1)))
    with pytest.raises(scfg.Refused):  # the start's value set is a singleton
        g.price().annotate({"S": 2})


# ---------------------------------------------------------------------------------------------- the fibre count function
@pytest.mark.parametrize("seed", range(2))
def test_fibre_counts_are_the_posterior_counts(grammar, seed):
    g = grammar
    rng, p = setting(g, seed)
    change = annotated(p)
    fine, over = change.grammar, over_of(change, g)
    ref = Refinement.of(change)
    pf = fine.price(shares=O.random_shares(fine, rng))
    P = pf.probabilities.array
    trees = small_trees(p, 3, seed=seed)
    if not trees:
        pytest.skip("no small derivations drawn")
    count_fn = fibre_counts(trees, None, ref)
    N = np.zeros(len(P))
    logs = []
    for t in trees:
        Nt, lt = enumerated(fine, over, g, P, [t])
        N += Nt / len(trees)
        logs.append(lt)
    assert count_fn(pf) == pytest.approx(N, rel=1e-10, abs=1e-12)
    assert count_fn.log_masses(pf) == pytest.approx(logs, rel=1e-12, abs=1e-12)
    if len(trees) >= 2:  # a finite set of derivations observes the union of their fibres
        pair = fibre_counts([trees[:2]], None, ref)
        Nu, lu = enumerated(fine, over, g, P, trees[:2])
        assert pair(pf) == pytest.approx(Nu, rel=1e-10, abs=1e-12)
        assert pair.log_fit(pf) == pytest.approx(lu, rel=1e-12)


@pytest.mark.parametrize("seed", range(2))
def test_a_split_loses_no_fit_and_em_from_the_refined_shares_never_falls(grammar, seed):
    g = grammar
    rng, p = setting(g, seed)
    change = annotated(p)
    corpus = [d for d in p.sample(60, seed=seed + 11) if d.size <= 60][:25]
    omega = np.exp(rng.normal(0, 0.5, len(corpus)))
    w = omega / omega.sum()
    count_fn = fibre_counts(corpus, omega, change)
    rs = refined_shares(p, change)
    base_fit = float(sum(wi * own_log_mass(p, d) for wi, d in zip(w, corpus)))
    assert count_fn.log_fit(rs.priced) == pytest.approx(base_fit, rel=1e-12, abs=1e-12)
    run = em(rs.priced, count_fn, 6)
    fits = [base_fit] + [count_fn.log_fit(r.priced) for r in run.rounds]
    assert np.all(np.diff(fits) >= -1e-10 * (1 + abs(base_fit)))
    coarse = em(p, complete_counts(scfg.Corpus(corpus, omega)), 6)  # the copies stay exchangeable
    for fine_round, coarse_round in zip(run.rounds, coarse.rounds):
        mine = float(sum(wi * own_log_mass(coarse_round, d) for wi, d in zip(w, corpus)))
        assert count_fn.log_fit(fine_round.priced) == pytest.approx(mine, rel=1e-9, abs=1e-12)


# -------------------------------------------------------------------------------------------- the merge back
@pytest.mark.parametrize("seed", range(2))
def test_merge_back_is_exact_when_the_copies_agree(grammar, seed):
    g = grammar
    rng, p = setting(g, seed)
    change = annotated(p)
    corpus = [d for d in p.sample(40, seed=seed + 3) if d.size <= 60][:20]
    count_fn = fibre_counts(corpus, None, change)
    run = em(refined_shares(p, change).priced, count_fn, 3)
    mb = merge_back(run, change, base_shares=p, data=count_fn)
    assert mb.agree and mb.spread <= 1e-9 and mb.excess == 0.0
    assert mb.fit_after == pytest.approx(mb.fit_before, rel=1e-10, abs=1e-12)
    mu = count_fn.log_masses(run.priced)  # the forgotten law's masses on the (fed) observed trees
    assert mu == pytest.approx([own_log_mass(mb.estimate, d) for d in corpus], rel=1e-10, abs=1e-10)


@pytest.mark.parametrize("seed", range(2))
def test_merge_back_is_the_m_step_at_the_forgotten_uses_and_the_closest_pricing(grammar, seed):
    g = grammar
    rng, p = setting(g, seed)
    change = annotated(p)
    fine, over = change.grammar, over_of(change, g)
    pf = fine.price(charge=p.family, shares=O.random_shares(fine, rng, 1.5))
    mb = merge_back(pf, change, base_shares=p)
    P = pf.probabilities.array
    v = own_visits(fine, P)
    N_mu = np.bincount(over, v[fine.prod_rule] * P, minlength=len(g.productions))
    assert mb.forgotten_counts.array == pytest.approx(N_mu, rel=1e-9)
    NR = np.bincount(g.prod_rule, N_mu, minlength=len(g.rules))
    visited = NR[g.prod_rule] > 0
    out = np.full(len(g.productions), np.nan)
    out[mb.estimate.kept] = mb.priced.probabilities.array
    assert out[visited] == pytest.approx((N_mu / NR[g.prod_rule])[visited], rel=1e-8)
    for _ in range(5):  # the closest: no pricing of G scores mu's expected uses better
        q = g.price(charge=p.family, shares=O.random_shares(g, rng))
        assert -np.dot(N_mu, np.log(q.probabilities.array)) >= mb.cross_entropy - 1e-9
    # the spread, mine: sum over visited copies of v(R') KL(f_R' || P_mb)
    f = {}
    for k, q in enumerate(fine.productions):
        f[(q.rule, over[k])] = f.get((q.rule, over[k]), 0.0) + P[k]
    S = sum(v[fine.rule_index(R)] * x * math.log(x / out[o]) for (R, o), x in f.items() if x > 0)
    assert mb.spread == pytest.approx(max(S, 0.0), rel=1e-8, abs=1e-12)
    assert (mb.spread > 1e-9) == (not mb.agree)


def test_on_a_finite_language_the_divergence_lies_between_zero_and_the_spread():
    g = scfg.Grammar.from_text('S -> A B | "c"\nA -> "a1" | "a2"\nB -> "b1" | "b2" | "b3"')
    p = g.price()
    change = p.annotate({"A": 2, "B": 2})
    every = list(scfg.enumerate(p, 0, 7))
    assert len(every) == 7
    rng = np.random.default_rng(3)
    for _ in range(4):
        pf = change.grammar.price(shares=O.random_shares(change.grammar, rng, 1.5))
        mb = merge_back(pf, change, base_shares=p)
        kl, mass = mb.divergence_on(every)
        assert mass == pytest.approx(1.0, abs=1e-12)
        assert -1e-12 <= kl <= mb.spread + 1e-12
        for weights in (None, "equal", {R: float(rng.uniform(0.1, 2)) for R in change.grammar.rules}):
            mx = mixture_merge(pf, change, weights=weights, base_shares=p)
            kl_mx, _ = mx.divergence_on(every)
            assert mx.excess >= 0.0
            assert kl_mx == pytest.approx(kl + mx.excess, rel=1e-9, abs=1e-12)
            assert kl_mx <= mx.spread + 1e-12


def test_merge_back_from_data_is_one_round_at_the_posterior_counts_summed_over_copies():
    g = scfg.Grammar.from_text('S -> NP VP\nNP -> "d" "n" | NP PP\nVP -> "v" NP | VP PP\nPP -> "p" NP')
    p = g.price()
    change = p.annotate({"NP": 2, "VP": 2})
    over = over_of(change, g)
    rng = np.random.default_rng(4)
    pf = change.grammar.price(shares=O.random_shares(change.grammar, rng))
    corpus = p.sample(30, seed=2)
    count_fn = fibre_counts(corpus, None, change)
    fd = merge_back_from_data(pf, change, count_fn, base_shares=p)
    N = np.bincount(over, count_fn(pf), minlength=len(g.productions))
    assert fd.counts.array == pytest.approx(N, rel=1e-12)
    assert fd.shares.array == pytest.approx(em_round(p, N).shares.array, rel=1e-12)
    assert fd.excess >= 0.0 and fd.fit_after is not None and fd.fit_before == pytest.approx(count_fn.log_fit(pf))


# -------------------------------------------------------------------------------------------------- witness
def test_witness_copies_that_disagree_forget_to_no_pricing():
    """VI.35(e): masses 173/500, 77/500, 77/500, 173/500; merge back (1/2, 1/2); KL 0.075656 <= spread 0.736128."""
    g = scfg.Grammar.from_text('s -> A A\nA -> "a" | "a\'"')
    p = g.price()
    change = p.annotate({"A": 2})
    fine = change.grammar.import_probabilities({"s": [0.4, 0.1, 0.1, 0.4], "A_1": [0.9, 0.1], "A_2": [0.1, 0.9]})
    every = list(scfg.enumerate(p, 0, 4))
    words = [d.tokens for d in every]
    mu = np.exp(fibre_counts(every, None, change).log_masses(fine))
    expect = {("a", "a"): 173 / 500, ("a", "a'"): 77 / 500, ("a'", "a"): 77 / 500, ("a'", "a'"): 173 / 500}
    assert mu == pytest.approx([expect[w] for w in words], rel=1e-12)
    at = dict(zip(words, mu))
    assert at[("a", "a")] * at[("a'", "a'")] != pytest.approx(at[("a", "a'")] * at[("a'", "a")], rel=1e-3)
    mb = merge_back(fine, change, base_shares=p)
    assert not mb.agree
    assert mb.priced.probabilities.array[1:] == pytest.approx([0.5, 0.5], rel=1e-12)
    for q in (mb.priced, g.price(shares={"A": [0.3, 1.7]})):  # every pricing of G factorises
        P = dict(zip(words, np.exp([own_log_mass(q, d) for d in every])))
        assert P[("a", "a")] * P[("a'", "a'")] == pytest.approx(P[("a", "a'")] * P[("a'", "a")], rel=1e-12)
    kl, mass = mb.divergence_on(every)
    assert mass == pytest.approx(1.0, abs=1e-12)
    exact = sum(m * math.log(m / 0.25) for m in expect.values())
    assert kl == pytest.approx(exact, rel=1e-10) and round(kl, 6) == 0.075656
    assert mb.spread == pytest.approx(2 * (0.9 * math.log(1.8) + 0.1 * math.log(0.2)), rel=1e-12)
    assert round(mb.spread, 6) == 0.736128 and kl <= mb.spread


# ------------------------------------------------------------------------------------------- the whole round trip
NP_VP = '''
    S -> NP VP
    NP -> "d" N | NP PP
    VP -> "v" NP | VP PP | "v"
    PP -> "p" NP
    N -> "n" | "m"
'''


def test_annotate_em_measure_merge_back():
    """VI.35(f): fit -9.4964 (plug-in) -> EM -9.2683; spread 1.0564; merge back -9.4964; partial forgetting exact."""
    g = scfg.Grammar.from_text(NP_VP)
    p = g.price()
    truth_change = p.annotate({"NP": 2})
    truth = truth_change.grammar.import_probabilities({
        "S": [0.8, 0.2], "NP_1": [0.4, 0.5, 0.1], "NP_2": [0.9, 0.05, 0.05],
        "VP": [0.5, 0.1, 0.2, 0.2], "PP": [0.3, 0.7], "N": [0.8, 0.2]})
    ref = Refinement.of(truth_change)
    corpus = [ref.forget(d) for d in truth.sample(150, seed=1)]
    plug_in = scfg.estimate(g, corpus).priced
    w = 1 / len(corpus)
    plug_fit = sum(w * own_log_mass(plug_in, d) for d in corpus)
    assert round(plug_fit, 4) == -9.4964

    change = plug_in.annotate({"NP": 2})                        # annotate
    count_fn = fibre_counts(corpus, None, change)                   # the fibre observations
    rs = refined_shares(plug_in, change)                        # a split loses no fit
    assert count_fn.log_fit(rs.priced) == pytest.approx(plug_fit, rel=1e-12)
    still = em(rs.priced, count_fn, 3)                              # from the refined shares: exchangeable copies
    assert count_fn.log_fit(still.priced) == pytest.approx(plug_fit, rel=1e-10)
    rng = np.random.default_rng(2)
    other = change.grammar.price(shares=O.random_shares(change.grammar, rng))
    start = scfg.mix(other, rs.priced, 0.3)                     # symmetry broken by a share mixture
    run = em(start, count_fn, 40)
    fits = [count_fn.log_fit(start)] + [count_fn.log_fit(r.priced) for r in run.rounds]
    assert np.all(np.diff(fits) >= -1e-10)
    assert fits[-1] > plug_fit and round(fits[-1], 4) == -9.2683

    mb = merge_back(run, change, base_shares=plug_in, data=count_fn)   # MEASURE, then merge back
    assert not mb.agree and round(mb.spread, 4) == 1.0564
    assert mb.fit_before == pytest.approx(fits[-1], rel=1e-12)
    assert mb.fit_after <= plug_fit + 1e-12 and round(mb.fit_after, 4) == -9.4964
    assert mb.divergence_bounds == (0.0, mb.spread)
    for weights, excess, fit in ((None, 0.0815, -9.5780), ("equal", 0.0491, -9.5455)):
        mx = mixture_merge(run, change, weights=weights, base_shares=plug_in, data=count_fn)
        assert mx.excess >= 0.0 and mx.fit_after <= plug_fit + 1e-12
        assert round(mx.excess, 4) == excess and round(mx.fit_after, 4) == fit

    # partial forgetting: four values onto two, the two-value annotation as the coarse grammar
    two = run.priced if not run.rounds or run.rounds[-1].masked == () else None
    if two is None:
        pytest.skip("EM masked a production of the two-value annotation")
    four_change = plug_in.annotate({"NP": 4})
    partial = Refinement.by_rules(four_change.grammar, change.grammar,
                                  {"NP_1": "NP_1", "NP_2": "NP_1", "NP_3": "NP_2", "NP_4": "NP_2"})
    four_count_fn = fibre_counts(corpus, None, four_change)
    split = refined_shares(two, partial)
    assert four_count_fn.log_fit(split.priced) == pytest.approx(count_fn.log_fit(two), rel=1e-12)
    run4 = em(split.priced, four_count_fn, 5)
    fits4 = [four_count_fn.log_fit(split.priced)] + [four_count_fn.log_fit(r.priced) for r in run4.rounds]
    assert np.all(np.diff(fits4) >= -1e-10)
    back = merge_back(run4, partial, base_shares=two)
    assert back.agree and back.spread <= 1e-9
    assert count_fn.log_fit(back.priced) == pytest.approx(fits4[-1], rel=1e-10)


def test_a_duplication_and_the_cut_arm_run_the_same_identities():
    g = scfg.Grammar.from_text(NP_VP)
    for p in (g.price(), g.price(charge=scfg.DiversityCharge())):
        corpus = p.sample(30, seed=4)
        fit = sum(own_log_mass(p, d) for d in corpus) / len(corpus)
        for change in (p.duplicate("NP", "parent"), p.annotate({"NP": 2, "VP": 2})):
            count_fn = fibre_counts(corpus, None, change)
            rs = refined_shares(p, change)
            assert rs.priced.cut == p.cut and rs.law_error <= 1e-9
            assert count_fn.log_fit(rs.priced) == pytest.approx(fit, rel=1e-10)
            run = em(rs.priced, count_fn, 2)
            mb = merge_back(run, change, base_shares=p, data=count_fn)
            if isinstance(change.change, Annotate):  # exchangeable copies: they agree, nothing is lost
                assert mb.agree and mb.spread <= 1e-9
                assert mb.fit_after == pytest.approx(mb.fit_before, rel=1e-9)
            else:  # copies by parent see different data: they disagree, measured
                assert not mb.agree and mb.spread > 0 and mb.fit_after is not None


def test_the_door_is_a_data_door_and_refuses_what_it_cannot_read():
    g = scfg.Grammar.from_text(NP_VP)
    p = g.price()
    change = p.annotate({"NP": 2})
    assert isinstance(fibre_counts(p.sample(3, seed=1), None, change), FibreCounts)
    with pytest.raises(scfg.InvalidArgument):
        fibre_counts([], None, change)
    other = scfg.Grammar.from_text('S -> "x"').price().sample(seed=1)
    with pytest.raises(scfg.InvalidArgument):
        fibre_counts([other], None, change)
    with pytest.raises(scfg.WrongType):
        fibre_counts(["not a derivation"], None, change)
    assert isinstance(other, Derivation)
