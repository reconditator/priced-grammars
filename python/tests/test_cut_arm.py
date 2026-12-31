"""The cut arm of estimation, EM, certified decisions and targets (IV.20(d)).

At the charge of a family that reads the solution below (IV.D6; the Diversity charge, Chapter 6) the pricing is a cut pricing: solved on
`G_cut`, drawn on `G` (II.D13). Chapters 10 and 11 read it by the cut arm, IV.20(d): counts and flow on `G`, the
count system and the share map on `G_cut` (C2), the pooled estimator pooling charge over PIECES, the
prior's pseudo-counts the cut law's uses (VI.D16), EM's M-step on `G_cut` (VI.9), the corner
operators on `G_cut` (VI.12), expected-count targets (VI.24(f)) and count conditions (VI.31) read back
through the chart of `G_cut`. A closed face keeps the frozen charge on the restriction of the cut
(IV.20(d)). Solved-charge targets (VI.29) are read at their cut arm (VI.29(a)–(c) at `cut = true`):
a target names the solved charges `Γ̄^cut` of the piece, and the member closest to a base is VI.31(f)'s cut arm
(`PricedGrammars.Book.ChapterVI.countConditions_solvedCharge_targets` at `cut = true`). The certified decision's import enters the environment as read off
by the chart of `G_cut` at the frozen charge of `G` (VI.13(i)), not IMPORT's new base on the support.

Every check here uses an oracle of its own: the cut fixed point by plain iteration of the charged
operator on `G_cut`, derivation probabilities as products of rows, pieces walked by hand, visitation by
a dense solve.
"""

import itertools
import math
import pathlib

import numpy as np
import pytest

import scfg
from scfg import Grammar, cut
from scfg.charge import Resolved
from scfg.estimation.corpus import counts
from scfg.estimation.decision import decide
from scfg.estimation.em import complete_counts, em
from scfg.families import DiversityCharge
from scfg.measure.visitation import production_visits
from scfg.priced import price
from scfg.target import Expect, count_conditions, from_expected_counts, solved_charge_targets

D = DiversityCharge()

WITNESS = 'A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"'          # IV.19(e)
W_II27 = 'A -> A T | "a"\nT -> "t1" | "t2"'                              # W-II.27
SPLIT = '''Z -> R | T
R -> S | "a"
S -> R | T
T -> S U | "b"
U -> "u1" | "u2"'''                                                      # IV.20(b): masking S -> T splits {R,S,T}


# -- oracles -----------------------------------------------------------------------------------------


def cut_fixed_point(g, gamma, m, iterations=20000):
    """`Γ̄^cut` at a (closed) share vector by iterating `Φ(Γ̄)(R) = n_R / Σ_p m_p / Γ̄(p)` on `G_cut`
    (in-component references only), from above."""
    C = np.asarray(g.C_cut, dtype=float)
    r = g.prod_rule
    gbar = np.full(len(g.rules), 1e3) * max(1.0, float(np.max(gamma)))
    for _ in range(iterations):
        gbar_prod = gamma + C @ gbar
        new = g.n / np.bincount(r, m / gbar_prod, minlength=len(g.rules))
        if np.max(np.abs(new - gbar) / gbar) < 1e-15:
            break
        gbar = new
    gbar_prod = gamma + C @ gbar
    return gbar, gbar_prod, m * gbar[r] / (g.n[r] * gbar_prod)


def visits(g, P):
    """`v_s = (I − Mᵀ)⁻¹ 𝟙_s` on `G` (dense)."""
    M = np.zeros((len(g.rules), len(g.rules)))
    np.add.at(M, g.prod_rule, P[:, None] * np.asarray(g.C, dtype=float))
    e = np.zeros(len(g.rules))
    e[g.start_index] = 1.0
    return np.linalg.solve(np.eye(len(g.rules)) - M.T, e)


def probability(g, P, d):
    return math.prod(P[g.production_positions[n.production.key]] for n in d.nodes())


def ratios(g, N):
    tot = np.bincount(g.prod_rule, N, minlength=len(g.rules))[g.prod_rule]
    return np.where(tot > 0, N / np.where(tot > 0, tot, 1.0), np.nan)


def piece_charges(g, gamma, d):
    """`(node, γ over its piece)` for every node, by hand: a child in another component adds nothing."""
    out = []

    def walk(node):
        own = gamma[g.production_positions[node.production.key]]
        for child in node.children:
            below = walk(child)
            if g.component(child.production.rule) is g.component(node.production.rule):
                own += below
        out.append((node, own))
        return own

    walk(d)
    return out


# -- the face of a cut pricing (IV.20(d)) -------------------------------------------------------------


def test_face_law_is_the_cut_fixed_point_on_the_restriction_and_keeps_the_frozen_charge():
    g = Grammar.from_text(SPLIT)
    p = g.price(charge=D)
    closed = np.ones(len(g.productions))
    closed[g.production_positions[("S", 1)]] = 0.0
    closed[g.production_positions[("S", 0)]] = 2.0
    _, _, P = cut_fixed_point(g, p.charge.array, closed)
    log_law = cut.face_log_law(p, closed)
    assert np.allclose(np.exp(log_law), P, rtol=1e-10, atol=0)
    face, G_A, kept = cut.price_face(p, closed)
    assert face.cut and np.allclose(face.charge.array, p.charge.array[kept], rtol=1e-12)
    assert np.allclose(face.probabilities.array, P[kept], rtol=1e-9)
    # the mask splits {R, S, T}: G_A's own cut drops T -> S, which (G_cut)_A keeps, so the shares differ
    assert len(G_A.condensation) > len(g.condensation)
    assert not np.allclose(face.shares.array, closed[kept] * 1.0)


ORPHAN = 'S -> A | "b"\nA -> A "x" | "a"'


def test_face_is_preconditioned_before_it_is_solved_orphan_pruned_and_gate_refusal():
    """I.23(b): "The mask is preconditioned first: a rule of G_A the start no longer reaches is an orphan, pruned and
    reported"; I.23(c): "If it fails the gate ... the mask is refused"; IV.20(d): "the gate reads the preconditioned
    G_A". Neither closed vector is solved on the whole cut first, where the solve would not end."""
    from scfg.errors import NotProductive

    g = Grammar.from_text(ORPHAN)
    p = g.price(charge=D)
    # (0, 2, 2, 0): S -> A masked, so A (its exit masked too) is an orphan: pruned, never solved
    face, G_A, kept = cut.price_face(p, [0.0, 2.0, 2.0, 0.0])
    assert G_A.rules == ("S",) and G_A.pruned == ("A",) and list(kept) == [1]
    assert face.probabilities.array == pytest.approx([1.0])
    log_law = cut.face_log_law(p, [0.0, 2.0, 2.0, 0.0])
    assert log_law[1] == pytest.approx(0.0) and np.all(np.isneginf(log_law[[0, 2, 3]]))
    # (2, 0, 2, 0): A is still reached and cannot finish: the gate refuses the face
    with pytest.raises(NotProductive):
        cut.price_face(p, [2.0, 0.0, 2.0, 0.0])
    with pytest.raises(NotProductive):
        cut.face_log_law(p, [2.0, 0.0, 2.0, 0.0])


def test_face_without_a_split_is_the_rescaled_closed_vector():
    g = Grammar.from_text(WITNESS)
    p = g.price(charge=D)
    closed = np.array([1.0, 1.0, 0.0, 4 / 3, 4 / 3, 4 / 3])
    face, G_A, kept = cut.price_face(p, closed)
    rescaled = closed[kept] * (G_A.n / np.bincount(G_A.prod_rule, closed[kept]))[G_A.prod_rule]
    assert np.allclose(face.shares.array, rescaled, rtol=1e-10)
    _, _, P = cut_fixed_point(g, p.charge.array, closed)
    assert np.allclose(face.probabilities.array, P[kept], rtol=1e-10)


# -- the plug-in, pooled and prior estimators at a cut (VI.3(e), VI.4(d), VI.30 by (C)) ----------------


@pytest.mark.parametrize("text", [WITNESS, SPLIT, 'S -> S S | "a" | "b"'])
def test_plug_in_output_is_the_count_ratios_on_g(text):
    g = Grammar.from_text(text)
    p = g.price(charge=D)
    corpus = p.sample(300, seed=11)
    est = scfg.estimate(p, corpus)
    N = counts(g, corpus).array
    assert est.priced.cut
    Q = ratios(g, N)[est.kept]
    seen = ~np.isnan(Q)
    assert np.allclose(est.priced.probabilities.array[seen], Q[seen], rtol=1e-9)
    # the shares are the cut chart's inverse of the count ratios (VI.4(d)): m ∝ N·Γ̄^cut(p) at the cut count-system solution
    if not est.masked:
        gbar, gbar_prod, P = cut_fixed_point(g, p.charge.array, est.shares.array)
        assert np.allclose(P, Q, rtol=1e-9)


def test_pooled_pools_charge_over_pieces_and_whole_subtrees_estimate_the_rechart():
    """W-II.27: at the cut charge 1/2 on the stay, equal shares, the pooled estimator over pieces tends
    to the shares drawn from; pooling whole subtrees tends to the re-chart m′_A ≈ (1.3048, 0.6952)."""
    g = Grammar.from_text(W_II27)
    gamma = np.array([0.5, 1.0, 1.0, 1.0])
    p = price(g, Resolved(gamma, cut=True))
    corpus = p.sample(40000, seed=5)
    got = scfg.estimate(p, corpus, scfg.Pooled()).shares.array
    # by hand: T^cut over pieces, Γ̂^cut, Γ̂^cut on G_cut, the share map
    T = np.zeros(len(g.rules))
    cnt = np.zeros(len(g.productions))
    for d in corpus:
        for node, acc in piece_charges(g, gamma, d):
            k = g.production_positions[node.production.key]
            cnt[k] += 1
            T[g.prod_rule[k]] += acc
    gbar_hat = T / np.bincount(g.prod_rule, cnt)
    gbar_prod_hat = gamma + np.asarray(g.C_cut, dtype=float) @ gbar_hat
    num = cnt * gbar_prod_hat
    mine = g.n[g.prod_rule] * num / np.bincount(g.prod_rule, num)[g.prod_rule]
    assert np.allclose(got, mine, rtol=1e-12)
    assert np.allclose(got[:2], [1.0, 1.0], atol=0.03)
    whole = counts(g, corpus, gamma)          # whole subtrees at the same charge, read as data
    gbar_whole = whole.subtree_charge / whole.rule.array
    num = whole.array * (gamma + np.asarray(g.C, dtype=float) @ gbar_whole)
    rechart = (g.n[g.prod_rule] * num / np.bincount(g.prod_rule, num)[g.prod_rule])[:2]
    assert np.allclose(rechart, [1.3048, 0.6952], atol=0.03)
    assert np.allclose(cut.rechart(p).shares.array[:2], [1.3048, 0.6952], atol=1e-4)


def test_counts_at_a_component_charge_report_the_piece_charge():
    g = Grammar.from_text(WITNESS)
    p = g.price(charge=D)
    corpus = p.sample(50, seed=2)
    c = counts(g, corpus, D)
    T = np.zeros(len(g.rules))
    for d in corpus:
        for node, acc in piece_charges(g, p.charge.array, d):
            T[g.prod_rule[g.production_positions[node.production.key]]] += acc
    assert np.allclose(c.subtree_charge, T, rtol=1e-12)


def test_prior_at_a_cut_reads_the_drawn_laws_uses():
    """VI.30(a),(b) at (C): the output is `(cnt + N^prt^0_s)/(cnt(R) + N^prv⁰(R))`, t^0_s the cut law's uses;
    the empty corpus gives the base."""
    g = Grammar.from_text(WITNESS)
    rng = np.random.default_rng(3)
    shares = np.exp(rng.normal(size=len(g.productions)))
    shares *= (g.n / np.bincount(g.prod_rule, shares))[g.prod_rule]
    base = g.price(charge=D, shares=shares)
    corpus = base.sample(40, seed=9)
    est = scfg.estimate(base, corpus, scfg.WithPrior(2.5))
    P0 = base.probabilities.array
    v0 = visits(g, P0)
    U0 = v0[g.prod_rule] * P0
    N = counts(g, corpus).array
    expected = (N + 2.5 * U0) / (np.bincount(g.prod_rule, N)[g.prod_rule] + 2.5 * v0[g.prod_rule])
    assert est.priced.cut and np.allclose(est.priced.probabilities.array, expected, rtol=1e-9)
    empty = scfg.estimate(base, [], scfg.WithPrior(2.5))
    assert np.allclose(empty.shares.array, shares, rtol=1e-9)


# -- EM in shares at a cut (VI.9 by (C)) ---------------------------------------------------------------


def test_em_at_a_cut_rounds_finish_and_the_fit_never_falls():
    g = Grammar.from_text(WITNESS)
    p = g.price(charge=D)
    ds = list(scfg.enumerate(g, first=0, count=8))
    observations = [ds[:1], ds[1:5], ds[5:8]]      # finite sets of complete derivations (VI.D11)
    alpha = np.array([0.5, 0.3, 0.2])

    def fit(priced):
        P = priced.probabilities.array
        return math.prod(sum(probability(g, P, d) for d in O) ** a for O, a in zip(observations, alpha))

    def count_fn(priced):                               # the E-step, by enumeration
        P = priced.probabilities.array
        N = np.zeros(len(g.productions))
        for O, a in zip(observations, alpha):
            weights = np.array([probability(g, P, d) for d in O])
            for d, wt in zip(O, weights / weights.sum()):
                for node in d.nodes():
                    N[g.production_positions[node.production.key]] += a * wt
        return N

    run = em(p, count_fn, rounds=6)
    fits = [fit(p)] + [fit(r.priced) for r in run.rounds]
    assert all(r.priced.cut and r.priced.spectral_radius() < 1 for r in run.rounds)
    assert all(b >= a * (1 - 1e-12) for a, b in itertools.pairwise(fits)) and fits[-1] > fits[0]
    # VI.9(a): on the counted rules the round's output is the expected counts' ratios
    N = count_fn(run.rounds[-2].priced)
    assert np.allclose(run.rounds[-1].priced.probabilities.array, ratios(g, N), rtol=1e-9)


def test_em_on_complete_data_is_one_plug_in_step_at_a_cut():
    g = Grammar.from_text(SPLIT)
    p = g.price(charge=D)
    corpus = p.sample(200, seed=4)
    one = em(p, complete_counts(corpus), rounds=1).rounds[0]
    plug = scfg.estimate(p, corpus)
    assert np.allclose(one.shares.array, plug.shares.array, rtol=1e-10)


# -- certified decisions at a cut (VI.12, VI.13) ---------------------------------------------------------


def test_decision_at_a_cut_brackets_the_cut_expected_charges():
    g = Grammar.from_text(WITNESS)
    p = g.price(charge=D)
    d = decide(g, counts(g, p.sample(4000, seed=8)), D, 0.05, "complete")
    assert d.verdict == "import"
    gbar = p.solved_charge.array
    assert np.all(d.expected_charge_lower.array <= gbar * (1 + 1e-9))
    assert np.all(d.expected_charge_upper.array >= gbar * (1 - 1e-9))
    assert p.spectral_radius() <= d.radius_bound < 1


def test_decision_at_a_cut_enters_at_the_frozen_charge_not_a_new_base():
    """VI.13(i) at the cut arm (PricedGrammars.Book.ChapterVI.expectedChargeMargin_certificate, `cut = true`): the imported environment is `χ_γ⁻¹(Q̂)` on `G_cut`
    at the frozen charge of `G`. Where an unseen production changes the variety below a rule (t4 never
    drawn), IMPORT at the Diversity family would solve a new base on the support (A -> T A A charged 1/3);
    the decision keeps the frozen 1/4, prices the face (IV.20(d)), and its output is the frequencies."""
    g = Grammar.from_text(WITNESS)
    cnt = {("A", 0): 60000, ("A", 1): 29000, ("T", 0): 10000, ("T", 1): 10000, ("T", 2): 9000, ("T", 3): 0}
    d = decide(g, cnt, D, 0.05, "complete")
    assert d.verdict == "import"
    q = d.priced
    frozen = g.price(charge=D)
    assert q.cut and q.charge[("A", 1)] == pytest.approx(frozen.charge[("A", 1)]) == pytest.approx(0.25)
    assert ("T", 3) not in q.grammar.production_positions                   # the face: t4 masked
    for key in q.grammar.production_positions:
        assert q.probabilities[key] == pytest.approx(d.box.frequency[g.production_positions[key]], rel=1e-9)
    imported = g.import_probabilities(d.box.frequency, D)                   # IMPORT's reading differs
    assert imported.charge[("A", 1)] == pytest.approx(1 / 3)
    assert not np.allclose(imported.shares.row("A"), q.shares.row("A"))
    # its shares are the chart of G_cut at the frozen charge, read on the support (oracle: the fixed point)
    gbar, _, P = cut_fixed_point(q.grammar, q.charge.array, q.shares.array)
    assert pytest.approx(q.probabilities.array, rel=1e-9) == P
    # with every production seen the two readings agree (the frozen charge is the support's own base)
    full = dict(cnt)
    full[("T", 3)] = 9500
    d2 = decide(g, full, D, 0.05, "complete")
    assert np.allclose(d2.priced.shares.array, g.import_probabilities(d2.box.frequency, D).shares.array, rtol=1e-9)


def test_decision_at_a_cut_refuses_a_supercritical_environment():
    g = Grammar.from_text('S -> S S | "a"')
    rng = np.random.default_rng(1)
    cnt = np.zeros(2)
    for _ in range(300):                             # capped protocol: rows (0.7, 0.3), cap 40
        pending, used = 1, 0
        while pending and used < 40:
            pending -= 1
            used += 1
            if rng.random() < 0.7:
                cnt[0] += 1
                pending += 2
            else:
                cnt[1] += 1
    d = decide(g, cnt, D, 0.05, "capped")
    assert d.verdict == "refuse" and d.radius_lower > 1


# -- targets at a cut (VI.24(f), VI.31 by (C)); solved-charge targets refused (VI.29) ----------------


def test_expected_count_target_at_a_cut_recovers_the_shares():
    g = Grammar.from_text(SPLIT)
    rng = np.random.default_rng(7)
    shares = np.exp(rng.normal(size=len(g.productions)))
    shares *= (g.n / np.bincount(g.prod_rule, shares))[g.prod_rule]
    p = g.price(charge=D, shares=shares)
    P = p.probabilities.array
    N = visits(g, P)[g.prod_rule] * P
    q = from_expected_counts(g, N, D)
    assert q.cut and np.allclose(q.shares.array, shares, rtol=1e-8)    # unique by I.22


def test_expected_count_target_at_a_cut_with_a_zero_is_a_face():
    g = Grammar.from_text(SPLIT)
    N = {("Z", 0): 1.0, ("R", 0): 2.0, ("R", 1): 1.0, ("S", 0): 2.0}   # S -> T never: T, U pruned
    q = from_expected_counts(g, N, D)
    assert q.cut and set(q.grammar.pruned) == {"T", "U"}
    assert np.allclose(q.probabilities.row("R"), [2 / 3, 1 / 3])


def test_count_conditions_at_a_cut_name_the_same_law_as_at_a_data_charge():
    """VI.31(a): the conditions and the closest law do not depend on the charge; at a cut the answer
    is read back through the chart of `G_cut` (VI.24(f))."""
    g = Grammar.from_text(WITNESS)
    p = g.price(charge=D)
    at_cut = count_conditions(p, [Expect.total_size() == 6.0])
    same_law = g.import_probabilities(p.probabilities.array, scfg.UnitCharge())
    at_unit = count_conditions(same_law, [Expect.total_size() == 6.0])
    assert at_cut.priced.cut and at_cut.priced.expected_size() == pytest.approx(6.0, rel=1e-8)
    assert np.allclose(at_cut.priced.probabilities.array, at_unit.priced.probabilities.array, rtol=1e-7)
    assert at_cut.divergence == pytest.approx(at_unit.divergence, rel=1e-7)


def test_expected_charge_targets_at_a_cut_name_the_piece_expected_charges():
    """VI.29 at its cut arm (VI.29(a)–(c), `cut = true`): `γ_{Γ̄^tgt}` reads the in-component references only, the
    check is the per-rule interval there, `member()` prices to `Γ̄^cut = Γ̄^tgt` at the frozen charge (oracle: the
    cut fixed point by plain iteration), and a target outside an interval is refused naming the rule."""
    g = Grammar.from_text(WITNESS)
    p = g.price(charge=D)
    gamma = p.charge.array
    gbar_tgt = {"A": 2.0, "T": 1.0}
    t = solved_charge_targets(g, gbar_tgt, D)
    assert t.cut and t.attainable
    # A -> T A A: T is below A's component, so γ_{Γ̄^tgt} = γ + 2 Γ̄^tgt(A), not γ + Γ̄^tgt(T) + 2 Γ̄^tgt(A)
    assert t["A"].through == pytest.approx((gamma[0], gamma[1] + 2 * 2.0))
    m = t.member()
    assert m.cut and np.allclose(m.charge.array, gamma)          # the frozen charge, nothing re-solved
    gbar, _, P = cut_fixed_point(g, gamma, m.shares.array)
    assert gbar == pytest.approx([2.0, 1.0], rel=1e-9)
    assert m.solved_charge.array == pytest.approx([2.0, 1.0], rel=1e-9)
    assert m.probabilities.array == pytest.approx(P, rel=1e-9)
    assert t.contains(m.shares.array)
    closest = t.member(p)                                          # member(base): VI.31(f)'s cut arm
    assert closest.priced.cut and np.allclose(closest.priced.charge.array, gamma)
    gbar_c, _, _ = cut_fixed_point(g, gamma, closest.priced.shares.array)
    assert gbar_c == pytest.approx([2.0, 1.0], rel=1e-8)
    assert closest.divergence <= m.divergence(p) + 1e-9          # no farther from the base than member()
    bad = solved_charge_targets(g, {"A": 2.0, "T": 1.5}, D)    # T's productions all carry 1
    assert bad.failing == ("T",)
    with pytest.raises(scfg.Refused, match="rule 'T'"):
        bad.member()


# -- a real grammar ----------------------------------------------------------------------------------


def test_java_at_the_diversity_charge_estimates_and_targets():
    g = Grammar.load(str(pathlib.Path(__file__).resolve().parents[1] / "grammars" / "real" / "java.json"))
    p = g.price(charge=D)
    corpus = p.sample(300, seed=1)
    N = counts(g, corpus).array
    est = scfg.estimate(p, corpus)
    assert est.priced.cut and est.masked
    Q = ratios(g, N)[est.kept]
    seen = ~np.isnan(Q)
    assert np.allclose(est.priced.probabilities.array[seen], Q[seen], rtol=1e-8)
    face = np.exp(cut.face_log_law(p, est.shares.array))[est.kept]
    assert np.allclose(est.priced.probabilities.array, face, rtol=1e-8)
    pooled = scfg.estimate(p, corpus, scfg.Pooled())
    assert pooled.priced.cut and pooled.priced.spectral_radius() < 1
    back = from_expected_counts(g, production_visits(p).array, D)   # the base's own uses, read back
    assert np.allclose(back.shares.array, 1.0, rtol=1e-6)
    closest = count_conditions(p, [Expect.total_size() == 60.0])
    assert closest.priced.cut and closest.priced.expected_size() == pytest.approx(60.0, rel=1e-7)
