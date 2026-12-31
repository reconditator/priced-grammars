"""G104 -- strings: word collisions, the Catalan witness, best derivation against best word, repeats on words, and
the string laws a pricing prints (VII.57(b), (e), (g), (h), (i)).

Guarantee G104 (quoted):

    "… at a safe law finitely many parses of every word do not bound their mean (a witness); two draws print the same
    word at least as often as they are the same derivation, equally often iff the grammar is unambiguous on the
    support; the most probable derivation need not print the most probable word (a witness); … a staged run repeats a
    word at least as often as a derivation, and at most `K` parses per word bound its word repeats by
    `1 − (1 − δ)/K` at a repeat fraction at most `δ`; at a positive charge on a productive grammar the string laws a
    pricing prints at share vectors are exactly those of the proper, strictly positive, subcritical laws, and at gated
    closed share vectors those of the proper subcritical laws, the same at every charge and on both arms (VII.57)."

The clauses VII.57(a)–(f) not listed here are checked in `test_g104_strings.py`. Lean:
`PricedGrammars.Book.ChapterVII.collisionProbability_le_prod_yield_eq_iff` ((b), collisions),
`PricedGrammars.Book.ChapterVII.witness_spanFormGrammar_catalan_parseCount`,
`PricedGrammars.Book.ChapterVII.witness_spanFormGrammar_tsum_shareLaw_mul_parseCount`,
`PricedGrammars.Book.ChapterVII.witness_spanFormGrammar_catalan_parseCount_finite_mean` ((e)),
`PricedGrammars.Book.ChapterVII.witness_postGraph_best_derivation_yield_not_best_sentence` ((g)),
`PricedGrammars.Book.ChapterVII.repeatFraction_le_one_sub_integral_distinctCountUpto_yield`,
`PricedGrammars.Book.ChapterVII.one_sub_integral_distinctCountUpto_le_of_parseCount_le` ((h)),
`PricedGrammars.Book.ChapterVII.stringLaws_shareLaw_eq`, `PricedGrammars.Book.ChapterVII.stringLaws_shareLaw_eq_of_isGatedClosedShare`
((i)). Public entries: `scfg.measure.word_mass`, `scfg.measure.collision_probability`,
`scfg.parse_by_theorem.parse_count`, `scfg.parse_by_theorem.best_parses`, `Grammar.price`, `chart.read_off` (the cut
arm), `estimation.front.install` (a closed share vector on its support mask).

Oracles: my enumerator of the derivations by size, my products of rows, my grouping by yield; `Y_2` by my iteration of
the powered system (`moracle.powered_sums_iter`); Catalan numbers by `math.comb`; my chart read-off
(`oracle.read_off`) and my mean matrix; my exact run sums `𝔼 U(N) = Σ_τ [1 − Π_j (1 − μ_j(τ))]`. Battery: every shape,
three charge families through `charge.resolve` (step, unit, a data charge with random costs).

  * (b) collisions: on the whole pricing law, `Σ_w P^y(w)²` is bracketed by the enumerated words' squared masses
    (`word_mass`, exact per word) below and that plus the square of the unseen mass above; the bracket holds
    `Y_2(s) + C` with `C` my enumerated cross terms (pairs of distinct derivations printing one word), and `C > 0`
    exactly on the shapes where my enumeration finds two parses of one word, where the seen words alone already
    exceed `Y_2(s)` (branching, ternary, epsilon, parallel, tangled); on the unambiguous shapes (acyclic, the four
    linear ones) `Y_2(s)` is in a bracket narrower than 1e-6 (equality);
  * (e) the Catalan witness: the outputs `(1/4, 3/4)` and `(1/20, 19/20)`; `a^{k+1}` has `C_k` parses and mass
    `C_k p^k (1−p)^{k+1}`, the empty word none (k ≤ 9); the mean's terms grow by the ratio → `16 p (1 − p)` (3, and the
    partial sums pass 10^6), and at the second law the sum is finite, enclosed with a geometric tail bound; the mass
    identity at random share vectors;
  * (g) the witness: rows `(3/10, 3/10, 2/5)`; `s → c` is the most probable of the three derivations, `a` the most
    probable word (3/5) and its best parse has 3/10;
  * (h) staged runs of derivations from the start (finite-support stage laws: the pricing law given at most `n₀`
    nodes, at random share vectors): at every checkpoint the word repeat fraction is at least `rep(N)`; on grammars
    with at most `K` parses per word (the acyclic shape and the four linear shapes, `K = 1` by `parse_count` on every
    word they print to 10 nodes — the acyclic shape's whole language; the witness of (g), `K = 2`) it is at most
    `1 − (1 − rep(N))/K`;
  * (i) at random proper strictly positive subcritical laws `Q`, my read-off at the charge prices back to `Q` (1e-9) at
    every family, so the string law printed is `Q`'s at every charge; the cut arm (the Diversity charge, `chart.read_off`
    with `cut`) prints `Q` too; every pricing output at a random share vector is proper, strictly positive and
    subcritical (my checks); a proper subcritical law with zeros whose support is gated is printed at its closed share
    vector (the support mask, `install`), rows equal on the support.

NOT CHECKED: (h)'s `K` bound on the battery's ambiguous shapes (no global `K` is known for them; the support form is
`test_g67_image_repeats.py`); (i)'s "exactly those" in the direction "every printed law is proper, strictly positive,
subcritical" is checked at random share vectors, not proved.
"""

from __future__ import annotations

import itertools
import math
from collections import defaultdict

import moracle as X
import numpy as np
import oracle as O
import pytest
from witnesses import W_VII_57_e_catalan as CAT
from witnesses import W_VII_57_g as BEST

import scfg
from scfg import Derivation, charge, chart
from scfg.estimation.front import install
from scfg.families.diversity import DiversityCharge
from scfg.measure import collision_probability, word_mass
from scfg.parse_by_theorem import best_parses, parse_count

FAMILIES = ("step", "unit", "data")
UNAMBIGUOUS = ("acyclic", "right_linear", "left_linear", "middle_linear", "mutual_linear")


def _compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(1, total - parts + 2):
        for rest in _compositions(total - first, parts - 1):
            yield (first,) + rest


def start_derivations(g, cap=400, nmax=10):
    by = {r: [[] for _ in range(nmax + 1)] for r in g.rules}
    start, out = g.rules[g.start_index], []
    for n in range(1, nmax + 1):
        for q in g.productions:
            for split in _compositions(n - 1, len(q.refs)):
                for kids in itertools.product(*(by[S][k] for S, k in zip(q.refs, split))):
                    by[q.rule][n].append(Derivation(q, tuple(kids)))
        if len(out) + len(by[start][n]) > cap:
            break
        out.extend(by[start][n])
    return out


def with_costs(g, rng):
    rules = {r: [] for r in g.rules}
    for q in g.productions:
        rules[q.rule].append((list(q.body), {"cost": float(O.log_uniform(rng, 1, 1e-2, 1e2)[0])}))
    return scfg.Grammar(rules, start=g.rules[g.start_index])


def family_grammar(grammar, family, rng):
    g, spec = (with_costs(grammar, rng), scfg.StepCharge()) if family == "data" else \
        (grammar, {"step": scfg.StepCharge(), "unit": scfg.UnitCharge()}[family])
    gamma = np.asarray(charge.resolve(spec, g).values, dtype=float)
    assert np.all(gamma > 0)
    return g, spec, gamma


def priced(grammar, family, rng, rho_max=0.9):
    g, spec, _ = family_grammar(grammar, family, rng)
    for _ in range(60):
        p = g.price(charge=spec, shares=O.random_shares(g, rng, 1.0))
        if O.rho(O.mean_matrix(g, p.probabilities.array)) < rho_max:
            return p
    pytest.fail("no share vector with rho below the cap")  # never met on the battery


def mass(t, P):
    return math.prod(P[u.production.key] for u in t.nodes())


def rows(p):
    return {q.key: float(p.probabilities.array[k]) for k, q in enumerate(p.grammar.productions)}


def name_of(grammar):
    from grammars import BATTERY

    for make in BATTERY:
        if make().to_text() == grammar.to_text():
            return make.__name__
    raise AssertionError("not a battery shape")


# ------------------------------------------------------------------------------------------------ (b) collisions
@pytest.mark.parametrize("family", FAMILIES)
def test_word_collisions_at_least_derivation_collisions(grammar, family):
    """VII.57(b), collisions: `Σ_w P^y(w)² ≥ Y_2(s)`, strictly by the cross terms where a word has two parses."""
    rng = np.random.default_rng([7, len(grammar.productions), FAMILIES.index(family)])
    p = priced(grammar, family, rng, rho_max=0.8)
    P = rows(p)
    derivs = start_derivations(p.grammar, cap=300, nmax=40)
    by_word = defaultdict(list)
    for t in derivs:
        by_word[t.tokens].append(mass(t, P))
    words = list(by_word)[:120]
    masses = {w: word_mass(p, list(w)) for w in words}
    for w in words:  # the enumerated parses never exceed the word's mass
        assert sum(by_word[w]) <= masses[w] * (1 + 1e-9) + 1e-300
    seen = sum(masses.values())
    lower = sum(v * v for v in masses.values())
    upper = lower + max(0.0, 1.0 - seen) ** 2
    cross = sum(a * b for w in words for a, b in itertools.permutations(by_word[w], 2))
    y2 = collision_probability(p)
    Y, status = X.powered_sums_iter(p.grammar, np.asarray(p.probabilities.array, dtype=float), 2)
    assert status == "finite" and y2 == pytest.approx(Y[p.grammar.start_index], rel=1e-10)
    assert upper >= y2 + cross - 1e-12
    if cross > 0:  # two parses of one word seen: strictly more word collisions, measured on the seen words alone
        assert name_of(grammar) not in UNAMBIGUOUS
        assert lower > y2
    if name_of(grammar) in UNAMBIGUOUS:  # equality, read to the bracket's width
        assert cross == 0.0
        assert upper - lower < 1e-6
        assert lower <= y2 + 1e-12 <= upper + 2e-12


# ------------------------------------------------------------------------------------------------ (e) Catalan
def catalan(k):
    return math.comb(2 * k, k) // (k + 1)


def test_catalan_witness():
    """VII.57(e)'s second witness: finitely many parses per word, an infinite mean at `(1/4, 3/4)`, finite at
    `(1/20, 19/20)`."""
    for shares, want in ((CAT.INFINITE_SHARES, CAT.INFINITE_ROWS), (CAT.FINITE_SHARES, CAT.FINITE_ROWS)):
        p = CAT.priced(shares)
        assert np.allclose(p.probabilities.array, want, atol=1e-12)
        a, b = want
        for k in range(10):
            w = ["a"] * (k + 1)
            assert parse_count(p, w) == catalan(k)
            assert word_mass(p, w) == pytest.approx(catalan(k) * a**k * b ** (k + 1), rel=1e-9)
        assert parse_count(p, []) == 0
    a, b = CAT.INFINITE_ROWS
    terms = [catalan(k) ** 2 * a**k * b ** (k + 1) for k in range(60)]
    ratios = [terms[k + 1] / terms[k] for k in range(40, 59)]
    assert all(r > 2.5 for r in ratios) and ratios[-1] == pytest.approx(16 * a * b, rel=0.12)
    assert sum(terms) > 1e6
    a, b = CAT.FINITE_ROWS
    terms = [catalan(k) ** 2 * a**k * b ** (k + 1) for k in range(200)]
    rho = 16 * a * b  # C_{k+1}²/C_k² < 16, so every later ratio is below 16ab = 0.76
    assert rho < 1
    total, tail = sum(terms), terms[-1] * rho / (1 - rho)
    assert tail < 1e-12 and math.isfinite(total)
    assert all(terms[k + 1] / terms[k] < rho for k in range(199))


def test_catalan_mass_identity_at_every_share_vector():
    """The word masses behind the mean, at random share vectors (unit charge, the full arm)."""
    rng = np.random.default_rng(9)
    g = CAT.grammar()
    for _ in range(5):
        p = g.price(charge=scfg.UnitCharge(), shares=O.random_shares(g, rng, 1.5))
        a, b = p.probabilities.array
        for k in range(6):
            assert word_mass(p, ["a"] * (k + 1)) == pytest.approx(catalan(k) * a**k * b ** (k + 1), rel=1e-9)


# ------------------------------------------------------------------------------------------------ (g)
def test_best_derivation_is_not_the_best_word():
    """VII.57(g)'s witness."""
    p = BEST.priced()
    P = rows(p)
    assert np.allclose(p.probabilities.array[:3], BEST.ROWS_S, atol=1e-12)
    derivs = start_derivations(p.grammar)
    assert len(derivs) == 3  # the whole language: a (twice), c
    best = max(derivs, key=lambda t: mass(t, P))
    assert best.tokens == ("c",) and mass(best, P) == pytest.approx(2 / 5, abs=1e-12)
    assert word_mass(p, ["c"]) == pytest.approx(2 / 5, abs=1e-12)
    assert word_mass(p, ["a"]) == pytest.approx(3 / 5, abs=1e-12)
    assert word_mass(p, ["a"]) > word_mass(p, list(best.tokens))
    (parse,) = best_parses(p, [["a"]])
    assert mass(parse, P) == pytest.approx(3 / 10, abs=1e-12)


# ------------------------------------------------------------------------------------------------ (h)
def expected_distinct(laws):
    points = set().union(*laws)
    return sum(1.0 - math.prod(1.0 - mu.get(x, 0.0) for mu in laws) for x in points)


def word_image(mu):
    out = defaultdict(float)
    for t, m in mu.items():
        out[t.tokens] += m
    return out


def conditioned(p, derivs):
    P = rows(p)
    w = {t: mass(t, P) for t in derivs}
    total = sum(w.values())
    return {t: v / total for t, v in w.items() if v > 0}


def check_word_repeats(laws, K=None):
    N = len(laws)
    for n in range(1, N + 1):
        rep = 1.0 - expected_distinct(laws[:n]) / n
        words = 1.0 - expected_distinct([word_image(mu) for mu in laws[:n]]) / n
        assert words >= rep - 1e-12
        if K is not None:
            assert words <= 1.0 - (1.0 - rep) / K + 1e-12


@pytest.mark.parametrize("family", FAMILIES)
def test_words_repeat_at_least_as_often_as_derivations(grammar, family):
    """VII.57(h): every staged run (three stages, 3 + 4 + 3 draws), every checkpoint; the `K` bound where `K` is
    known."""
    rng = np.random.default_rng([8, len(grammar.productions), FAMILIES.index(family)])
    g, spec, _ = family_grammar(grammar, family, rng)
    derivs = start_derivations(g, cap=200)
    stage = [conditioned(g.price(charge=spec, shares=O.random_shares(g, rng, 1.5)), derivs) for _ in range(3)]
    laws = [mu for mu, n in zip(stage, (3, 4, 3)) for _ in range(n)]
    K = None
    if name_of(grammar) in UNAMBIGUOUS:
        for w in {t.tokens for t in start_derivations(g, cap=5000)}:
            assert parse_count(g, list(w)) == 1
        K = 1
    check_word_repeats(laws, K)


def test_word_repeats_at_two_parses_per_word():
    """VII.57(h) at `K = 2`: the witness grammar of (g), whose word `a` has two parses and `c` one."""
    g = BEST.grammar()
    derivs = start_derivations(g)
    assert max(parse_count(g, list(t.tokens)) for t in derivs) == 2
    rng = np.random.default_rng(10)
    stage = [conditioned(g.price(charge=scfg.UnitCharge(), shares=O.random_shares(g, rng, 1.0)), derivs)
             for _ in range(3)]
    check_word_repeats([mu for mu, n in zip(stage, (2, 5, 3)) for _ in range(n)], K=2)


# ------------------------------------------------------------------------------------------------ (i)
@pytest.mark.parametrize("family", FAMILIES)
def test_string_laws_printed_are_those_of_safe_laws(grammar, family):
    """VII.57(i), the full arm: every proper strictly positive subcritical law is printed (my read-off prices back to
    it), so its string law is; every printed law is proper, strictly positive, subcritical."""
    rng = np.random.default_rng([11, len(grammar.productions), FAMILIES.index(family)])
    g, spec, gamma = family_grammar(grammar, family, rng)
    for _ in range(3):
        Q = O.random_subcritical_law(g, rng)
        assert Q is not None
        m = O.read_off(g, gamma, Q)
        p = g.price(charge=spec, shares=m)
        assert np.allclose(p.probabilities.array, Q, rtol=1e-9, atol=1e-13)
        P = p.probabilities.array
        assert np.all(P > 0) and np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-12)
        assert O.rho(O.mean_matrix(g, P)) < 1
    for _ in range(3):
        P = g.price(charge=spec, shares=O.random_shares(g, rng, 2.0)).probabilities.array
        assert np.all(P > 0) and np.allclose(np.bincount(g.prod_rule, P), 1.0, atol=1e-12)
        assert O.rho(O.mean_matrix(g, P)) < 1


def test_string_laws_on_the_cut_arm(grammar):
    """VII.57(i) on the cut arm: at the Diversity charge (a component family) the chart of the cut skeleton reads a
    share vector whose cut pricing prints `Q`."""
    rng = np.random.default_rng([12, len(grammar.productions)])
    spec = DiversityCharge()
    gamma = np.asarray(charge.resolve(spec, grammar).values, dtype=float)
    for _ in range(3):
        Q = O.random_subcritical_law(grammar, rng)
        m = chart.read_off(grammar, Q, gamma, cut=True)
        p = grammar.price(charge=spec, shares=m)
        assert p.cut
        assert np.allclose(p.probabilities.array, Q, rtol=1e-9, atol=1e-13)


@pytest.mark.parametrize("family", ("step", "unit"))
def test_string_laws_at_gated_closed_share_vectors(grammar, family):
    """VII.57(i), the closed form: a proper subcritical law with zeros on a gated support is printed at its closed
    share vector (installed on the support mask): the rows agree on the support."""
    rng = np.random.default_rng([13, len(grammar.productions)])
    g, spec, gamma = family_grammar(grammar, family, rng)
    multi = [r for r in range(len(g.rules)) if np.sum(g.prod_rule == r) > 1]
    done = 0
    for _ in range(20):
        Q = O.random_subcritical_law(g, rng)
        r = multi[int(rng.integers(len(multi)))] if multi else None
        if r is None:
            break
        idx = np.flatnonzero(g.prod_rule == r)
        Q[idx[int(rng.integers(len(idx)))]] = 0.0
        Q = Q / np.bincount(g.prod_rule, Q)[g.prod_rule]
        gbar = O.expected_charge_of_law(g, gamma, Q)
        if gbar is None:
            continue
        closed = g.n[g.prod_rule] * Q * O.through_of(g, gamma, gbar) / gbar[g.prod_rule]
        try:
            est = install(g.price(charge=spec), closed)
        except scfg.Refused:  # the support fails the gate: not a gated closed share vector
            from scfg.structure.mask import Mask

            with pytest.raises(scfg.NotProductive):
                Mask(tuple(q.key for q, x in zip(g.productions, Q) if x == 0)).skeleton(g)
            continue
        kept = est.kept
        assert np.allclose(est.priced.probabilities.array, Q[kept], rtol=1e-8, atol=1e-13)
        done += 1
    assert done >= 1 or not multi
