"""G98 - safe parsing by theorem: the span form, the constituent table, the counting bridge, k-best and prefixes.

Guarantee G98 (quoted):

    "Safe parsing by theorem: for a sentence in the language, its parses are the derivations of the constrained
    grammar, drawn exactly at the posterior's odds and listed `k` best by ENUMERATE; its surprisal is the divergence
    of the posterior from the base; tempering, at orders above the base's discovery exponent, and geometric mixing
    commute with conditioning on the sentence, so the escort of a posterior and the geometric mixture of two parsers'
    posteriors are pricings of the forest; the program computes its own expected counts for every observation a
    constraint automaton recognises by the counting bridge, so EM in shares runs on them unchanged, and so do annealed
    and best-parse rounds; token windows and prefixes (viability, next-token odds, completions) are instances
    (VII.54). One theorem states the conditional at any synchroniser kept family with unique runs; CONSTRAIN, the
    depth kept families and the span form are its instances, the span form having the field's CKY items as copies, at
    most the square of the checker's states per rule, with marked constituents by dropping the crossing spans and each
    constituent's position as the expected uses of its copy (VII.55)."

Guarantee G98 (VII.D30, VII.54, VII.55; `structure/span_form.py`, `parse_by_theorem.py`). Every check is against
oracles written here, independent of the span form: `parses(g, w)` enumerates the parses of a sentence by splitting
spans over the bodies, the posterior is `P(τ) / Σ P` over them, the expected counts `Σ posterior · cnt(τ)`, the spans
of every node read off the yields. Checked:
  * THE SPAN FORM (VII.D30, VII.55(b)): on 30 random grammars, every rule has at most (n + 1)² copies and the copies
    are exactly the CKY items the parses of the sentence visit; the witness S -> <S><S> | a at "a a a" has the six
    copies (S, i, j), 0 <= i < j <= 3; a sentence the grammar cannot spell is refused, never a zero law;
  * ONE FOREST WITH THE YIELD AUTOMATON (VII.55(b)): the acceptance P_m(w), every parse's posterior mass and the
    surprisal agree with CONSTRAIN by the sentence's yield automaton at Law() and with the drawer's density, to 1e-10;
    on S -> <S><S> | a | b | T, T -> a a at "a a b" (unit base): three parses, posteriors 0.88112, 0.05944, 0.05944
    (to 5 places), P_m(w) = 0.0069445, surprisal 4.9698;
  * MARKED CONSTITUENTS (VII.55(c)): the witness's mark on words 1..2 drops (S, 1, 3); of the two parses one respects
    it and carries posterior 1; two crossing marks leave no parse and are refused;
  * WHERE A CONSTITUENT SITS (VII.55(c)): the constituent table is Σ posterior · (number of R-nodes spanning i..j) on
    the ambiguous grammars; on the repeat cycle S -> <S> | a at "a" the copy (S, 0, 1) counts the repeats:
    1 / (1 - P(S -> S)) = √2 at equal shares under the unit charge (P(S -> S) = 1 - 1/√2), above one;
  * THE COUNTING BRIDGE (VII.54(d)): the span form's expected counts = the yield automaton's constrained grammar's
    (random grammars, token-free cycles and empty bodies included) = the oracle's; on unambiguous sentences they are
    the complete counts of the one parse (the complete-counts E-step); on VII.25(e)'s witness s -> <T> | <U>,
    T -> a | b, U -> a at the sentence a, the hand values (1/3, 2/3, 1/3, 0, 2/3), odds 1/2 : 1/4, surprisal
    ln(4/3); EM through `sentence_counts` runs and its fit never falls (measured: -5.6699 -> -4.5261 in 8 rounds on
    the three-sentence corpus below);
  * K-BEST (VII.54(a)): the first k of the probability order through forgetting are the parses sorted by posterior;
  * PREFIXES (VII.54(e)): the next-token odds sum over the viable continuations to (P(prefix u) - P_m(u)) / P(prefix u)
    and are the hand ratios on a finite language; completions start with the prefix; refusals.
  * ANNEALED AND VITERBI ROUNDS, BY TARGET (VII.54(f)′, VII.54(f)″): `tempered_counts` and `tempered_fit` equal the
    enumerated forest's escort counts and (1/beta) ln sum P^beta (random grammars, both the span and the automaton
    route, beta in {0.3, 1, 2.5}); at beta = 1 they are `sentence_counts`' counts and fit (1e-10); the counts conserve
    flow with root mass one and TARGET installs them (at beta = 1 the plain EM round's shares, 1e-9); TARGET at the
    tempered counts never lowers the tempered fit over 10 rounds at beta in {0.5, 2, 4} (measured: -4.508517 ->
    -2.877227, -5.525733 -> -3.948333, -5.589232 -> -4.006892); `best_parse_counts` are the omega-weighted uses of
    `best_parses` (root mass one) and TARGET at them installs the plug-in's share vector on those parses (1e-9,
    random grammars and every Viterbi round); TARGET at the best-parse counts never lowers the best-parse fit
    (-5.647018 -> -4.064655 over 10 rounds); a one-parse sentence gives its complete counts at every beta; the
    infinite forest S -> <S> | a at a (abscissa of convergence 0) admits every beta > 0 (closed form r / (1 - r), r
    = p^beta); on S -> <S> | <T> | a, T -> <S> at a the abscissa solves p1^beta + p2^beta = 1 (about 0.4144) and
    beta at or below it is refused. The drawing route (draws from the forest escort) is not a function here.
Lean cited (full names, shipped): `PricedGrammars.TokenChecker.spanForm`,
`PricedGrammars.TokenChecker.pairLabelMask`, `PricedGrammars.TokenChecker.markedSpanForm`,
`PricedGrammars.TokenChecker.run_spanForm_start_nonempty_iff`,
`PricedGrammars.TokenChecker.run_spanForm_subsingleton`,
`PricedGrammars.TokenChecker.card_copies_le_sq_of_subset_spanForm`,
`PricedGrammars.TokenChecker.run_markedSpanForm_nonempty_iff`. VII.54 and VII.55 are the book's theorems
(`PricedGrammars.Book.ChapterVII.sentenceChecker_parses_theory`, `PricedGrammars.Book.ChapterVII.uniqueRun_conditional_theory` and the other
theorems of VII.54 and VII.55 in that chapter), cited here by label.
"""

import itertools
import math
from collections import Counter

import lean_index
import numpy as np
import pytest

import scfg
from scfg import Drawer, Grammar, InvalidArgument, Refused, UnitCharge, WrongType
from scfg.derivation import Derivation
from scfg.estimation import Corpus, complete_counts, em, em_round, estimate
from scfg.estimation.sharemap import flow_checked
from scfg.measure.counting_sequence import discovery_exponent
from scfg.measure.visitation import production_visits
from scfg.parse_by_theorem import (
    AutomatonCounts,
    best_parse_counts,
    best_parse_fit,
    best_parses,
    completions,
    constrained_counts,
    k_best_parses,
    next_token_odds,
    perplexity,
    recognised,
    sentence_counts,
    surprisal,
    tempered_counts,
    tempered_fit,
    viable,
)
from scfg.structure import HeightAutomaton, Law, TokenAutomaton, YieldAutomaton, acceptance_probability, span_form
from scfg.structure.automaton import run
from scfg.target import from_expected_counts

# -- the oracles -----------------------------------------------------------------------------------------------


def parses(g, w):
    """Every parse of `w` from the start: span splits over the bodies; each production must emit a token or
    have its references each spell a nonempty word (unary chains allowed when acyclic)."""
    w = tuple(w)
    memo = {}

    def of(R, i, j):
        key = (R, i, j)
        if key not in memo:
            memo[key] = [Derivation(p, kids) for p in g.rule(R) for kids in fill(p.body, 0, i, j)]
        return memo[key]

    def fill(body, k, i, j):
        if k == len(body):
            return [()] if i == j else []
        s = body[k]
        if isinstance(s, str):
            return fill(body, k + 1, i + 1, j) if i < j and w[i] == s else []
        out = []
        for m in range(i + 1, j - (len(body) - k - 1) + 1):  # each later symbol spells a token at least
            for d in of(s.name, i, m):
                out.extend((d,) + rest for rest in fill(body, k + 1, m, j))
        return out

    return of(g.start, 0, len(w))


def prob(p, d):
    return math.prod(float(p.probabilities[n.production.key]) for n in d.nodes())


def posterior(p, found):
    m = np.array([prob(p, d) for d in found])
    return m / m.sum(), float(m.sum())


def spans(d):
    """`(rule, i, j)` of every node of `d` (the grammar's own bodies), with multiplicity."""
    out = []

    def walk(node, i):
        pos = i
        kids = iter(node.children)
        for s in node.production.body:
            if isinstance(s, str):
                pos += 1
            else:
                pos = walk(next(kids), pos)
        out.append((node.rule, i, pos))
        return pos

    walk(d, 0)
    return Counter(out)


def counts_of(g, d):
    c = np.zeros(len(g.productions))
    pos = g.production_positions
    for n in d.nodes():
        c[pos[n.production.key]] += 1
    return c


def random_grammar(seed, token_free=False):
    """Up to three rules over a, b; each rule's first production one token. Without `token_free` every other
    production emits a token or branches (finite parse sets); with it, empty bodies and unit cycles too."""
    rng = np.random.default_rng(seed)
    names = [f"R{i}" for i in range(int(rng.integers(1, 4)))]
    rules = {}
    for R in names:
        alts = [f'"{rng.choice(["a", "b"])}"']
        for _ in range(int(rng.integers(1, 4))):
            x, y = rng.choice(names), rng.choice(names)
            t = rng.choice(["a", "b"])
            kinds = [f"{x} {y}", f'{x} "{t}"', f'"{t}" {x}', f'"{t}"']
            if token_free:
                kinds += [f"{x}", "ε"]
            alts.append(str(rng.choice(kinds)))
        rules[R] = alts
    text = "\n".join(f"{R} -> " + " | ".join(dict.fromkeys(a)) for R, a in rules.items())
    return Grammar.from_text(text)


def random_shares(g, seed):
    rng = np.random.default_rng(seed)
    out = {}
    for R in g.rules:
        x = rng.uniform(0.3, 1.7, len(g.rule(R)))
        out[R] = list(x * len(x) / x.sum())
    return out


def a_sentence(p, seed, longest=6):
    for d in p.sample(200, seed=seed):
        if 1 <= len(d.tokens) <= longest:
            return d.tokens
    return p.sample(1, seed=seed)[0].tokens[:1] or ("a",)


AMBIGUOUS = 'S -> S S | "a" | "b" | T\nT -> "a" "a"'
AAB = ("a", "a", "b")
WITNESS = 's -> T | U\nT -> "a" | "b"\nU -> "a"'


# -- the span form: copies and CKY items (VII.D30, VII.55(b)) ----------------------------------------------------


@pytest.mark.parametrize("seed", range(30))
def test_copies_at_most_n_plus_1_squared_and_exactly_the_cky_items(seed):
    g = random_grammar(seed)
    p = g.price(shares=random_shares(g, seed))
    w = a_sentence(p, seed)
    found = parses(g, w)
    assert found
    form = span_form(p, w)
    n = len(w)
    assert all(c <= (n + 1) ** 2 for c in form.copies_per_rule().values())
    assert set(form.items) == {item for d in found for item in spans(d)}         # the CKY items of the parses
    assert all(i <= j for _, i, j in form.items)
    assert form.grammar.start == f"{g.start}#0-{n}"


def test_witness_six_copies_on_s_s_s_a():
    """S -> <S><S> | a at "a a a": six copies (S, i, j), 0 <= i < j <= 3; two parses."""
    p = Grammar.from_text('S -> S S | "a"').price()
    form = span_form(p, ["a"] * 3)
    assert sorted(form.items) == [("S", i, j) for i in range(3) for j in range(i + 1, 4)]
    assert len(form.items) == 6 and form.copies_per_rule() == {"S": 6}
    assert len(k_best_parses(p, ["a"] * 3, 10)) == 2


def test_a_sentence_the_grammar_cannot_spell_is_refused():
    p = Grammar.from_text(AMBIGUOUS).price()
    with pytest.raises(Refused, match="cannot spell"):
        span_form(p, ["a", "c"])
    with pytest.raises(Refused, match="cannot spell"):
        k_best_parses(p, ["c"], 3)
    with pytest.raises(Refused):
        surprisal(p, ["c"])
    assert recognised(p, AAB) and not recognised(p, ["c"])
    with pytest.raises(WrongType):
        span_form(p, "aab")                                                       # a sentence is a token list
    with pytest.raises(WrongType):
        span_form(Grammar.from_text(AMBIGUOUS), AAB)                              # a pricing, not a grammar


# -- one forest with the yield automaton (VII.55(b)) -------------------------------------------------------------


def test_posterior_masses_on_three_parses_agree_with_the_yield_automaton():
    """S -> <S><S> | a | b | T, T -> a a at "a a b" (unit base): three parses, posteriors 0.88112, 0.05944, 0.05944;
    P_m(w) = 0.0069445; surprisal 4.9698."""
    g = Grammar.from_text(AMBIGUOUS)
    p = g.price()
    found = parses(g, AAB)
    assert len(found) == 3
    post, mass = posterior(p, found)
    np.testing.assert_allclose(sorted(post, reverse=True), [0.88112, 0.05944, 0.05944], atol=5e-6)
    assert mass == pytest.approx(0.0069445, rel=1e-4)
    form = span_form(p, AAB)
    ya = YieldAutomaton(g, TokenAutomaton.sentence(AAB))
    assert form.acceptance() == pytest.approx(mass, rel=1e-10)
    assert form.acceptance() == pytest.approx(acceptance_probability(p, ya), rel=1e-10)
    assert form.surprisal() == pytest.approx(surprisal(p, AAB), rel=1e-10) == pytest.approx(4.9698, abs=5e-5)
    change = p.constrain(ya, shares=Law())
    drawer = Drawer(p, ya)
    for d, pi in zip(found, post):
        assert form.posterior(d) == pytest.approx(pi, rel=1e-10)
        assert form.posterior(d) == pytest.approx(prob(change.priced, change.record.product.lift(d)), rel=1e-10)
        assert form.posterior(d) == pytest.approx(drawer.density(d) * prob(p, d), rel=1e-9)
        assert form.forget(form.lift(d)) == d


@pytest.mark.parametrize("seed", range(12))
def test_one_forest_on_random_grammars(seed):
    g = random_grammar(200 + seed)
    p = g.price(shares=random_shares(g, seed))
    w = a_sentence(p, seed, longest=5)
    found = parses(g, w)
    post, mass = posterior(p, found)
    form = span_form(p, w)
    assert form.acceptance() == pytest.approx(mass, rel=1e-10)
    assert sum(form.posterior(d) for d in found) == pytest.approx(1.0, rel=1e-10)  # nothing else carries mass
    for d, pi in zip(found, post):
        assert form.posterior(d) == pytest.approx(pi, rel=1e-9)
    for d in Drawer(form.priced).draws(20, seed=seed):                          # its draws forget to parses of w
        assert form.forget(d).tokens == tuple(w)


# -- marked constituents (VII.55(c)) -----------------------------------------------------------------------------


def test_marked_constituents_witness():
    """The mark on words 1..2 of "a a a" drops (S, 1, 3); of the two parses one respects it, posterior 1."""
    p = Grammar.from_text('S -> S S | "a"').price()
    w = ["a"] * 3
    marked = span_form(p, w, marks=[(0, 2)])
    assert ("S", 1, 3) not in marked.items and len(marked.items) == 5
    found = parses(p.grammar, w)
    kept = [d for d in found if ("S", 1, 3) not in spans(d)]
    assert len(found) == 2 and len(kept) == 1
    assert marked.posterior(kept[0]) == pytest.approx(1.0, rel=1e-12)
    with pytest.raises(InvalidArgument, match="respecting the marks"):
        marked.lift(next(d for d in found if d is not kept[0]))
    assert marked.acceptance() == pytest.approx(prob(p, kept[0]), rel=1e-10)
    assert k_best_parses(p, w, 5, marks=[(0, 2)]) == (kept[0],)
    with pytest.raises(Refused, match="respects the marks"):
        span_form(p, w, marks=[(0, 2), (1, 3)])                                  # two crossing marks: no parse
    with pytest.raises(InvalidArgument):
        span_form(p, w, marks=[(2, 5)])
    with pytest.raises(WrongType):
        span_form(p, w, marks=[3])


def test_marks_on_the_ambiguous_grammar_keep_the_respecting_parses_at_their_relative_odds():
    g = Grammar.from_text(AMBIGUOUS)
    p = g.price(shares={"S": [1.3, 0.9, 0.8, 1.0], "T": [1.0]})
    w = ("a", "a", "b", "a")
    found = parses(g, w)
    marks = [(1, 3)]
    keep = [d for d in found if not any((i < 1 < j < 3) or (1 < i < 3 < j) for _, i, j in spans(d))]
    assert 0 < len(keep) < len(found)
    post, mass = posterior(p, keep)
    form = span_form(p, w, marks=marks)
    assert form.acceptance() == pytest.approx(mass, rel=1e-10)
    for d, pi in zip(keep, post):
        assert form.posterior(d) == pytest.approx(pi, rel=1e-10)


# -- where a constituent sits (VII.55(c)) ------------------------------------------------------------------------


@pytest.mark.parametrize("text,w", [(AMBIGUOUS, AAB), (AMBIGUOUS, ("a", "a", "b", "a")), ('S -> S S | "a"', ("a",) * 4)])
def test_the_constituent_table_is_the_expected_count_of_nodes_per_span(text, w):
    g = Grammar.from_text(text)
    p = g.price(shares=random_shares(g, 5))
    found = parses(g, w)
    post, _ = posterior(p, found)
    oracle = Counter()
    for d, pi in zip(found, post):
        for item, c in spans(d).items():
            oracle[item] += pi * c
    table = span_form(p, w).constituent_table()
    assert set(table) == set(oracle)
    for item, v in oracle.items():
        assert table[item] == pytest.approx(v, rel=1e-9)
    assert table[(g.start, 0, len(w))] == pytest.approx(1.0, rel=1e-12)
    assert all(v <= 1 + 1e-12 for v in table.values())                          # no repeats: probabilities


@pytest.mark.parametrize("shares", [[1.0, 1.0], [1.5, 0.5], [0.4, 1.6]])
def test_the_constituent_table_counts_the_repeats_of_a_cycle(shares):
    """S -> <S> | a at "a": every derivation S^k a yields a; the copy (S, 0, 1) counts k + 1 nodes, expected
    1 / (1 - P(S -> S)) (√2 at equal shares under the unit charge): above one, not a probability."""
    g = Grammar.from_text('S -> S | "a"')
    p = g.price(UnitCharge(), shares={"S": shares})
    stay = float(p.probabilities[("S", 0)])
    form = span_form(p, ["a"])
    assert form.items == (("S", 0, 1),)
    assert form.acceptance() == pytest.approx(1.0, rel=1e-12)
    v = form.constituent_table()[("S", 0, 1)]
    assert v == pytest.approx(1 / (1 - stay), rel=1e-10) and v > 1
    if shares == [1.0, 1.0]:
        assert v == pytest.approx(math.sqrt(2), rel=1e-10)


# -- the counting bridge (VII.54(d)) -----------------------------------------------------------------------------


def test_counting_bridge_hand_values_on_the_witness():
    """s -> <T> | <U>, T -> a | b, U -> a at the sentence a, equal shares, unit charge: odds 1/2 : 1/4 (U : T),
    posterior (1/3, 2/3), expected counts (1/3, 2/3, 1/3, 0, 2/3), surprisal ln(4/3)."""
    g = Grammar.from_text(WITNESS)
    p = g.price(UnitCharge())
    form = span_form(p, ["a"])
    hand = [1 / 3, 2 / 3, 1 / 3, 0.0, 2 / 3]
    np.testing.assert_allclose(form.expected_counts(), hand, atol=1e-12)
    np.testing.assert_allclose(sentence_counts([["a"]])(p), hand, atol=1e-12)
    np.testing.assert_allclose(sentence_counts([["a"]], route="yield")(p), hand, atol=1e-12)
    ya = YieldAutomaton(g, TokenAutomaton.sentence(["a"]))
    np.testing.assert_allclose(constrained_counts(p, ya), hand, atol=1e-12)
    assert form.acceptance() == pytest.approx(1 / 2 + 1 / 4, rel=1e-12)
    assert surprisal(p, ["a"]) == pytest.approx(math.log(4 / 3), rel=1e-12)
    T, U = sorted(parses(g, ["a"]), key=lambda d: d.children[0].rule)
    assert prob(p, U) == pytest.approx(1 / 2) and prob(p, T) == pytest.approx(1 / 4)
    assert k_best_parses(p, ["a"], 2) == (U, T)
    table = form.constituent_table()
    assert table == pytest.approx({("s", 0, 1): 1.0, ("T", 0, 1): 1 / 3, ("U", 0, 1): 2 / 3})


@pytest.mark.parametrize("seed", range(12))
def test_counting_bridge_span_equals_yield_equals_the_oracle(seed):
    g = random_grammar(300 + seed)
    p = g.price(shares=random_shares(g, seed))
    w = a_sentence(p, seed, longest=5)
    found = parses(g, w)
    post, _ = posterior(p, found)
    oracle = sum(pi * counts_of(g, d) for d, pi in zip(found, post))
    span = span_form(p, w).expected_counts()
    np.testing.assert_allclose(span, oracle, rtol=1e-9, atol=1e-12)
    np.testing.assert_allclose(constrained_counts(p, YieldAutomaton(g, TokenAutomaton.sentence(w))), span,
                               rtol=1e-9, atol=1e-12)


@pytest.mark.parametrize("seed", range(8))
def test_counting_bridge_with_token_free_cycles_and_empty_bodies(seed):
    """Infinitely many parses: the two routes still agree (one derivation set, VII.55(b))."""
    g = random_grammar(400 + seed, token_free=True)
    p = g.price(shares=random_shares(g, seed))
    w = a_sentence(p, seed, longest=3)
    form = span_form(p, w)
    ya = YieldAutomaton(g, TokenAutomaton.sentence(w))
    np.testing.assert_allclose(form.expected_counts(), constrained_counts(p, ya), rtol=1e-8, atol=1e-11)
    assert form.acceptance() == pytest.approx(acceptance_probability(p, ya), rel=1e-10)


def test_counting_bridge_on_single_parses_is_the_complete_counts_estep():
    """An unambiguous grammar: each sentence's posterior is its one parse, so the count function is the complete counts of
    the parses (weighted by the normalised omega)."""
    g = Grammar.from_text('E -> E "+" T | T\nT -> "x" | "(" E ")"')
    p = g.price(shares={"E": [1.3, 0.7], "T": [1.1, 0.9]})
    sentences = [["x"], ["x", "+", "x"], ["(", "x", "+", "x", ")", "+", "x"]]
    omega = [1.0, 2.0, 0.5]
    trees = [parses(g, s) for s in sentences]
    assert all(len(t) == 1 for t in trees)
    w = np.array(omega) / sum(omega)
    complete = complete_counts(Corpus([t[0] for t in trees], omega=list(w)))(p)
    np.testing.assert_allclose(sentence_counts(sentences, omega)(p), complete, rtol=1e-10, atol=1e-12)
    np.testing.assert_allclose(sentence_counts(sentences, omega, route="yield")(p), complete, rtol=1e-10, atol=1e-12)


def test_em_through_sentence_counts_runs_and_its_fit_never_falls():
    """Three sentences on the ambiguous grammar; 8 rounds; measured fit -5.6699 -> -4.5261."""
    g = Grammar.from_text(AMBIGUOUS)
    p = g.price()
    corpus = [AAB, ("a", "a", "b", "a"), ("b", "a")]
    count_fn = sentence_counts(corpus)
    fits = [count_fn.log_fit(p)]
    run = em(p, count_fn, 8)
    fits += [count_fn.log_fit(r.priced) for r in run.rounds]
    assert len(run.rounds) == 8
    assert all(b >= a - 1e-10 for a, b in itertools.pairwise(fits))
    assert fits[0] == pytest.approx(-5.6699, abs=5e-4) and fits[-1] == pytest.approx(-4.5261, abs=5e-4)
    assert fits[0] == pytest.approx(-sum(surprisal(p, s) for s in corpus) / 3, rel=1e-10)
    yield_run = em(p, sentence_counts(corpus, route="yield"), 8)                 # the same rounds by the yield route
    np.testing.assert_allclose(yield_run.priced.shares.array, run.priced.shares.array, rtol=1e-7)


def test_em_with_marks_and_with_a_masking_round():
    """Marks feed the E-step; a production no sentence uses is masked in round one and the count function reads the masked
    skeleton the rounds hand it."""
    g = Grammar.from_text(AMBIGUOUS)
    p = g.price()
    run = em(p, sentence_counts([("a", "a", "a")], marks=[[(0, 2)]]), 3)
    assert len(run.priced.grammar.productions) < len(g.productions)              # b never used: masked
    run = em(p, sentence_counts([("a", "a"), ("a",)]), 3)
    assert len(run.rounds) == 3


def test_the_automaton_door_on_a_structural_automaton():
    """AutomatonCounts reads any constraint automaton: a height window, and the product with a sentence."""
    g = Grammar.from_text(AMBIGUOUS)
    p = g.price()
    count_fn = AutomatonCounts([HeightAutomaton(3), lambda gg: YieldAutomaton(gg, TokenAutomaton.sentence(AAB))], [1, 3])
    N = count_fn(p)
    np.testing.assert_allclose(N, 0.25 * constrained_counts(p, HeightAutomaton(3))
                               + 0.75 * span_form(p, AAB).expected_counts(), rtol=1e-9, atol=1e-12)
    assert count_fn.log_fit(p) == pytest.approx(0.25 * math.log(acceptance_probability(p, HeightAutomaton(3)))
                                            + 0.75 * math.log(span_form(p, AAB).acceptance()), rel=1e-10)
    stale = AutomatonCounts([YieldAutomaton(Grammar.from_text('S -> "a"'), TokenAutomaton.sentence(["a"]))])
    with pytest.raises(InvalidArgument, match="function of the grammar"):
        stale(p)


def test_door_refusals():
    for bad in (dict(route="inside"), dict(omega=[1.0, -1.0]), dict(omega=[1.0])):
        with pytest.raises(InvalidArgument):
            sentence_counts([["a"], ["b"]], **bad)
    with pytest.raises(InvalidArgument, match="span form"):
        sentence_counts([["a"]], marks=[[(0, 1)]], route="yield")
    with pytest.raises(InvalidArgument):
        sentence_counts([])
    with pytest.raises(Refused):
        constrained_counts(Grammar.from_text(AMBIGUOUS).price(), YieldAutomaton(
            Grammar.from_text(AMBIGUOUS), TokenAutomaton.sentence(["c"])))


# -- k-best (VII.54(a)) ------------------------------------------------------------------------------------------


@pytest.mark.parametrize("w", [AAB, ("a", "a", "b", "a"), ("a", "a", "a")])
def test_k_best_is_the_parses_sorted_by_posterior(w):
    g = Grammar.from_text(AMBIGUOUS)
    p = g.price(shares={"S": [1.3, 0.9, 0.8, 1.0], "T": [1.0]})
    found = parses(g, w)
    post, _ = posterior(p, found)
    best = k_best_parses(p, w, len(found) + 3)
    assert set(best) == set(found) and len(best) == len(found)                    # fewer when there are fewer
    form = span_form(p, w)
    masses = [form.posterior(d) for d in best]
    assert all(a >= b - 1e-12 for a, b in itertools.pairwise(masses))
    np.testing.assert_allclose(masses, sorted(post, reverse=True), rtol=1e-9)
    assert k_best_parses(p, w, 2) == best[:2]


# -- perplexity and prefixes (VII.54(b),(e)) ----------------------------------------------------------------------


def test_perplexity_is_the_exponential_of_the_weighted_mean_surprisal():
    p = Grammar.from_text(AMBIGUOUS).price()
    corpus = [AAB, ("b",)]
    assert perplexity(p, corpus, [3, 1]) == pytest.approx(
        math.exp(0.75 * surprisal(p, AAB) + 0.25 * surprisal(p, ("b",))), rel=1e-12)
    assert perplexity(p, corpus) == pytest.approx(math.exp(sum(surprisal(p, s) for s in corpus) / 2), rel=1e-12)


@pytest.mark.parametrize("u", [(), ("a",), ("a", "a"), ("b", "a")])
def test_next_token_odds_sum_to_the_ratio_of_acceptance_masses(u):
    g = Grammar.from_text(AMBIGUOUS)
    p = g.price(shares={"S": [1.3, 0.9, 0.8, 1.0], "T": [1.0]})
    odds = next_token_odds(p, u)
    here = acceptance_probability(p, YieldAutomaton(g, TokenAutomaton.prefix(u)))
    whole = acceptance_probability(p, YieldAutomaton(g, TokenAutomaton.sentence(u))) if recognised(p, u) else 0.0
    assert set(odds) == {"a", "b"}
    assert sum(odds.values()) == pytest.approx((here - whole) / here, rel=1e-9)
    for t, r in odds.items():
        there = acceptance_probability(p, YieldAutomaton(g, TokenAutomaton.prefix(list(u) + [t])))
        assert r == pytest.approx(there / here, rel=1e-12)


def test_next_token_odds_on_a_finite_language_by_hand():
    """S -> a <B> | a c, B -> b | b b: after a, b with P(S -> a B) and c with P(S -> a c); after a b, b with
    P(B -> b b) and the sentence a b ends with P(B -> b)."""
    g = Grammar.from_text('S -> "a" B | "a" "c"\nB -> "b" | "b" "b"')
    p = g.price(shares={"S": [1.4, 0.6], "B": [0.5, 1.5]})
    P = p.probabilities
    assert next_token_odds(p, ["a"]) == pytest.approx({"b": P[("S", 0)], "c": P[("S", 1)]})
    assert next_token_odds(p, ["a", "b"]) == pytest.approx({"b": P[("B", 1)]})
    assert next_token_odds(p, ["a", "c"]) == {}
    assert viable(p, ["a", "b", "b"]) and not viable(p, ["b"]) and not viable(p, ["a", "c", "c"])
    with pytest.raises(Refused, match="not viable"):
        next_token_odds(p, ["b"])
    with pytest.raises(Refused):
        completions(p, ["c"])
    for d in completions(p, ["a", "b"]).draws(30, seed=2):
        assert d.tokens[:2] == ("a", "b")


# -- the Lean cited --------------------------------------------------------------------------------------------


def test_cited_lean_names_resolve():
    """Every full Lean name cited by this file, the span form and the parsing functions is shipped."""
    root = scfg.__file__.rsplit("/", 1)[0]
    found = lean_index.scan([__file__, f"{root}/structure/span_form.py", f"{root}/parse_by_theorem.py"],
                            full_only=True)
    if found is None:
        pytest.skip(lean_index.SKIP_REASON)
    missing, cited = found
    assert cited >= 10, cited
    assert not missing, missing


def test_the_derivation_runs_through_run_of_the_yield_automaton():
    """The sentence instance's accepted derivations are the span grammar's, forgotten (one derivation set)."""
    g = Grammar.from_text(AMBIGUOUS)
    p = g.price()
    ya = YieldAutomaton(g, TokenAutomaton.sentence(AAB))
    form = span_form(p, AAB)
    for d in Drawer(form.priced).draws(40, seed=4):
        assert ya.accepts(run(ya, form.forget(d)))


# -- annealed and Viterbi rounds, by TARGET (VII.54(f)′, VII.54(f)″) ---------------------------------------------------


ANNEAL_START = {"S": [0.6, 1.6, 0.8, 1.0], "T": [1.0]}
ANNEAL_CORPUS = [AAB, ("a", "a", "a"), ("a", "a", "b", "a"), ("b", "a"), ("a", "a")]
ANNEAL_OMEGA = [2, 1, 1, 1, 1]


def tempered_oracle(p, w, beta):
    """`Σ_τ P(τ)^β cnt(τ) / Σ_τ P(τ)^β` and `(1/β) ln Σ_τ P(τ)^β` over the enumerated parses of `w`."""
    found = parses(p.grammar, w)
    pw = np.array([prob(p, d) for d in found]) ** beta
    counts = sum(x * counts_of(p.grammar, d) for x, d in zip(pw, found)) / pw.sum()
    return counts, math.log(pw.sum()) / beta


def test_tempered_counts_at_beta_one_are_the_sentence_counts():
    p = Grammar.from_text(AMBIGUOUS).price(shares=ANNEAL_START)
    count_fn = sentence_counts(ANNEAL_CORPUS, ANNEAL_OMEGA)
    np.testing.assert_allclose(tempered_counts(p, ANNEAL_CORPUS, 1.0, ANNEAL_OMEGA), count_fn(p), rtol=1e-10, atol=1e-10)
    assert tempered_fit(p, ANNEAL_CORPUS, 1.0, ANNEAL_OMEGA) == pytest.approx(count_fn.log_fit(p), abs=1e-10)


@pytest.mark.parametrize("seed", range(8))
@pytest.mark.parametrize("beta", [0.3, 1.0, 2.5])
def test_tempered_counts_and_fit_against_the_enumerated_forest(seed, beta):
    g = random_grammar(300 + seed)
    p = g.price(shares=random_shares(g, seed))
    w = a_sentence(p, seed, longest=5)
    counts, fit = tempered_oracle(p, w, beta)
    np.testing.assert_allclose(tempered_counts(p, [w], beta), counts, rtol=1e-9, atol=1e-12)
    assert tempered_fit(p, [w], beta) == pytest.approx(fit, rel=1e-9, abs=1e-12)
    via = [lambda gg, w=w: YieldAutomaton(gg, TokenAutomaton.sentence(w))]                 # the automaton route
    np.testing.assert_allclose(tempered_counts(p, via, beta), counts, rtol=1e-9, atol=1e-12)
    assert tempered_fit(p, via, beta) == pytest.approx(fit, rel=1e-9, abs=1e-12)


@pytest.mark.parametrize("beta", [0.5, 1.0, 2.0])
def test_tempered_counts_conserve_flow_and_target_installs_them(beta):
    """Root mass one, flow conserved; TARGET installs the count table; at beta = 1 its share vector is the plain EM
    round's (to 1e-9)."""
    p = Grammar.from_text(AMBIGUOUS).price(shares=ANNEAL_START)
    N = tempered_counts(p, ANNEAL_CORPUS, beta, ANNEAL_OMEGA)
    flow_checked(p.grammar, N, root_mass=1.0)
    installed = from_expected_counts(p.grammar, N)
    np.testing.assert_allclose(production_visits(installed).array, N, rtol=1e-8)
    if beta == 1.0:
        plain = em_round(p, sentence_counts(ANNEAL_CORPUS, ANNEAL_OMEGA)(p))
        np.testing.assert_allclose(installed.shares.array, plain.priced.shares.array, atol=1e-9)


@pytest.mark.parametrize("beta, measured", [
    (0.5, [-4.508517, -2.905673, -2.884453, -2.879077, -2.877703, -2.877350, -2.877259, -2.877235, -2.877229,
           -2.877228, -2.877227]),
    (2.0, [-5.525733, -3.948736, -3.948334] + [-3.948333] * 8),
    (4.0, [-5.589232] + [-4.006892] * 10),
])
def test_the_annealed_round_never_lowers_the_tempered_fit(beta, measured):
    """TARGET at the tempered counts, 10 rounds on the small ambiguous corpus: L_beta never falls (measured)."""
    cur = Grammar.from_text(AMBIGUOUS).price(shares=ANNEAL_START)
    fits = [tempered_fit(cur, ANNEAL_CORPUS, beta, ANNEAL_OMEGA)]
    for _ in range(10):
        cur = from_expected_counts(cur.grammar, tempered_counts(cur, ANNEAL_CORPUS, beta, ANNEAL_OMEGA))
        fits.append(tempered_fit(cur, ANNEAL_CORPUS, beta, ANNEAL_OMEGA))
    assert all(b >= a - 1e-12 * (1 + abs(a)) for a, b in itertools.pairwise(fits))
    np.testing.assert_allclose(fits, measured, atol=1e-6)


def test_the_viterbi_round_never_lowers_the_best_parse_fit():
    """TARGET at the best-parse counts, 10 rounds: the best-parse fit never falls (measured -5.647018 -> -4.064655),
    and each round installs the plug-in's share vector on the best parses (1e-9)."""
    cur = Grammar.from_text(AMBIGUOUS).price(shares=ANNEAL_START)
    fits = [best_parse_fit(cur, ANNEAL_CORPUS, ANNEAL_OMEGA)]
    for _ in range(10):
        found = best_parses(cur, ANNEAL_CORPUS)
        for d, w in zip(found, ANNEAL_CORPUS):
            assert d.tokens == tuple(w) and d == k_best_parses(cur, w, 1)[0]
        plug_in = estimate(cur, Corpus(found, ANNEAL_OMEGA)).priced
        cur = from_expected_counts(cur.grammar, best_parse_counts(cur, ANNEAL_CORPUS, ANNEAL_OMEGA))
        np.testing.assert_allclose(cur.shares.array, plug_in.shares.array, atol=1e-9)
        fits.append(best_parse_fit(cur, ANNEAL_CORPUS, ANNEAL_OMEGA))
    assert all(b >= a - 1e-12 * (1 + abs(a)) for a, b in itertools.pairwise(fits))
    np.testing.assert_allclose(fits, [-5.647018] + [-4.064655] * 10, atol=1e-6)
    g = cur.grammar
    best = max(parses(g, AAB), key=lambda d: prob(cur, d))
    assert best_parses(cur, [AAB])[0] == best


@pytest.mark.parametrize("seed", range(6))
def test_best_parse_counts_are_the_uses_and_target_gives_the_plug_in(seed):
    """The best-parse counts are the omega-weighted uses of the best parses, flow-conserving with root mass one;
    TARGET at them installs the plug-in's share vector on the best parses (1e-9), zero rows included."""
    g = random_grammar(300 + seed)
    p = g.price(shares=random_shares(g, seed))
    ws = [a_sentence(p, seed + k, longest=5) for k in range(3)]
    omega = [1.0, 2.0, 3.0]
    N = best_parse_counts(p, ws, omega)
    found = best_parses(p, ws)
    np.testing.assert_allclose(N, sum(x * counts_of(g, d) for x, d in zip(omega, found)) / 6.0, atol=1e-12)
    flow_checked(g, N, root_mass=1.0)
    installed = from_expected_counts(g, N)
    np.testing.assert_allclose(installed.shares.array, estimate(p, Corpus(found, omega)).priced.shares.array,
                               atol=1e-9)


@pytest.mark.parametrize("beta", [0.2, 0.5, 1.0, 3.0, 7.0])
def test_one_parse_gives_its_complete_counts_at_every_beta(beta):
    p = Grammar.from_text(AMBIGUOUS).price(shares=ANNEAL_START)
    (only,) = parses(p.grammar, ("b", "a"))
    np.testing.assert_allclose(tempered_counts(p, [("b", "a")], beta), counts_of(p.grammar, only), atol=1e-10)
    assert tempered_fit(p, [("b", "a")], beta) == pytest.approx(math.log(prob(p, only)), rel=1e-10)


def test_an_infinite_forest_with_abscissa_zero_admits_every_positive_beta():
    """S -> <S> | a at a: the parses S^k a, mass q p^k; r = p^beta; expected S -> S uses r / (1 - r),
    L_beta = ln q - ln(1 - r) / beta."""
    p = Grammar.from_text('S -> S | "a"').price()
    P, q = p.probabilities[("S", 0)], p.probabilities[("S", 1)]
    for beta in (0.1, 0.5, 1.0, 3.0):
        r = P ** beta
        np.testing.assert_allclose(tempered_counts(p, [["a"]], beta), [r / (1 - r), 1.0], rtol=1e-9)
        assert tempered_fit(p, [["a"]], beta) == pytest.approx(math.log(q) - math.log(1 - r) / beta, rel=1e-9)


def test_beta_at_or_below_a_positive_abscissa_is_refused():
    """S -> <S> | <T> | a, T -> <S> at a: the forest's escort sums r = p1^beta + p2^beta over a step, so its abscissa
    of convergence solves p1^beta + p2^beta = 1 (about 0.4144 at the unit base); above it the closed form, at or below
    it refused."""
    p = Grammar.from_text('S -> S | T | "a"\nT -> S').price()
    p1, p2, q = (p.probabilities[("S", i)] for i in range(3))
    abscissa = discovery_exponent(span_form(p, ["a"]).priced)
    assert p1 ** abscissa + p2 ** abscissa == pytest.approx(1.0, abs=1e-6) and 0.41 < abscissa < 0.42
    for beta in (0.5, 2.0):
        r = p1 ** beta + p2 ** beta
        np.testing.assert_allclose(tempered_counts(p, [["a"]], beta),
                                   [p1 ** beta / (1 - r), p2 ** beta / (1 - r), 1.0, p2 ** beta / (1 - r)], rtol=1e-9)
        assert tempered_fit(p, [["a"]], beta) == pytest.approx(math.log(q) - math.log(1 - r) / beta, rel=1e-9)
    for beta in (0.3, 0.0, -1.0):
        with pytest.raises(Refused, match="beta"):
            tempered_counts(p, [["a"]], beta)
        with pytest.raises(Refused, match="beta"):
            tempered_fit(p, [["a"]], beta)


def test_annealed_refusals():
    p = Grammar.from_text(AMBIGUOUS).price()
    with pytest.raises(Refused):
        tempered_counts(p, [["c"]], 2.0)
    with pytest.raises(Refused):
        best_parses(p, [["c"]])
    with pytest.raises(InvalidArgument):
        tempered_counts(p, [], 2.0)
    with pytest.raises(InvalidArgument):
        tempered_fit(p, [AAB], float("nan"))
    with pytest.raises(InvalidArgument):
        best_parse_fit(p, [AAB], omega=[1.0, 2.0])
