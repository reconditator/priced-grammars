"""G104 - strings: what the yield keeps of a derivation (VII.57).

Guarantee G104 (quoted):

    "Strings: a derivation's surprise is its word's surprise plus the parse's; the string entropy and the string
    divergence are bounded by the derivation ones, with equality exactly when the grammar is unambiguous on the
    support, respectively, at a finite derivation divergence, when the parse posteriors agree; under an injective yield the shares are identified from
    strings as from derivations; a word has finitely many parses iff no parse rule sits on a yield-neutral cycle;
    …; two witnesses say what strings cannot tell; … (VII.57)."

Checked against oracles written here (the parses of a word enumerated from the canonical order and grouped by
yield; posterior masses as products of the pricing's rows; entropies and divergences as finite sums):
  * (a) THE CHAIN RULE: on random grammars (empty bodies and unit cycles included), `chain_rule`'s three
    surprises are read independently and add up (1e-9); the parse surprisal is the oracle's `−ln(P(τ)/Σ P)`;
    on finite languages the derivation entropy is the string entropy plus the expected parse entropy, each a
    finite sum over the enumerated derivations (1e-10), and `string_entropy`'s bracket closes on it;
  * (b) ENTROPY: `H(P^y) ≤ H(P)`, the bracket holding the drawn estimate within its half-width on infinite
    languages; equality on unambiguous grammars (bracket and draws: zero parse entropy), strict inequality on
    ambiguous ones; at the support witness each support law is unambiguous and its string entropy is `H(P)`;
  * (c) DIVERGENCE: `KL(P^y ‖ Q^y) ≤ KL(P ‖ Q)` (bracket, random pairs of share vectors); on the witness c_W the
    rows (1/4, 1/4, 1/2) and (1/8, 1/8, 3/4), both posteriors given `a` (1/2, 1/2), `posteriors_agree`, and
    `KL(P^y ‖ Q^y) = KL(P ‖ Q) = ½ ln(4/3)` (1e-12); random pairs whose posteriors differ have a strict gap;
  * (d) IDENTIFICATION: d_support_W's two closed share vectors give rows (1/3, 0, 2/3) and (0, 1/3, 2/3),
    `Γ̄(s) = 4/3`, one string law (`a` 1/3, `c` 2/3), each support unambiguous, and differ at the start rule;
    d_W: `xyz` has two parses, and at random charges and share vectors the four word masses `P(xm)`, `P(xym)`,
    `P(myz)`, `P(mz)` recover the rows, which the chart reads back into the share vector (1e-9); two
    different share vectors give different string laws;
  * (e) FINITELY MANY PARSES: `parse_count` equals the oracle's count on random grammars with finite parse sets;
    on random grammars with empty bodies and unit cycles it is infinite exactly when an item of the word's
    forest sits at a rule on a yield-neutral cycle (the cycle form) and exactly when the forest is cyclic (the
    forest form); e_W: `a` has infinitely many parses, `s` is on a yield-neutral cycle, the forest is cyclic;
    a nullable side branch keeps a cycle yield-neutral, a token on it does not;
  * (f) WHAT STRINGS CANNOT TELL: f_nothing — `a` has probability one at every share vector and charge, every
    two share vectors give one string law while their derivation divergence is positive, and the string
    entropy is zero; f_partial — `P(b)` is the product of the drawn rows `P(s → ⟨B⟩)·P(B → b)`, two share
    vectors with one product give one string law, with different products different laws.
"""

import math
from collections import defaultdict

import numpy as np
import pytest
from witnesses import W_VII_57_c, W_VII_57_d, W_VII_57_d_support, W_VII_57_e, W_VII_57_f_nothing, W_VII_57_f_partial

import scfg
from scfg import Grammar
from scfg.enumeration.canonical import Canonical
from scfg.measure import (
    ambiguous_upto,
    divergence,
    entropy,
    posteriors_agree,
    same_string_law,
    string_divergence,
    string_entropy,
    word_mass,
)
from scfg.parse_by_theorem import chain_rule, parse_count, parse_entropy, parse_surprisal
from scfg.structure import span_form, yield_neutral_cycles

# -- oracles ---------------------------------------------------------------------------------------------------


def prob(p, d):
    return math.prod(float(p.probabilities[n.production.key]) for n in d.nodes())


def derivations_upto(g, size):
    c = Canonical(g)
    for k in range(1, size + 1):
        for r in range(c.count(k)):
            yield c.unrank(k, r)


def by_word(g, size):
    out = defaultdict(list)
    for d in derivations_upto(g, size):
        out[d.tokens].append(d)
    return out


def eta(t):
    return 0.0 if t <= 0 else -t * math.log(t)


def random_grammar(seed, token_free=False):
    """Up to three rules over a, b; each rule's first production one token. Without `token_free` every other
    production emits a token or branches (a parse of a word of length n has at most 2n − 1 nodes); with it,
    empty bodies and unit cycles too."""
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
    return Grammar.from_text("\n".join(f"{R} -> " + " | ".join(dict.fromkeys(a)) for R, a in rules.items()))


def random_shares(g, seed):
    rng = np.random.default_rng(seed)
    return {R: list((x := rng.uniform(0.3, 1.7, len(g.rule(R)))) * len(x) / x.sum()) for R in g.rules}


FINITE_AMBIGUOUS = 's -> A B | "a" C | D\nA -> "a" | "a" "b"\nB -> "b" "c" | "c"\nC -> "b" "c"\nD -> "a" "b" "c" | "d"'
FINITE_UNAMBIGUOUS = 's -> A B | "d"\nA -> "a" | "b"\nB -> "c" | "c" "c"'


# -- (a) the chain rule -----------------------------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(12))
def test_chain_rule_per_derivation_on_random_grammars(seed):
    g = random_grammar(400 + seed, token_free=seed % 2 == 1)
    p = g.price(shares=random_shares(g, seed))
    for d in p.sample(15, seed=seed):
        if len(d.tokens) > 6:
            continue
        c = chain_rule(p, d)
        assert abs(c.residual) < 1e-9 * max(1.0, c.derivation)
        assert c.derivation == pytest.approx(-math.log(prob(p, d)), rel=1e-9, abs=1e-12)
        assert c.word == pytest.approx(-math.log(word_mass(p, d.tokens)), rel=1e-9, abs=1e-12)
        assert c.parse >= -1e-12
        assert parse_surprisal(p, d) == pytest.approx(c.parse, rel=1e-9, abs=1e-12)


@pytest.mark.parametrize("seed", range(6))
def test_parse_surprisal_is_the_oracle_posterior_on_finite_parse_sets(seed):
    g = random_grammar(500 + seed)
    p = g.price(shares=random_shares(g, seed + 1))
    words = by_word(g, 7)
    for w, found in list(words.items())[:12]:
        if len(found) < 1 or 2 * len(w) - 1 > 7:
            continue
        total = sum(prob(p, d) for d in found)
        assert word_mass(p, w) == pytest.approx(total, rel=1e-9)
        for d in found:
            assert parse_surprisal(p, d) == pytest.approx(-math.log(prob(p, d) / total), rel=1e-8, abs=1e-12)
        post = [prob(p, d) / total for d in found]
        assert parse_entropy(p, w) == pytest.approx(sum(eta(x) for x in post), rel=1e-8, abs=1e-12)


@pytest.mark.parametrize("text", [FINITE_AMBIGUOUS, FINITE_UNAMBIGUOUS])
@pytest.mark.parametrize("seed", range(3))
def test_entropy_chain_rule_on_finite_languages(text, seed):
    """H(P) = H(P^y) + Σ_w P^y(w) H(P(·|w)), every term a finite sum; the bracket closes on H(P^y)."""
    g = Grammar.from_text(text)
    p = g.price(charge=scfg.UnitCharge() if seed == 0 else None, shares=random_shares(g, seed))
    words = by_word(g, 12)
    assert sum(prob(p, d) for ds in words.values() for d in ds) == pytest.approx(1.0, abs=1e-12)
    H = sum(eta(prob(p, d)) for ds in words.values() for d in ds)
    Hy = sum(eta(sum(prob(p, d) for d in ds)) for ds in words.values())
    parse = sum(sum(prob(p, d) for d in ds) * parse_entropy(p, w) for w, ds in words.items())
    assert entropy(p) == pytest.approx(H, rel=1e-10)
    assert pytest.approx(Hy + parse, rel=1e-10) == H
    s = string_entropy(p, n=0, size=12)
    assert s.lower == pytest.approx(Hy, rel=1e-10) and s.upper == pytest.approx(Hy, rel=1e-10)


# -- (b) entropy --------------------------------------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(6))
def test_string_entropy_bracket_holds_the_drawn_estimate(seed):
    g = random_grammar(600 + seed, token_free=seed % 2 == 1)
    p = g.price(shares=random_shares(g, seed))
    s = string_entropy(p, n=300, seed=seed, size=7)
    assert s.lower <= s.upper + 1e-10
    assert s.upper <= s.derivation_entropy + 1e-12  # H(P^y) ≤ H(P)
    slack = 4 * s.half_width + 1e-9  # the drawn estimate within a few half-widths of the bracket
    assert s.lower - slack <= s.estimate <= s.upper + slack
    wider = string_entropy(p, n=0, size=5)
    assert wider.lower <= s.lower + 1e-12 and wider.upper >= s.upper - 1e-12  # the bracket narrows with the size


def test_equality_exactly_on_an_unambiguous_support():
    """VII.57(b) (PricedGrammars.Book.ChapterVII.tsum_negMulLog_stringObs_eq_iff, PricedGrammars.Book.ChapterVII.tsum_negMulLog_stringObs_eq_iff_unambiguous): unambiguous — equal (every parse entropy zero); ambiguous — strictly below."""
    un = Grammar.from_text(FINITE_UNAMBIGUOUS).price(shares=random_shares(Grammar.from_text(FINITE_UNAMBIGUOUS), 3))
    assert not ambiguous_upto(un, 6).ambiguous
    s = string_entropy(un, n=100, seed=1, size=8)
    assert s.mean_parse_entropy == 0.0 and s.half_width == 0.0
    assert s.lower == pytest.approx(s.derivation_entropy, rel=1e-12)
    amb = Grammar.from_text(FINITE_AMBIGUOUS).price()
    check = ambiguous_upto(amb, 6)
    assert check.ambiguous and check.witness == ("a", "b", "c") and check.parses == 4
    t = string_entropy(amb, n=0, size=12)
    assert t.upper < t.derivation_entropy - 1e-3
    # an unambiguous grammar with an infinite language: equal, by the draws
    g = Grammar.from_text('s -> "a" s | "b"')
    p = g.price(shares={"s": [0.7, 1.3]})
    assert string_entropy(p, n=50, seed=2).estimate == pytest.approx(entropy(p), rel=1e-12)


# -- (c) divergence -------------------------------------------------------------------------------------------------


def test_witness_c_equality_with_ambiguity():
    """VII.57(c)'s witness (PricedGrammars.Book.ChapterVII.witness_postGraph_discDiv_stringObs_eq): two parses of `a`; rows (1/4, 1/4, 1/2) and (1/8, 1/8, 3/4); both posteriors (1/2, 1/2);
    KL(P^y ‖ Q^y) = KL(P ‖ Q) = ½ ln(4/3)."""
    g, p, q = W_VII_57_c.grammar(), W_VII_57_c.priced(), W_VII_57_c.second()
    assert parse_count(g, ["a"]) == 2
    assert np.allclose(p.probabilities.array[:3], W_VII_57_c.EQUAL_ROWS_S, atol=1e-15)
    assert np.allclose(q.probabilities.array[:3], W_VII_57_c.SECOND_ROWS_S, atol=1e-15)
    for law in (p, q):
        form = span_form(law, ["a"])
        parses = by_word(g, 3)[("a",)]
        assert sorted(form.posterior(d) for d in parses) == pytest.approx([0.5, 0.5], abs=1e-15)
    assert posteriors_agree(p, q, ["a"]) and posteriors_agree(p, q, ["c"])
    kl = divergence(p, q)
    assert kl == pytest.approx(W_VII_57_c.DIVERGENCE, abs=1e-12)
    s = string_divergence(p, q, n=40, seed=3, size=3)
    assert s.lower == pytest.approx(W_VII_57_c.DIVERGENCE, abs=1e-12)
    assert s.upper == pytest.approx(W_VII_57_c.DIVERGENCE, abs=1e-12)
    assert s.estimate == pytest.approx(W_VII_57_c.DIVERGENCE, abs=1e-12) and s.mean_posterior_divergence == 0.0
    mass_p = {w: word_mass(p, w) for w in (("a",), ("c",))}
    mass_q = {w: word_mass(q, w) for w in (("a",), ("c",))}
    direct = sum(mass_p[w] * math.log(mass_p[w] / mass_q[w]) for w in mass_p)
    assert direct == pytest.approx(W_VII_57_c.DIVERGENCE, abs=1e-12)


@pytest.mark.parametrize("seed", range(6))
def test_data_processing_and_the_posterior_gap(seed):
    g = Grammar.from_text(FINITE_AMBIGUOUS)
    p = g.price(shares=random_shares(g, seed))
    q = g.price(shares=random_shares(g, seed + 50))
    s = string_divergence(p, q, n=0, size=12)
    assert s.lower == pytest.approx(s.upper, rel=1e-9, abs=1e-12)  # a finite language: the bracket closes
    words = by_word(g, 12)
    direct = 0.0
    for ds in words.values():
        a, b = sum(prob(p, d) for d in ds), sum(prob(q, d) for d in ds)
        direct += a * math.log(a / b)
    assert s.upper == pytest.approx(direct, rel=1e-9, abs=1e-12)
    assert s.upper <= s.derivation_divergence + 1e-12
    agree = all(posteriors_agree(p, q, w) for w in words)
    assert not agree  # random shares move the posterior of the ambiguous word
    assert s.upper < s.derivation_divergence - 1e-9
    drawn = string_divergence(p, q, n=400, seed=seed)
    assert abs(drawn.estimate - direct) <= 4 * drawn.half_width + 1e-9


# -- (d) identification ------------------------------------------------------------------------------------------


def test_witness_d_support_one_string_law_two_laws():
    first, second = W_VII_57_d_support.first(), W_VII_57_d_support.second()
    rows1, rows2 = (np.zeros(3), np.zeros(3))
    for rows, est in ((rows1, first), (rows2, second)):
        full = np.zeros(5)
        full[est.kept] = est.priced.probabilities.array
        rows[:] = full[:3]
        assert est.priced.solved_charge["s"] == pytest.approx(W_VII_57_d_support.EXPECTED_CHARGE_S, rel=1e-14)
        assert not ambiguous_upto(est.priced, 5).ambiguous  # unambiguous on its support
        for w, mass in W_VII_57_d_support.STRING_LAW.items():
            assert word_mass(est.priced, w) == pytest.approx(mass, rel=1e-14)
    assert np.allclose(rows1, W_VII_57_d_support.FIRST_ROWS_S, atol=1e-15)
    assert np.allclose(rows2, W_VII_57_d_support.SECOND_ROWS_S, atol=1e-15)
    assert same_string_law(first, second, 6).same
    assert W_VII_57_d_support.FIRST[:3] != W_VII_57_d_support.SECOND[:3]  # they differ at the start rule
    assert ambiguous_upto(W_VII_57_d_support.grammar(), 3).ambiguous  # the grammar itself is ambiguous


@pytest.mark.parametrize("seed", range(8))
def test_witness_d_ambiguous_yet_identified(seed):
    g = W_VII_57_d.grammar()
    assert parse_count(g, list("xyz")) == 2 and ambiguous_upto(g, 4).witness == ("x", "y", "z")
    rng = np.random.default_rng(seed)
    charge = rng.uniform(0.2, 3.0, len(g.productions))
    shares = random_shares(g, seed + 7)
    p = g.price(charge=charge, shares=shares)
    xm, xym = word_mass(p, list("xm")), word_mass(p, list("xym"))
    myz, mz = word_mass(p, list("myz")), word_mass(p, list("mz"))
    rows = {"s": [1 - (xm + xym) - (myz + mz), xm + xym, myz + mz],
            "U": [xm / (xm + xym), xym / (xm + xym)], "V": [myz / (myz + mz), mz / (myz + mz)]}
    assert np.allclose(np.concatenate([rows[R] for R in g.rules]), p.probabilities.array, atol=1e-12)
    back = g.import_probabilities(rows, charge=charge)  # the chart reads the rows back into shares
    assert np.allclose(back.shares.array, p.shares.array, rtol=1e-9)
    q = g.price(charge=charge, shares=random_shares(g, seed + 99))
    assert not same_string_law(p, q, 6).same


# -- (e) finitely many parses ---------------------------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(10))
def test_parse_count_is_the_oracle_count(seed):
    g = random_grammar(700 + seed)
    words = by_word(g, 7)
    for w, found in words.items():
        if 2 * len(w) - 1 <= 7:
            assert parse_count(g, w) == len(found)
    assert parse_count(g, ["z"]) == 0


@pytest.mark.parametrize("seed", range(16))
def test_infinite_exactly_on_a_yield_neutral_cycle(seed):
    g = random_grammar(800 + seed, token_free=True)
    cyc = set(yield_neutral_cycles(g))
    seen = 0
    for d in g.price().sample(30, seed=seed):
        w = d.tokens
        if not 1 <= len(w) <= 5:
            continue
        seen += 1
        form = span_form(g.price(), w)
        cyclic_forest = any(c.cyclic for c in form.grammar.condensation)
        on_cycle = any(R in cyc for R, _, _ in form.items)  # every item is visited by some parse
        count = parse_count(g, w)
        assert (count == math.inf) == cyclic_forest == on_cycle
    assert seen


def test_witness_e_and_side_branches():
    g = W_VII_57_e.grammar()
    assert parse_count(g, ["a"]) == math.inf
    assert yield_neutral_cycles(g) == ("s",)
    assert any(c.cyclic for c in span_form(W_VII_57_e.priced(), ["a"]).grammar.condensation)
    # the posterior over the infinitely many parses is still a law with a finite entropy
    assert 0 < parse_entropy(W_VII_57_e.priced(), ["a"]) < math.inf
    nullable = Grammar.from_text('s -> s N | "a"\nN -> ε | "b"')
    assert yield_neutral_cycles(nullable) == ("s",) and parse_count(nullable, ["a"]) == math.inf
    spelled = Grammar.from_text('s -> s N | "a"\nN -> "b"')
    assert yield_neutral_cycles(spelled) == () and parse_count(spelled, ["a", "b", "b"]) == 1
    two_step = Grammar.from_text('s -> T | "a"\nT -> s E\nE -> ε')
    assert set(yield_neutral_cycles(two_step)) == {"s", "T"} and parse_count(two_step, ["a"]) == math.inf


# -- (f) what strings cannot tell -----------------------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(5))
def test_witness_f_nothing(seed):
    g = W_VII_57_f_nothing.grammar()
    rng = np.random.default_rng(seed)
    charge = rng.uniform(0.3, 4.0, 2)
    p = g.price(charge=charge, shares=random_shares(g, seed))
    q = g.price(charge=charge, shares=random_shares(g, seed + 10))
    assert parse_count(g, ["a"]) == 2 and ambiguous_upto(g, 1).witness == ("a",)
    assert word_mass(p, ["a"]) == pytest.approx(1.0, abs=1e-15)
    assert same_string_law(p, q, 3).same
    assert divergence(p, q) > 0  # distinct share vectors, distinct derivation laws
    s = string_entropy(p, n=20, seed=seed, size=1)
    assert s.upper == pytest.approx(0.0, abs=1e-12) and s.estimate == pytest.approx(0.0, abs=1e-12)
    assert s.derivation_entropy > 0


@pytest.mark.parametrize("seed", range(5))
def test_witness_f_partial(seed):
    g = W_VII_57_f_partial.grammar()
    rng = np.random.default_rng(seed)
    charge = rng.uniform(0.3, 4.0, len(g.productions))
    a1, b1 = rng.uniform(0.2, 0.8, 2)
    product = a1 * b1
    a2 = rng.uniform(product + 0.05 * (1 - product), 1.0 - 0.05 * (1 - product))  # P(s → B) another way
    b2 = product / a2
    first = g.import_probabilities({"s": [a1, 1 - a1], "B": [1 - b1, b1], "A": [1.0]}, charge=charge)
    second = g.import_probabilities({"s": [a2, 1 - a2], "B": [1 - b2, b2], "A": [1.0]}, charge=charge)
    for law in (first, second):
        rows = law.probabilities
        assert word_mass(law, ["b"]) == pytest.approx(rows["s", 0] * rows["B", 1], rel=1e-12)
        assert word_mass(law, ["b"]) == pytest.approx(product, rel=1e-9)
    assert not np.allclose(first.shares.array, second.shares.array)
    assert same_string_law(first, second, 4).same
    third = g.import_probabilities({"s": [a1, 1 - a1], "B": [1 - b1 / 2, b1 / 2], "A": [1.0]}, charge=charge)
    check = same_string_law(first, third, 4)
    assert not check.same and check.word in (("a",), ("b",))
