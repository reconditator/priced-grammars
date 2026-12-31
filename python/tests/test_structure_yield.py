"""Conditions on the words: the yield automaton (VII.D29, VII.53; G96; `structure/yield_automaton.py`).

Oracles written here, independent of the automaton: `parses(g, w)` enumerates the derivations of a sentence
by splitting spans over the bodies (finite when every production emits a token or branches), `inside(p, w)`
the probability of a sentence by the span fixed point (any grammar: empty bodies and token-free cycles
included), and the yield read off each derivation by `Derivation.tokens`. Checked to 1e-10: P(accepted) is
P_m(w); CONSTRAIN at `Law()` is P restricted to the derivations of that yield (lifted onto the product);
the drawer's posterior over the parses; the prefix, token-window and pattern instances; the witnesses of
VII.53(d); the reachable-effect counts of VII.53(c).
"""

import itertools
import math
from collections import Counter

import numpy as np
import pytest
from structure_oracle import derivations, probability, random_shares

from scfg import Drawer, Grammar, InvalidArgument, Ref, Refused, UnitCharge
from scfg.derivation import Derivation
from scfg.structure import (
    HeightAutomaton,
    Law,
    ProductAutomaton,
    TokenAutomaton,
    YieldAutomaton,
    YieldTables,
    acceptance_probability,
)

# -- the oracles ---------------------------------------------------------------------------------------


def parses(g, w, rule=None):
    """Every derivation from `rule` (the start) whose yield is `w`; every production must emit a token or
    have two references, so each child spells a strictly shorter nonempty span."""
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

    return of(rule or g.start, 0, len(w))


def inside(p, w, rule=None):
    """P_m(w) by the inside fixed point over spans, iterated from zero (any grammar)."""
    g, w = p.grammar, tuple(w)
    n = len(w)
    P = {q.key: float(p.probabilities[q.key]) for q in g.productions}
    I = {R: np.zeros((n + 1, n + 1)) for R in g.rules}
    for _ in range(100_000):
        new = {R: np.zeros((n + 1, n + 1)) for R in g.rules}
        for q in g.productions:
            for i in range(n + 1):
                for j in range(i, n + 1):
                    new[q.rule][i, j] += P[q.key] * ways(q.body, 0, i, j, w, I)
        gap = max(np.max(np.abs(new[R] - I[R])) for R in g.rules)
        I = new
        if gap < 1e-16:
            break
    return float(I[rule or g.start][0, n])


def ways(body, k, i, j, w, I):
    if k == len(body):
        return 1.0 if i == j else 0.0
    s = body[k]
    if isinstance(s, str):
        return ways(body, k + 1, i + 1, j, w, I) if i < j and w[i] == s else 0.0
    return sum(I[s.name][i, m] * ways(body, k + 1, m, j, w, I) for m in range(i, j + 1))


def random_grammar(seed, token_free=False):
    """Up to three rules over the tokens a, b; each rule's first production one token (productive). Without
    `token_free`, every production emits a token or has two references (finite parse sets)."""
    rng = np.random.default_rng(seed)
    m = int(rng.integers(1, 4))
    names = [f"R{i}" for i in range(m)]
    rules = {}
    for R in names:
        alts = [[str(rng.choice(["a", "b"]))]]
        while len(alts) < int(rng.integers(2, 5)):
            body = [str(rng.choice(["a", "b"])) if rng.random() < 0.45 else Ref(str(rng.choice(names)))
                    for _ in range(int(rng.integers(0 if token_free else 1, 4)))]
            refs = sum(isinstance(s, Ref) for s in body)
            if not token_free and refs == len(body) and refs < 2:
                continue
            alts.append(body)
        rules[R] = alts
    return Grammar(rules, start="R0")


def a_sentence(p, seed, longest=4):
    for d in Drawer(p).draws(400, seed=seed):
        if 1 <= len(d.tokens) <= longest:
            return d.tokens
    pytest.skip("no short sentence drawn")


# -- (a), (b): the sentence instance is the string observation; CONSTRAIN is the conditional ---------


@pytest.mark.parametrize("seed", range(12))
def test_sentence_constrain_is_p_restricted_to_the_yield(seed):
    g = random_grammar(seed)
    p = g.price(shares=random_shares(g, seed))
    w = a_sentence(p, seed)
    found = parses(g, w)
    assert found and all(d.tokens == w for d in found)
    mass = sum(probability(p, d) for d in found)
    ya = YieldAutomaton(g, None, TokenAutomaton.sentence(w))
    assert all(ya.accepts(_root(ya, d)) for d in found)
    assert acceptance_probability(p, ya) == pytest.approx(mass, rel=1e-10)            # P(accepted) = P_m(w)
    assert YieldTables(p, ya).acceptance() == pytest.approx(mass, rel=1e-10)
    assert inside(p, w) == pytest.approx(mass, rel=1e-10)
    change = p.constrain(ya, shares=Law())
    q, product = change.priced, change.record.product
    lifted = [product.lift(d) for d in found]
    assert {product.forget(d) for d in lifted} == set(found)
    for d, l in zip(found, lifted):
        assert probability(q, l) == pytest.approx(probability(p, d) / mass, rel=1e-10)
    assert sum(probability(q, l) for l in lifted) == pytest.approx(1.0, rel=1e-10)     # nothing else carries mass
    drawer = Drawer(p, ya)
    assert drawer.kind == "words"
    assert drawer.law.divergence() == pytest.approx(-math.log(mass), rel=1e-9)         # the surprisal (VII.47)
    np.testing.assert_allclose(drawer._door_share_vector().array, q.shares.array, rtol=1e-12)
    for d in drawer.draws(30, seed=seed):
        assert d.tokens == w and d in set(found)
        assert drawer.density(d) == pytest.approx(1 / mass, rel=1e-9)


def _root(automaton, d):
    from scfg.structure.automaton import run
    return run(automaton, d)


@pytest.mark.parametrize("seed", range(8))
def test_p_accepted_is_the_inside_probability_with_empty_bodies_and_cycles(seed):
    g = random_grammar(100 + seed, token_free=True)
    p = g.price(shares=random_shares(g, seed))
    w = a_sentence(p, seed, longest=3)
    ya = YieldAutomaton(g, TokenAutomaton.sentence(w))
    oracle = inside(p, w)
    assert acceptance_probability(p, ya) == pytest.approx(oracle, rel=1e-10)
    assert YieldTables(p, ya).acceptance() == pytest.approx(oracle, rel=1e-10)
    assert all(d.tokens == w for d in Drawer(p, ya).draws(20, seed=seed))


def test_the_drawer_draws_the_posterior_over_the_parses():
    """S → S S | a, w = aaaa: five parses; the drawer's frequencies against the exact posterior."""
    g = Grammar.from_text('S -> S S | "a" | "b"')
    p = g.price(shares={"S": [1.2, 1.1, 0.7]})
    w = ("a",) * 4
    found = parses(g, w)
    assert len(found) == 5
    post = np.array([probability(p, d) for d in found])
    post /= post.sum()
    N = 6000
    counts = Counter(Drawer(p, YieldAutomaton(g, TokenAutomaton.sentence(w))).draws(N, seed=3))
    assert sum(counts.values()) == N and set(counts) <= set(found)
    for d, pi in zip(found, post):
        assert abs(counts[d] / N - pi) < 5 * math.sqrt(pi * (1 - pi) / N)


def test_a_sentence_outside_the_language_is_refused():
    g = Grammar.from_text('S -> "a" S | "b"')
    p = g.price()
    ya = YieldAutomaton(g, TokenAutomaton.sentence(["b", "a"]))
    with pytest.raises(Refused, match="no derivation of the grammar has an accepted yield"):
        p.constrain(ya)
    with pytest.raises(Refused):
        Drawer(p, ya)


def test_the_product_with_a_structural_automaton():
    """VII.53(b): a condition on the words and one on the structure compose by the product (VII.44)."""
    g = Grammar.from_text('S -> S S | "a"')
    p = g.price(shares={"S": [0.9, 1.1]})
    w = ("a",) * 4
    found = parses(g, w)
    both = [d for d in found if _height(d) <= 3]
    ya = YieldAutomaton(g, TokenAutomaton.sentence(w))
    product = ProductAutomaton(ya, HeightAutomaton(3))
    assert acceptance_probability(p, product) == pytest.approx(sum(probability(p, d) for d in both), rel=1e-10)
    q = p.constrain(product, shares=Law())
    lifted = [q.record.product.lift(d) for d in both]
    total = sum(probability(p, d) for d in both)
    for d, l in zip(both, lifted):
        assert probability(q.priced, l) == pytest.approx(probability(p, d) / total, rel=1e-10)
    iterated = p.constrain(ya, shares=Law()).priced.constrain(HeightAutomaton(3))   # the iterated constraint
    assert iterated.priced.grammar is not None


def _height(d):
    return 1 + max((_height(c) for c in d.children), default=0)


# -- the other instances -------------------------------------------------------------------------------


ACYCLIC = Grammar.from_text('''
    S -> A B | B A | "a" A
    A -> "a" | "b" | "a" "b"
    B -> "b" | "a" "a" | ε
''')


def _all_derivations(g, upto=6):
    return [d for n in range(1, upto + 1) for d in derivations(g, n)]


@pytest.mark.parametrize("u", [("a",), ("a", "b"), ("b", "a", "a")])
def test_prefix_instance(u):
    p = ACYCLIC.price(shares=random_shares(ACYCLIC, 5))
    every = _all_derivations(ACYCLIC)
    assert sum(probability(p, d) for d in every) == pytest.approx(1.0, rel=1e-12)
    want = sum(probability(p, d) for d in every if d.tokens[:len(u)] == u)
    ya = YieldAutomaton(ACYCLIC, TokenAutomaton.prefix(u))
    assert acceptance_probability(p, ya) == pytest.approx(want, rel=1e-10)
    assert YieldTables(p, ya).acceptance() == pytest.approx(want, rel=1e-10)
    rec = Grammar.from_text('S -> S S | "a" | "b" | ε')
    pr = rec.price(shares={"S": [0.6, 1.2, 1.2, 1.0]})
    for d in Drawer(pr, YieldAutomaton(rec, TokenAutomaton.prefix(u))).draws(40, seed=1):
        assert d.tokens[:len(u)] == u
    n = len(u)
    assert YieldAutomaton(rec, TokenAutomaton.prefix(u)).reachable_effect_count <= n * (n + 1) // 2 + 2


@pytest.mark.parametrize("a,b", [(0, 0), (1, 2), (2, 3), (3, 3)])
def test_token_window_instance(a, b):
    p = ACYCLIC.price(shares=random_shares(ACYCLIC, 6))
    every = _all_derivations(ACYCLIC)
    want = sum(probability(p, d) for d in every if a <= len(d.tokens) <= b)
    ya = YieldAutomaton(ACYCLIC, TokenAutomaton.token_window(a, b))
    if want == 0:
        with pytest.raises(Refused):
            p.constrain(ya)
        return
    assert acceptance_probability(p, ya) == pytest.approx(want, rel=1e-10)
    rec = Grammar.from_text('S -> S S | "a" | ε')
    pr = rec.price()
    yr = YieldAutomaton(rec, TokenAutomaton.token_window(a, b))
    for d in Drawer(pr, yr).draws(40, seed=2):
        assert a <= len(d.tokens) <= b
    assert yr.reachable_effect_count == b + 2                                                     # VII.53(c): b + 2
    assert YieldAutomaton(Grammar.from_text('S -> S S | "a"'), TokenAutomaton.token_window(a, b)).reachable_effect_count == b + 1


def test_pattern_instance():
    """A regular pattern: an even number of a's and the last token b (four states and a start)."""
    states = [(parity, last) for parity in (0, 1) for last in ("a", "b", "")]
    def step(k, t):
        return ((k[0] + (t == "a")) % 2, t)
    accepting = [(0, "b")]
    token_automaton = TokenAutomaton.from_dfa(states, (0, ""), step, accepting)
    def good(tokens):
        return tokens.count("a") % 2 == 0 and tokens[-1:] == ("b",)
    p = ACYCLIC.price(shares=random_shares(ACYCLIC, 7))
    every = _all_derivations(ACYCLIC)
    ya = YieldAutomaton(ACYCLIC, token_automaton)
    for d in every:
        assert ya.accepts(_root(ya, d)) == good(d.tokens) == token_automaton.accepts_word(d.tokens)
    want = sum(probability(p, d) for d in every if good(d.tokens))
    assert acceptance_probability(p, ya) == pytest.approx(want, rel=1e-10)
    rec = Grammar.from_text('S -> S S | "a" | "b"')
    for d in Drawer(rec.price(), YieldAutomaton(rec, token_automaton)).draws(40, seed=4):
        assert good(d.tokens)
    table = {((i,), t): ((i + (t == "a")) % 2,) for i in (0, 1) for t in "ab"}
    mod2 = TokenAutomaton.from_dfa([(0,), (1,)], (0,), table, [(0,)])
    assert YieldAutomaton(rec, mod2).accepts(YieldAutomaton(rec, mod2).effect(["a", "b", "a"]))
    with pytest.raises(InvalidArgument, match="no transition"):
        YieldAutomaton(Grammar.from_text('S -> "c"'), mod2)                            # no step on c


def test_bodies_override_reads_the_given_order():
    g = Grammar.from_text('S -> A B\nA -> "a"\nB -> "b"')
    ya = YieldAutomaton(g, {("S", 0): [Ref("B"), "x", Ref("A")]},
                        TokenAutomaton.from_dfa("01234", "0", lambda k, t: k, "0"))
    yb = YieldAutomaton(g, {("S", 0): [Ref("B"), Ref("A")]}, TokenAutomaton.sentence(["b", "a"]))
    d = g.price().sample(seed=1)
    assert yb.accepts(_root(yb, d))
    yd = YieldAutomaton(g, TokenAutomaton.sentence(["b", "a"]))
    assert not yd.accepts(_root(yd, d))
    with pytest.raises(InvalidArgument, match="exactly as often"):
        YieldAutomaton(g, {("S", 0): [Ref("A")]}, TokenAutomaton.sentence(["a"]))
    assert ya.reachable_effect_count >= 1


# -- (d) the witnesses ---------------------------------------------------------------------------------


def test_witness_of_vii_25_e():
    """s → ⟨T⟩ | ⟨U⟩, T → a | b, U → a, sentence a: two accepted derivations, P_m(a) = 1/2 + 1/4 at equal
    shares and the unit charge. The reachable effects are the effect of a and the dead map (the effect of b,
    which no word continues inside the sentence)."""
    g = Grammar.from_text('s -> T | U\nT -> "a" | "b"\nU -> "a"')
    p = g.price(UnitCharge())
    token_automaton = TokenAutomaton.sentence(["a"])
    ya = YieldAutomaton(g, token_automaton)
    a, b, dead = ya.effect(["a"]), ya.effect(["b"]), (2, 2, 2)
    assert a == (1, 2, 2) and b == dead
    assert set(ya.reachable_effects()) == {a, dead} and ya.reachable_effect_count == 2
    assert ya.reachable_effect_count <= 1 * 2 // 2 + 2
    found = parses(g, ("a",))
    assert len(found) == 2
    assert acceptance_probability(p, ya) == pytest.approx(3 / 4, rel=1e-12)
    law = p.constrain(ya, shares=Law()).priced
    np.testing.assert_allclose(law.probabilities.row("s#0-1"), [1 / 3, 2 / 3], rtol=1e-12)
    np.testing.assert_allclose(law.shares.row("s#0-1"), [2 / 3, 4 / 3], rtol=1e-12)


@pytest.mark.parametrize("shares", [[1.0, 1.0], [1.5, 0.5], [0.2, 1.8]])
def test_witness_token_free_cycle(shares):
    """s → ⟨s⟩ | a: infinitely many derivations of the yield a, all accepted, finite total mass (here all of it)."""
    g = Grammar.from_text('s -> s | "a"')
    p = g.price(shares={"s": shares})
    ya = YieldAutomaton(g, TokenAutomaton.sentence(["a"]))
    assert ya.reachable_effect_count == 1
    assert acceptance_probability(p, ya) == pytest.approx(1.0, rel=1e-12)
    stay = float(p.probabilities[("s", 0)])
    sizes = [d.size for d in Drawer(p, ya).draws(3000, seed=9)]
    assert np.mean(sizes) == pytest.approx(1 / (1 - stay), rel=0.1)
    e = Grammar.from_text('s -> s E | "a"\nE -> ε | "b"')
    pe = e.price()
    ye = YieldAutomaton(e, TokenAutomaton.sentence(["a"]))
    assert acceptance_probability(pe, ye) == pytest.approx(inside(pe, ("a",)), rel=1e-10)


# -- (c) size per instance -----------------------------------------------------------------------------


@pytest.mark.parametrize("seed", range(10))
def test_sentence_reachable_effects_at_most_n_n_plus_1_over_2_plus_2(seed):
    rng = np.random.default_rng(seed)
    n = int(rng.integers(1, 9))
    w = tuple(rng.choice(["a", "b"], size=n))                                         # repeats on two tokens
    g = Grammar.from_text('S -> S S | "a" | "b" | ε')
    ya = YieldAutomaton(g, TokenAutomaton.sentence(w))
    substrings = {w[i:j] for i in range(n) for j in range(i + 1, n + 1)}
    assert ya.reachable_effect_count == len(substrings) + 2                                       # the substrings, ε, dead
    assert ya.reachable_effect_count <= n * (n + 1) // 2 + 2
    assert set(ya.states) == set(ya.reachable_effects())


def kk_token_automaton(k):
    """Three tokens on k states: a a cycle, b a swap of 0 and 1, c the collapse of 1 onto 0."""
    table = {}
    for i in range(k):
        table[(i, "a")] = (i + 1) % k
        table[(i, "b")] = {0: 1, 1: 0}.get(i, i)
        table[(i, "c")] = 0 if i == 1 else i
    return TokenAutomaton.from_dfa(range(k), 0, table, [0])


@pytest.mark.parametrize("k", [2, 3, 4])
def test_the_k_to_the_k_witness(k):
    g = Grammar.from_text('S -> S S | "a" | "b" | "c"')
    ya = YieldAutomaton(g, kk_token_automaton(k))
    assert ya.reachable_effect_count == k ** k                                                    # every map K → K
    assert set(ya.reachable_effects()) == set(itertools.product(range(k), repeat=k))
    if k <= 3:  # two yields of different effect are told apart by a context
        cyc = [ya.effect(["a"] * i) for i in range(k)]
        live = ya.reachable_effects()
        for f, h in itertools.combinations(live, 2):
            assert any(ya.accepts(ya.compose(ya.compose(x, f), y)) != ya.accepts(ya.compose(ya.compose(x, h), y))
                       for x in cyc for y in cyc)


def test_the_drawer_reads_tokens_between_the_children():
    """Bodies with tokens between and around the references: the posterior over the parses of x+x+x."""
    g = Grammar.from_text('E -> E "+" E | E E | "x" | "x" "+" | "+" E')
    p = g.price(shares=random_shares(g, 11))
    w = ("x", "+", "x", "+", "x")
    found = parses(g, w)
    assert len(found) > 5
    post = np.array([probability(p, d) for d in found])
    post /= post.sum()
    N = 8000
    counts = Counter(Drawer(p, YieldAutomaton(g, TokenAutomaton.sentence(w))).draws(N, seed=12))
    assert set(counts) <= set(found)
    for d, pi in zip(found, post):
        assert abs(counts[d] / N - pi) < 5 * math.sqrt(pi * (1 - pi) / N) + 1e-12


def test_labelled_draws_carry_the_effects():
    g = Grammar.from_text('S -> S S | "a" | "b"')
    ya = YieldAutomaton(g, TokenAutomaton.sentence(["a", "b", "a"]))
    from scfg.draw import _states
    for d, labels in Drawer(g.price(), ya).draws(10, seed=5, labelled=True):
        assert tuple(labels) == _states(ya, d) and ya.accepts(labels[0])
