"""G96 — every regular condition on the words is a constraint automaton: the yield automaton.

Guarantee G96 (quoted):

    "Every regular condition on the words is a constraint automaton: the yield automaton of a token checker
    (VII.D29) evaluates a derivation to the effect of its ordered yield on the checker and accepts exactly the derivations
    whose yield the checker accepts (VII.53(a)); hence CONSTRAIN, the conditional draw law, the conditioning cost, the
    product and the windows apply verbatim to conditions on the words — one sentence (its posterior over parses, its
    surprisal `−ln P(𝐰)`), a prefix, a token-length window, a regular pattern (VII.53(b)) — with the checker's size stated
    per instance and never carried across instances (VII.53(c))."

(Chapter 13: VII.D29, VII.53(a)-(d); the product VII.44 (Chapter 8), the window VII.52(c), the draw law VII.46(c), the cost VII.47.)

Read through the public API: `scfg.TokenAutomaton` (`sentence`, `prefix`, `token_window`, `from_dfa`),
`scfg.YieldAutomaton` (`step`, `accepts`, `reachable_effects`, `reachable_effect_count`), `acceptance_probability`,
`PricedGrammar.constrain`, `scfg.Drawer` on a yield automaton (its `law`, `density`, `oracle()`), `rejection_sampler`,
`ProductAutomaton`, `Drawer.window_own_odds(..., event=)`, `scfg.surprisal`.

My oracles, from VII.D29 alone: a finite automaton on the tokens as a plain transition table; the effect of a token
word as the tuple of the token automaton's state indices it sends each state to (the representation the package
documents for its states); composition along a production's body; the state masses `P_𝒜(R, f)` over effects by the
Kleene iteration of their least fixed point, walking each body left to right (a token composes its step, a reference
the child's effect), hence my `P(accepted)` and `P_m(𝐰)`; the attained effects per rule by the same walk on sets; my
enumerator of derivations by size from every rule. Checked on the battery of `tests/grammars.py` (every shape) at random positive charges (the step charge
on random costs) and random share vectors, seeded:

  * VII.53(a): for every enumerated derivation from every rule, the yield automaton's state (by its own `step`,
    bottom-up) is my effect of `d.tokens`, and it accepts iff my token automaton accepts the yield — at a random
    three-state pattern, the sentence of a drawn derivation, a prefix and a token-length window; the reachable effects
    are mine; `P(accepted)` is mine, and for a sentence it is `P_m(𝐰)` (the mass of its parses); where no yield is
    accepted, `acceptance_probability` and CONSTRAIN refuse (the package refuses the empty event rather than pricing
    it at zero);
  * VII.53(b): CONSTRAIN is refused exactly when no yield is accepted (a sentence not in the language); otherwise the
    `Law()` constraint's forgotten derivations are the parses at the posterior's odds; the words drawer draws the
    posterior (only parses; the likeliest at their masses, 4.5 sigma), its oracle copy carries my conditional rows over
    the effects and is priced at one share vector per positive charge (VII.45(a)); the cost is `−ln P(accepted)` and
    for a sentence `scfg.surprisal`; rejection takes `e^{D}` draws; the product with a second condition on the words
    and with a structural window is the conjunction at my product's mass; the window on the node count under a
    condition on the words (VII.52(c)) draws the caller's odds on the accepted derivations of the window;
  * VII.53(c): the reachable effects number at most `n(n+1)/2 + 2` for a sentence of n tokens (repeats included), at
    most `|u|(|u|+1)/2 + 2` for a prefix u, at most `b + 2` for a token-length window, and all `|K|^|K| = 27` maps
    on `S → ⟨S⟩⟨S⟩ | a | b | c` when the tokens act on three states as a cycle, a swap and a collapse — where every
    two different effects are told apart by a context, so no bound is carried from one instance to another;
  * VII.53(d): the one-token witness of VII.25(e) (two reachable effects, the two derivations yielding `a`, `P_m(a) =
    3/4`), and `s → ⟨s⟩ | a`, infinitely many derivations of `a`, all accepted, total mass one.

"For every" is checked on random instances, not proved.
"""

from __future__ import annotations

import itertools
import math
from collections import Counter, defaultdict

import numpy as np
import oracle as O
import pytest

import scfg
from grammars import BATTERY
from scfg import Derivation, Drawer, Ref, Refused, TokenAutomaton, YieldAutomaton
from scfg.structure import HeightWindow, Law, ProductAutomaton, acceptance_probability, rejection_sampler

ids = [f.__name__ for f in BATTERY]
# seven references: the effects over seven references make the shape the one slow instance of the battery
BATTERY_PARAMS = [pytest.param(f, marks=pytest.mark.slow) if f.__name__ == "wide" else f for f in BATTERY]


# ------------------------------------------------------------------------------------------------ my oracles
def with_costs(g, costs):
    rules = {r: [] for r in g.rules}
    for q, c in zip(g.productions, costs):
        rules[q.rule].append((list(q.body), {"cost": float(c)}))
    return scfg.Grammar(rules, start=g.rules[g.start_index])


def priced(g, seed, spread=1.0):
    """The step charge on random costs (charge ratios up to 5), random shares, re-drawn until rho < 0.9."""
    rng = np.random.default_rng(seed)
    for _ in range(40):
        h = with_costs(g, rng.uniform(0.0, 4.0, len(g.productions)))
        p = h.price(shares=O.random_shares(h, rng, spread))
        if O.rho(O.mean_matrix(h, p.probabilities.array)) < 0.9:
            return p
    return g.price()


def rows(p):
    return {q.key: float(p.probabilities.array[k]) for k, q in enumerate(p.grammar.productions)}


def sig(t):
    return (t.production.key, tuple(sig(c) for c in t.children))


def prob(t, P):
    out = 1.0
    for u in t.nodes():
        out *= P[u.production.key]
    return out


def my_yield(t):
    """The ordered yield read off the bodies (VI.D15), my own walk."""
    out, kids = [], iter(t.children)
    for x in t.production.body:
        if isinstance(x, Ref):
            out.extend(my_yield(next(kids)))
        else:
            out.append(x)
    return tuple(out)


def _compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(1, total - parts + 2):
        for rest in _compositions(total - first, parts - 1):
            yield (first,) + rest


def counts(g, N):
    cnt = {r: [0] * (N + 1) for r in g.rules}
    for n in range(1, N + 1):
        for q in g.productions:
            cnt[q.rule][n] += sum(math.prod(cnt[S][k] for S, k in zip(q.refs, split))
                                  for split in _compositions(n - 1, len(q.refs)))
    return cnt


def choose_N(g, cap=3000, nmax=12):
    N = 1
    while nmax > N:
        if sum(sum(v) for v in counts(g, N + 1).values()) > cap:
            break
        N += 1
    return N


def derivations(g, N):
    by = {r: [[] for _ in range(N + 1)] for r in g.rules}
    for n in range(1, N + 1):
        for q in g.productions:
            for split in _compositions(n - 1, len(q.refs)):
                for kids in itertools.product(*(by[S][k] for S, k in zip(q.refs, split))):
                    by[q.rule][n].append(Derivation(q, tuple(kids)))
    return {r: [t for lst in by[r] for t in lst] for r in g.rules}


def tokens_of(g):
    return sorted({x for q in g.productions for x in q.body if not isinstance(x, Ref)})


def lib_state(aut, t):
    return aut.step(t.production, [lib_state(aut, c) for c in t.children])


class MyTokenAutomaton:
    """A finite automaton on the tokens (VII.D29) as a table; effects are tuples of state indices."""

    def __init__(self, states, start, delta, accepting):
        self.states = list(states)
        self.idx = {s: i for i, s in enumerate(self.states)}
        self.start, self.delta, self.accepting = start, delta, set(accepting)
        self.identity = tuple(range(len(self.states)))

    def run(self, k, word):
        for t in word:
            k = self.delta(k, t)
        return k

    def effect(self, word):
        return tuple(self.idx[self.run(s, word)] for s in self.states)

    def accepts_word(self, word):
        return self.run(self.start, word) in self.accepting

    def accepts(self, f):
        return self.states[f[self.idx[self.start]]] in self.accepting


def compose(f, g):
    """`f` then `g`."""
    return tuple(g[i] for i in f)


class MyYield:
    """My yield automaton: a walk along the body (identity, then a token's effect or a child's effect, composed)."""

    def __init__(self, ch):
        self.ch, self.unit = ch, ch.identity
        self._tok = {}

    def token(self, a, t):
        if t not in self._tok:
            self._tok[t] = self.ch.effect([t])
        return compose(a, self._tok[t])

    def ref(self, a, s):
        return compose(a, s)

    def finish(self, p, a):
        return a

    def accepts(self, s):
        return self.ch.accepts(s)


class MyHeight:
    def __init__(self, lo, hi):
        self.lo, self.hi, self.unit = lo, hi, 0

    def token(self, a, t):
        return a

    def ref(self, a, s):
        return "saturated" if "saturated" in (a, s) else max(a, s)

    def finish(self, p, a):
        return "saturated" if a == "saturated" or a + 1 > self.hi else a + 1

    def accepts(self, s):
        return s != "saturated" and self.lo <= s <= self.hi


class MyPair:
    def __init__(self, A, B):
        self.A, self.B, self.unit = A, B, (A.unit, B.unit)

    def token(self, a, t):
        return (self.A.token(a[0], t), self.B.token(a[1], t))

    def ref(self, a, s):
        return (self.A.ref(a[0], s[0]), self.B.ref(a[1], s[1]))

    def finish(self, p, a):
        return (self.A.finish(p, a[0]), self.B.finish(p, a[1]))

    def accepts(self, s):
        return self.A.accepts(s[0]) and self.B.accepts(s[1])


def my_state(spec, t):
    a, kids = spec.unit, iter(t.children)
    for x in t.production.body:
        a = spec.ref(a, my_state(spec, next(kids))) if isinstance(x, Ref) else spec.token(a, x)
    return spec.finish(t.production, a)


def state_masses(g, P, spec, tol=1e-15, iters=20000):
    """P_𝒜(R, f) by Kleene iteration from zero, walking each body left to right."""
    mass = {r: {} for r in g.rules}
    for _ in range(iters):
        new = {r: defaultdict(float) for r in g.rules}
        for q in g.productions:
            dist = {spec.unit: 1.0}
            for x in q.body:
                nd = defaultdict(float)
                if isinstance(x, Ref):
                    for a, u in dist.items():
                        for s, v in mass[x.name].items():
                            nd[spec.ref(a, s)] += u * v
                else:
                    for a, u in dist.items():
                        nd[spec.token(a, x)] += u
                dist = nd
            for a, u in dist.items():
                new[q.rule][spec.finish(q, a)] += P[q.key] * u
        diff = max((abs(new[r].get(s, 0.0) - mass[r].get(s, 0.0)) for r in g.rules for s in set(new[r]) | set(mass[r])),
                   default=0.0)
        mass = {r: dict(v) for r, v in new.items()}
        if diff < tol:
            return mass
    raise AssertionError("my state masses did not converge")


def attained(g, spec):
    """Per rule, the states of its derivations (the effects of their yields): the least fixed point on sets."""
    att = {r: set() for r in g.rules}
    changed = True
    while changed:
        changed = False
        for q in g.productions:
            cur = {spec.unit}
            for x in q.body:
                cur = ({spec.ref(a, s) for a in cur for s in att[x.name]} if isinstance(x, Ref)
                       else {spec.token(a, x) for a in cur})
            new = {spec.finish(q, a) for a in cur} - att[q.rule]
            if new:
                att[q.rule] |= new
                changed = True
    return att


def accepted_mass(g, mass, spec):
    return sum(u for s, u in mass[g.rules[g.start_index]].items() if spec.accepts(s))


def my_sentence(w):
    n = len(w)
    states = list(range(n + 1)) + ["dead"]
    return MyTokenAutomaton(states, 0, lambda k, t: k + 1 if k != "dead" and k < n and w[k] == t else "dead", [n])


def my_prefix(u):
    n = len(u)
    states = list(range(n + 1)) + ["dead"]

    def step(k, t):
        if k == n:
            return n
        return k + 1 if k != "dead" and u[k] == t else "dead"

    return MyTokenAutomaton(states, 0, step, [n])


def my_token_window(a, b):
    return MyTokenAutomaton(list(range(b + 2)), 0, lambda k, t: min(k + 1, b + 1), range(a, b + 1))


def my_random_pattern(alphabet, rng, K=3):
    states = [f"k{i}" for i in range(K)]
    table = {(s, t): states[rng.integers(K)] for s in states for t in alphabet}
    acc = [s for s in states if rng.random() < 0.5] or [states[0]]
    return MyTokenAutomaton(states, states[0], lambda k, t: table[(k, t)], acc), table, acc


def a_sentence(g, ds):
    """The yield of an enumerated derivation of size 3..7 from the start (the shortest such), as a sentence."""
    s = g.rules[g.start_index]
    cands = sorted((t for t in ds[s] if 3 <= t.size <= 7), key=lambda t: (t.size, len(t.tokens)))
    return list(cands[0].tokens) if cands else list(ds[s][0].tokens)


def instances(g, ds, seed):
    """(name, my token automaton, the library's) for the four instances of VII.D29."""
    alphabet = tokens_of(g)
    rng = np.random.default_rng(seed)
    ch, table, acc = my_random_pattern(alphabet, rng)
    w = a_sentence(g, ds)
    u = w[:2]
    return [("pattern", ch, TokenAutomaton.from_dfa(ch.states, ch.start, table, acc)),
            ("sentence", my_sentence(w), TokenAutomaton.sentence(w)),
            ("prefix", my_prefix(u), TokenAutomaton.prefix(u)),
            ("window", my_token_window(1, 3), TokenAutomaton.token_window(1, 3))]


def check_door(drawer, g, P, spec, mass, seed=0):
    """VII.45(a), VII.46(c) on the oracle copy: my conditional rows over the effects, proper / positive / subcritical,
    and one share vector per positive charge."""
    pr, product = drawer.oracle()
    G = pr.grammar
    Pq = pr.probabilities.array
    assert np.all(Pq > 0)
    assert np.allclose(np.bincount(G.prod_rule, Pq, minlength=len(G.n)), 1.0, atol=1e-10)
    assert O.rho(O.mean_matrix(G, Pq)) < 1.0
    s = g.rules[g.start_index]
    pa = accepted_mass(g, mass, spec)
    for k, q in enumerate(G.productions):
        o = product.origin[q.key]
        if o is None:
            st = product.start_state[q.key]
            want = mass[s][tuple(st)] / pa
        else:
            src = g.productions[o]
            R, st = product.rule_state[q.rule]
            want = P[src.key] * math.prod(mass[product.rule_state[c][0]][tuple(product.rule_state[c][1])]
                                          for c in q.refs) / mass[R][tuple(st)]
        assert Pq[k] == pytest.approx(want, rel=1e-7, abs=1e-13), q.key
    m = O.read_off(G, pr.charge.array, Pq)
    assert O.rel(pr.shares.array, m) < 1e-7
    rng = np.random.default_rng(seed)
    gam2 = O.random_charge(G, rng, 0.2, 5.0)
    m2 = O.read_off(G, gam2, Pq)
    P2, _ = O.output(G, gam2, m2, O.solve_fixed_point(G, gam2, m2))
    assert O.rel(P2, Pq) < 1e-7


# ------------------------------------------------------------------------------------------- VII.53(a)
@pytest.mark.parametrize("make", BATTERY_PARAMS, ids=ids)
def test_yield_automaton_evaluates_to_the_effect_of_the_yield(make):
    """VII.53(a): from every rule, every enumerated derivation's state is the effect of its yield on the token
    automaton (my effect of `d.tokens`, which is my own walk of the bodies); accepted iff the token automaton accepts
    the yield; the reachable effects are mine; `P(accepted)` is my least fixed point (for a sentence, `P_m(𝐰)`, the
    mass of its parses)."""
    p = priced(make(), 31)
    g = p.grammar
    P = rows(p)
    N = choose_N(g, cap=2500, nmax=9)
    ds = derivations(g, N)
    for name, ch, ta in instances(g, ds, 32):
        ya = YieldAutomaton(g, None, ta)
        spec = MyYield(ch)
        for r in g.rules:
            for t in ds[r]:
                assert t.tokens == my_yield(t)
                st = lib_state(ya, t)
                assert tuple(st) == ch.effect(t.tokens), (name, r, t.tokens)
                assert tuple(st) == my_state(spec, t)
                assert ya.accepts(st) == ch.accepts_word(t.tokens)
        att = attained(g, spec)
        mine = set().union(*att.values())
        assert {tuple(e) for e in ya.reachable_effects()} == mine, name
        assert ya.reachable_effect_count == len(mine)
        mass = state_masses(g, P, spec)
        pa = accepted_mass(g, mass, spec)
        if pa == 0.0:                                # no yield accepted: the event is refused, not priced at zero
            with pytest.raises(Refused):
                acceptance_probability(p, ya)
            with pytest.raises(Refused):
                p.constrain(ya)
            continue
        # read off the state masses, so also where the product is past its stated room (`wide`: 7 references, 8 effects)
        assert acceptance_probability(p, ya) == pytest.approx(pa, rel=1e-8, abs=1e-15), name
        assert Drawer(p, ya).law.acceptance_probability() == pytest.approx(pa, rel=1e-8, abs=1e-15), name
        assert p.acceptance_probability(ya) == pytest.approx(pa, rel=1e-8, abs=1e-15), name
        if name == "sentence":                       # P_m(𝐰): the enumerated parses carry at most its mass
            w = tuple(a_sentence(g, ds))
            parses = sum(prob(t, P) for t in ds[g.rules[g.start_index]] if t.tokens == w)
            assert 0 < parses <= pa * (1 + 1e-9)


# ------------------------------------------------------------------------------------------- VII.53(b)
@pytest.mark.parametrize("make", BATTERY, ids=ids)
def test_constrain_on_a_sentence_is_the_posterior_over_its_parses(make):
    """VII.53(b) at one sentence: CONSTRAIN by the sentence's yield automaton at `Law()` forgets onto the parses (all
    the enumerated ones, nothing else) at the posterior's odds `P(τ)/P_m(𝐰)`; its cost and the surprisal are
    `−ln P_m(𝐰)`; the words drawer's mass is the posterior (density `1/P_m(𝐰)` on every parse, `-inf` elsewhere), and
    its oracle copy is my conditional rows priced at one share vector per positive charge."""
    p = priced(make(), 33)
    g = p.grammar
    P = rows(p)
    N = choose_N(g, cap=2500, nmax=9)
    ds = derivations(g, N)
    s = g.rules[g.start_index]
    w = a_sentence(g, ds)
    ch = my_sentence(w)
    spec = MyYield(ch)
    ya = YieldAutomaton(g, None, TokenAutomaton.sentence(w))
    mass = state_masses(g, P, spec)
    pw = accepted_mass(g, mass, spec)
    assert pw > 0
    d = Drawer(p, ya)
    assert d.law.divergence() == pytest.approx(-math.log(pw), rel=1e-8, abs=1e-12)
    assert scfg.surprisal(p, w) == pytest.approx(-math.log(pw), rel=1e-8, abs=1e-12)
    for t in ds[s]:
        ld = d.log_density(t)
        if tuple(t.tokens) == tuple(w):
            assert ld == pytest.approx(-math.log(pw), abs=1e-8)
        else:
            assert ld == -math.inf
    check_door(d, g, P, spec, mass)
    # CONSTRAIN at Law(): the constrained grammar's derivations, forgotten, are the parses at the posterior's odds
    c = p.constrain(ya, shares=Law())
    gc = c.priced.grammar
    corr = dict(c.correspondence)
    Pc = rows(c.priced)

    def back(t):
        o = corr[t.production.key]
        return (o[0], tuple(back(x) for x in t.children))

    parses = {sig(t): prob(t, P) / pw for t in ds[s] if tuple(t.tokens) == tuple(w)}
    images = {}
    for t in derivations(gc, N + 1)[gc.rules[gc.start_index]]:
        assert len(t.children) == 1 and corr[t.production.key] == ()
        images[back(t.children[0])] = prob(t, Pc)
    assert set(parses) <= set(images)
    for k, v in images.items():
        if k in parses:
            assert v == pytest.approx(parses[k], rel=1e-7)


SLOW_DRAWN = ("expression", "parallel", "tangled")    # the words drawer on these takes 15-35 s each


@pytest.mark.parametrize("make", [pytest.param(f, marks=pytest.mark.slow) if f.__name__ in SLOW_DRAWN
                                  else f for f in BATTERY
                                  if f.__name__ in ("acyclic", "branching", "mutual", "chain", "expression", "parallel",
                                                    "tangled")],
                         ids=lambda f: f.__name__)
def test_the_posterior_and_the_conditional_laws_are_drawn_exactly(make):
    """VII.53(b): the words drawer draws only accepted yields, the likeliest derivations at their conditional masses
    (4.5 sigma) — the sentence (its posterior), a prefix, a token-length window and a random pattern."""
    p = priced(make(), 34)
    g = p.grammar
    P = rows(p)
    N = choose_N(g, cap=2500, nmax=9)
    ds = derivations(g, N)
    s = g.rules[g.start_index]
    for name, ch, ta in instances(g, ds, 35):
        spec = MyYield(ch)
        pa = accepted_mass(g, state_masses(g, P, spec), spec)
        if pa < 1e-3:
            continue
        d = Drawer(p, YieldAutomaton(g, None, ta))
        draws = d.draws(1500, seed=36)
        assert all(ch.accepts_word(t.tokens) for t in draws), name
        exact = {sig(t): prob(t, P) / pa for t in ds[s] if ch.accepts_word(t.tokens)}
        c = Counter(sig(t) for t in draws)
        for k in sorted(exact, key=exact.get, reverse=True)[:6]:
            q = exact[k]
            assert abs(c[k] / len(draws) - q) <= 4.5 * math.sqrt(q * (1 - q) / len(draws)) + 1 / len(draws), name


def test_refused_exactly_when_no_yield_is_accepted():
    """VII.53(b): a sentence the grammar cannot spell is refused by CONSTRAIN, the words drawer and the surprisal; one
    it can spell is not."""
    p = priced(scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"'), 37)
    for w in (["x", "+"], ["+", "x"], ["x", "x"], ["x", "+", "+", "x"]):
        ya = YieldAutomaton(p.grammar, None, TokenAutomaton.sentence(w))
        with pytest.raises(Refused):
            p.constrain(ya)
        with pytest.raises(Refused):
            Drawer(p, ya)
        with pytest.raises(Refused):
            scfg.surprisal(p, w)
    for w in (["x"], ["x", "*", "x"]):
        ya = YieldAutomaton(p.grammar, None, TokenAutomaton.sentence(w))
        assert p.constrain(ya).priced is not None
    # a pattern no yield meets: "the last token is +" on a grammar whose yields all end with x
    ch = MyTokenAutomaton(["n", "p"], "n", lambda k, t: "p" if t == "+" else "n", ["p"])
    ta = TokenAutomaton.from_dfa(["n", "p"], "n", {(k, t): ch.delta(k, t) for k in ch.states for t in ("x", "+", "*")},
                                 ["p"])
    with pytest.raises(Refused):
        p.constrain(YieldAutomaton(p.grammar, None, ta))


def test_rejection_costs_the_exponential_of_the_surprisal():
    """VII.53(b), VII.47(b): base draws to the first parse of 𝐰 average `1/P_m(𝐰) = e^{D}`."""
    p = priced(scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"'), 38)
    w = ["x", "+", "x"]
    ya = YieldAutomaton(p.grammar, None, TokenAutomaton.sentence(w))
    D = Drawer(p, ya).law.divergence()
    pw = math.exp(-D)
    draw = rejection_sampler(p, ya, seed=39)
    n = 3000
    res = [draw() for _ in range(n)]
    assert all(r.derivation.tokens == tuple(w) for r in res)
    k = np.array([r.draws for r in res], dtype=float)
    assert abs(k.mean() - math.exp(D)) < 5 * math.sqrt((1 - pw) / pw**2 / n)


@pytest.mark.parametrize("make", [f for f in BATTERY if f.__name__ in ("acyclic", "branching", "mutual", "chain",
                                                                         "costs", "expression", "tangled")],
                         ids=lambda f: f.__name__)
def test_conditions_on_the_words_compose_by_the_product(make):
    """VII.53(b), VII.44: a prefix × a token-length window (two conditions on the words) and a sentence × a height
    window (words × structure): the product accepts exactly the conjunction, at my product's mass."""
    p = priced(make(), 40)
    g = p.grammar
    P = rows(p)
    N = choose_N(g, cap=2500, nmax=9)
    ds = derivations(g, N)
    s = g.rules[g.start_index]
    w = a_sentence(g, ds)
    pairs = [(MyPair(MyYield(my_prefix(w[:1])), MyYield(my_token_window(1, 4))),
              ProductAutomaton(YieldAutomaton(g, None, TokenAutomaton.prefix(w[:1])),
                               YieldAutomaton(g, None, TokenAutomaton.token_window(1, 4)))),
             (MyPair(MyYield(my_sentence(w)), MyHeight(1, 4)),
              ProductAutomaton(YieldAutomaton(g, None, TokenAutomaton.sentence(w)), HeightWindow(1, 4)))]
    for spec, aut in pairs:
        for t in ds[s]:
            assert aut.accepts(lib_state(aut, t)) == spec.accepts(my_state(spec, t))
        pa = accepted_mass(g, state_masses(g, P, spec), spec)
        if pa == 0.0:
            with pytest.raises(Refused):
                p.constrain(aut)
            continue
        assert acceptance_probability(p, aut) == pytest.approx(pa, rel=1e-8, abs=1e-15)
        d = Drawer(p, aut)
        assert d.law.divergence() == pytest.approx(-math.log(pa), rel=1e-8, abs=1e-12)


def test_a_window_on_the_node_count_under_a_condition_on_the_words():
    """VII.53(b) with VII.52(c) at the yield automaton: the caller's own odds on the accepted derivations of node size
    in [a, b] — here the yield starts "x +" and the size is 3..9 on the expression grammar (draws at the exact odds)."""
    g = scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"')
    table = {"E": [0.25, 0.25, 0.5]}
    P = {("E", 0): 0.25, ("E", 1): 0.25, ("E", 2): 0.5}
    ya = YieldAutomaton(g, None, TokenAutomaton.prefix(["x", "+"]))
    ch = my_prefix(["x", "+"])
    ds = derivations(g, 9)["E"]
    keep = [t for t in ds if 3 <= t.size <= 9 and ch.accepts_word(t.tokens)]
    Z = sum(prob(t, P) for t in keep)
    exact = {sig(t): prob(t, P) / Z for t in keep}
    d = Drawer.window_own_odds(g, table, 3, 9, event=ya)
    draws = d.draws(3000, seed=41)
    assert all(3 <= t.size <= 9 and ch.accepts_word(t.tokens) for t in draws)
    c = Counter(sig(t) for t in draws)
    for k in sorted(exact, key=exact.get, reverse=True)[:6]:
        q = exact[k]
        assert abs(c[k] / 3000 - q) <= 4.5 * math.sqrt(q * (1 - q) / 3000) + 1 / 3000


# ------------------------------------------------------------------------------------------- VII.53(c)
@pytest.mark.parametrize("text", ['S -> S S | "a"', 'S -> S S S | "a" | "b"', 'E -> E "+" E | E "*" E | "x"',
                                  'S -> "(" S ")" | "x"'])
def test_reachable_effects_per_instance(text):
    """VII.53(c): at most `n(n+1)/2 + 2` effects for a sentence of n tokens whatever its repeats, at most
    `|u|(|u|+1)/2 + 2` for a prefix u, at most `b + 2` for a token-length window [a, b]; each the count of my
    attained effects."""
    g = scfg.Grammar.from_text(text)
    alphabet = tokens_of(g)
    cases = []
    for n in range(1, 7):
        for w in (alphabet[:1] * n, (alphabet * n)[:n]):
            cases.append((TokenAutomaton.sentence(w), my_sentence(w), n * (n + 1) // 2 + 2))
    for m in range(4):
        u = (alphabet * 4)[:m]
        cases.append((TokenAutomaton.prefix(u), my_prefix(u), m * (m + 1) // 2 + 2))
    for a, b in ((0, 0), (1, 3), (2, 6)):
        cases.append((TokenAutomaton.token_window(a, b), my_token_window(a, b), b + 2))
    for ta, ch, bound in cases:
        ya = YieldAutomaton(g, None, ta)
        mine = set().union(*attained(g, MyYield(ch)).values())
        assert ya.reachable_effect_count == len(mine)
        assert ya.reachable_effect_count <= bound


def test_a_token_automaton_that_needs_every_map():
    """VII.53(c): three tokens acting on K = {0, 1, 2} as a cycle, a swap and a collapse generate every map K → K; on
    `S → ⟨S⟩⟨S⟩ | a | b | c` all 27 = |K|^|K| are reachable effects, and every two of them are told apart by a context
    (left and right words), so the yield automaton needs them all."""
    g = scfg.Grammar.from_text('S -> S S | "a" | "b" | "c"')
    act = {"a": {0: 1, 1: 2, 2: 0}, "b": {0: 1, 1: 0, 2: 2}, "c": {0: 0, 1: 0, 2: 2}}
    ch = MyTokenAutomaton([0, 1, 2], 0, lambda k, t: act[t][k], [0])
    ta = TokenAutomaton.from_dfa([0, 1, 2], 0, {(k, t): act[t][k] for k in range(3) for t in act}, [0])
    ya = YieldAutomaton(g, None, ta)
    mine = set().union(*attained(g, MyYield(ch)).values())
    assert len(mine) == 27 == ya.reachable_effect_count
    assert {tuple(e) for e in ya.reachable_effects()} == mine
    contexts = mine | {ch.identity}
    for f, h in itertools.combinations(sorted(mine), 2):
        assert any(ch.accepts(compose(compose(l, f), r)) != ch.accepts(compose(compose(l, h), r))
                   for l in contexts for r in contexts), (f, h)


# ------------------------------------------------------------------------------------------- VII.53(d)
def test_one_token_witness_of_vii25e():
    """VII.53(d): `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` at 𝐰 = a: two reachable effects (the effect of `a` and the dead
    map), exactly the two derivations yielding `a` accepted, `P_m(a) = 1/2 + 1/4` at equal shares and the unit
    charge."""
    g = scfg.Grammar.from_text('s -> T | U\nT -> "a" | "b"\nU -> "a"')
    p = g.price(charge=scfg.UnitCharge())
    ya = YieldAutomaton(g, None, TokenAutomaton.sentence(["a"]))
    assert ya.reachable_effect_count == 2
    ch = my_sentence(["a"])
    assert {tuple(e) for e in ya.reachable_effects()} == {ch.effect(["a"]), ch.effect(["b"])}
    ds = derivations(g, 3)["s"]
    acc = [t for t in ds if ya.accepts(lib_state(ya, t))]
    assert len(ds) == 3 and len(acc) == 2 and all(t.tokens == ("a",) for t in acc)
    assert acceptance_probability(p, ya) == pytest.approx(3 / 4, rel=1e-12)
    assert scfg.surprisal(p, ["a"]) == pytest.approx(-math.log(3 / 4), rel=1e-10)


def test_a_cycle_that_adds_no_token():
    """VII.53(d): `s → ⟨s⟩ | a` has infinitely many derivations of the yield `a`, all accepted, with total mass one
    under every subcritical pricing (P_m(a) = 1); CONSTRAIN is not refused."""
    g = scfg.Grammar.from_text('s -> s | "a"')
    ds = derivations(g, 30)["s"]
    assert len(ds) == 30 and all(t.tokens == ("a",) for t in ds)
    ya = YieldAutomaton(g, None, TokenAutomaton.sentence(["a"]))
    assert all(ya.accepts(lib_state(ya, t)) for t in ds)
    for seed in range(3):
        p = priced(g, 42 + seed)
        ya = YieldAutomaton(p.grammar, None, TokenAutomaton.sentence(["a"]))
        assert acceptance_probability(p, ya) == pytest.approx(1.0, abs=1e-10)
        assert Drawer(p, ya).law.divergence() == pytest.approx(0.0, abs=1e-10)
        assert p.constrain(ya, shares=Law()).priced is not None
