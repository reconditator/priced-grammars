"""G49 -- an automaton forbidding given productions at given references (VII.D10, VII.25(g)).

Guarantee G49 (quoted):

    "… An automaton forbidding given productions at given references is one: the filtered grammar is refused iff no
    derivation avoids every forbidden pair, and is otherwise admissible and safe at every share vector (VII.D10,
    VII.25)."

VII.D10's instance (the state at a node is the production applied there, or a dead state once a forbidden
production sits at a forbidden reference at or below the node; it accepts exactly the
derivations avoiding every forbidden pair) and VII.25(g). Lean:
`PricedGrammars.Book.ChapterVII.forbidChild_isConstrainRefused_iff_admissible`,
`PricedGrammars.Book.ChapterVII.constrained_admissible`, `PricedGrammars.Book.ChapterVII.constrainedGrammar_pricing_safe`.
Public entries: `PricedGrammar.constrain` (CONSTRAIN) with the shipped automaton
`structure.automaton.ForbiddenChildren(grammar, pairs)` (VII.D10's instance; Lean
`PricedGrammars.Skeleton.TreeAutomaton.forbidChild`), whose pairs are checked against the grammar.

Oracles (independent): (i) "some derivation from the start avoids every forbidden pair" by my own least fixed point
over productions (a production heads an avoiding tree iff at every reference some allowed child production heads
one); (ii) avoidance of an enumerated derivation checked node by node, against the automaton's acceptance; (iii) my
enumerator of the derivations of the source and of the constrained grammar by size: the accepted source derivations
of size `n` are as many as the constrained grammar's of size `n + 1` (the fresh root); (iv) admissibility by my
productivity and reachability closures; safety by my fixed point (`oracle.solve_fixed_point`), my pricing output and
my mean matrix's spectral radius. Every battery shape, random forbidden sets at three densities
(seeded), the step charge, the unit charge and a data charge with random costs (ratios up to 1e2), each read through
`charge.resolve`, at three random share vectors of the constrained grammar per family (log-normal spread 1 and 3).
Witnesses `W_VII_25_g`: the precedence use, a refused filter, and the unfiltered copy that stays
ambiguous (`G_𝒜` can be ambiguous: `x + x + x` has two parses).

NOT CHECKED: none of the clauses; the clause at every charge family is read at the three data
families above (no component family is priced on the constrained grammar here).
"""

from __future__ import annotations

import itertools

import numpy as np
import oracle as O
import pytest
from witnesses import W_VII_25_g

import scfg
from scfg import Derivation, InvalidArgument, Refused, charge
from scfg.structure.automaton import DEAD, ForbiddenChildren, run


# ------------------------------------------------------------------------------------------------ my oracles
def heads(g, pairs):
    """The productions heading a derivation that avoids every forbidden pair (least fixed point)."""
    live = set()
    changed = True
    while changed:
        changed = False
        for p in g.productions:
            if p.key in live:
                continue
            if all(any(c.key in live and (p.key, i, c.key) not in pairs for c in g.rule(S))
                   for i, S in enumerate(p.refs)):
                live.add(p.key)
                changed = True
    return live


def avoids(t, pairs):
    return all((u.production.key, i, c.production.key) not in pairs
               for u in t.nodes() for i, c in enumerate(u.children))


def _compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(1, total - parts + 2):
        for rest in _compositions(total - first, parts - 1):
            yield (first,) + rest


def by_size(g, nmax, cap=3000):
    """{n: derivations from the start of size n}, for n up to the first size past `cap` derivations in all."""
    by = {r: [[] for _ in range(nmax + 1)] for r in g.rules}
    start, out, total = g.rules[g.start_index], {}, 0
    for n in range(1, nmax + 1):
        for q in g.productions:
            for split in _compositions(n - 1, len(q.refs)):
                for kids in itertools.product(*(by[S][k] for S, k in zip(q.refs, split))):
                    by[q.rule][n].append(Derivation(q, tuple(kids)))
        total += len(by[start][n])
        if total > cap:
            break
        out[n] = by[start][n]
    return out


def closure(edges, seeds):
    seen, stack = set(seeds), list(seeds)
    while stack:
        for b in edges.get(stack.pop(), ()):
            if b not in seen:
                seen.add(b)
                stack.append(b)
    return seen


def admissible(G):
    """Productive (my closure) and every rule reached from the start."""
    productive = set()
    changed = True
    while changed:
        changed = False
        for p in G.productions:
            if p.rule not in productive and all(S in productive for S in p.refs):
                productive.add(p.rule)
                changed = True
    edges = {}
    for p in G.productions:
        edges.setdefault(p.rule, set()).update(p.refs)
    return productive == set(G.rules) and closure(edges, [G.rules[G.start_index]]) == set(G.rules)


def random_pairs(g, rng, density):
    triples = [(p.key, i, c.key) for p in g.productions for i, S in enumerate(p.refs) for c in g.rule(S)]
    return frozenset(t for t in triples if rng.random() < density)


def with_costs(g, rng):
    rules = {r: [] for r in g.rules}
    for q in g.productions:
        rules[q.rule].append((list(q.body), {"cost": float(O.log_uniform(rng, 1, 1e-2, 1e2)[0])}))
    return scfg.Grammar(rules, start=g.rules[g.start_index])


def check_safe(G, family, rng):
    """VII.25(g), last clause: at random share vectors of `G` the fixed point exists and the output is proper,
    strictly positive and subcritical (my fixed point, my output, my spectral radius)."""
    H, spec = (with_costs(G, rng), scfg.StepCharge()) if family == "data" else \
        (G, {"step": scfg.StepCharge(), "unit": scfg.UnitCharge()}[family])
    gamma = np.asarray(charge.resolve(spec, H).values, dtype=float)
    assert np.all(gamma > 0)
    for spread in (1.0, 3.0, 1.0):
        m = O.random_shares(H, rng, spread)
        p = H.price(charge=spec, shares=m)
        gbar = O.solve_fixed_point(H, gamma, m)
        P, _ = O.output(H, gamma, m, gbar)
        assert np.allclose(p.solved_charge.array, gbar, rtol=1e-8)
        assert np.allclose(p.probabilities.array, P, rtol=1e-8, atol=1e-15)
        assert np.all(P > 0)
        assert np.allclose(np.bincount(H.prod_rule, P), 1.0, atol=1e-12)
        assert O.rho(O.mean_matrix(H, P)) < 1.0


# ------------------------------------------------------------------------------------------------ the tests
def test_the_automaton_accepts_exactly_the_avoiding_derivations(grammar):
    """VII.D10's instance: it accepts exactly the derivations avoiding every pair."""
    rng = np.random.default_rng(1)
    derivs = [t for ts in by_size(grammar, 9, cap=1500).values() for t in ts]
    for density in (0.15, 0.4, 0.8):
        pairs = random_pairs(grammar, rng, density)
        aut = ForbiddenChildren(grammar, pairs)
        for t in derivs:
            assert aut.accepts(run(aut, t)) == avoids(t, pairs)


@pytest.mark.parametrize("seed", range(4))
def test_refused_iff_nothing_avoids_else_admissible_and_safe(grammar, seed):
    """VII.25(g): refused iff no derivation from the start avoids every forbidden pair; otherwise the constrained
    grammar is admissible and every pricing of it is safe; the accepted derivations of size `n` are as many as the
    constrained grammar's of size `n + 1`."""
    rng = np.random.default_rng([seed, len(grammar.productions)])
    density = (0.1, 0.3, 0.6, 0.9)[seed]
    pairs = random_pairs(grammar, rng, density)
    aut = ForbiddenChildren(grammar, pairs)
    some = any(p.key in heads(grammar, pairs) for p in grammar.rule(grammar.rules[grammar.start_index]))
    p = grammar.price()
    if not some:
        with pytest.raises(Refused):
            p.constrain(aut)
        return
    change = p.constrain(aut)
    G = change.priced.grammar
    assert admissible(G)
    for family in ("step", "unit", "data"):
        check_safe(G, family, rng)
    source = by_size(grammar, 7, cap=1500)
    target = by_size(G, 8, cap=20_000)
    for n, ts in source.items():
        if n + 1 in target:
            assert sum(avoids(t, pairs) for t in ts) == len(target[n + 1])


def test_witness_precedence_refused_and_ambiguous_copy():
    """W-VII.25(g): the precedence filter is admissible and safe and parses `x + x * x` once, `x * x + x` once (it
    keeps one parse of each word of three tokens where the grammar has two); the refused filters are refused (one
    of them two levels down); with
    nothing forbidden the constrained grammar keeps both parses of `x + x + x` (ambiguity is not removed)."""
    from scfg.measure import word_mass
    from scfg.parse_by_theorem import parse_count

    g, pairs = W_VII_25_g.precedence()
    change = g.price().constrain(ForbiddenChildren(g, pairs))
    G = change.priced.grammar
    assert admissible(G)
    check_safe(G, "unit", np.random.default_rng(3))
    for w in (["x", "+", "x", "*", "x"], ["x", "*", "x", "+", "x"], ["x", "+", "x", "+", "x"]):
        assert parse_count(g.price(), w) == 2
        assert parse_count(change.priced, w) == 1
        assert word_mass(change.priced, w) > 0
    h, refused_pairs = W_VII_25_g.refused()
    assert not heads(h, refused_pairs) & {p.key for p in h.rule("S")}
    with pytest.raises(Refused):
        h.price().constrain(ForbiddenChildren(h, refused_pairs))
    h, deep = W_VII_25_g.refused_deep()
    assert not heads(h, deep) & {p.key for p in h.rule("S")}
    with pytest.raises(Refused):
        h.price().constrain(ForbiddenChildren(h, deep))
    e, none = W_VII_25_g.nothing_forbidden()
    copy = e.price().constrain(ForbiddenChildren(e, none)).priced
    assert parse_count(copy, ["x", "+", "x", "+", "x"]) == 2


def test_the_shipped_automaton_reads_its_pairs_against_the_grammar():
    """VII.D10's instance as shipped: the state is the production's key, `DEAD` at a forbidden pair and above it; a
    pair naming a missing production, a position that is not a reference of the parent, or a child of another rule
    is `InvalidArgument`; a `Production` and its key name the same pair."""
    g, pairs = W_VII_25_g.precedence()
    aut = ForbiddenChildren(g, pairs)
    plus, times, x = g.rule("E")
    leaf = Derivation(x, ())
    ok = Derivation(plus, (leaf, leaf))
    assert run(aut, ok) == plus.key and aut.accepts(run(aut, ok))
    bad = Derivation(times, (ok, leaf))  # E + E at the left reference of E * E
    assert run(aut, bad) == DEAD and not aut.accepts(DEAD)
    assert run(aut, Derivation(plus, (bad, leaf))) == DEAD  # dead above a forbidden pair
    assert set(aut.states) == {p.key for p in g.productions} | {DEAD}
    assert ForbiddenChildren(g, {(times, 0, plus)}).pairs == {(times.key, 0, plus.key)}
    for wrong in ([(("E", 9), 0, ("E", 0))], [(("E", 0), 2, ("E", 0))], [(("E", 2), 0, ("E", 0))],
                  [(("E", 0), 0)], [(("E", 0), True, ("E", 0))]):
        with pytest.raises(InvalidArgument):
            ForbiddenChildren(g, wrong)
    h = scfg.Grammar.from_text('S -> A\nA -> "a" | B\nB -> "b"')
    with pytest.raises(InvalidArgument):  # B -> b is not a production of A, the rule at reference 0 of S -> A
        ForbiddenChildren(h, [(("S", 0), 0, ("B", 0))])
