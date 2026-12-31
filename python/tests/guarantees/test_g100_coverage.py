"""G100 -- production coverage: avoiding a set of productions, using one, and the time to use them all (II.50).

Guarantee G100 (quoted):

    "Production coverage: the mass of derivations that avoid a set of productions is the least solution of the
    finishing system read off the output with their terms left out, below one wherever one of them is reachable, so
    every production reachable from the draw's rule is used with positive probability; the expected number of
    independent draws until every production of a finite set the draw's rule reaches is used is the
    inclusion–exclusion sum over its nonempty subsets of `1/(1 − the avoidance mass)`, finite; a measurement, nothing
    installed (II.50)."

II.50(a): the mass under the law of the derivations from `s` that use no production of a finite set `A` is the least
solution at `s` of the finishing system with `A`'s terms left out (unrenormalised), below one at every rule from which
some production of `A` is reachable; the chance a draw uses `p` is one minus the solve at `A = {p}`, positive for every
production `s` reaches. II.50(b): under independent draws the expected number of draws until every production of `A`
is used is `Σ_{∅≠B⊆A} (−1)^{|B|+1}/(1 − q(B))`, finite when every production of `A` is reachable, `1/(1 − q({p}))` for
one. II.50(c): measurements of the law; nothing installed. Lean: the theorems of II.50(a) (mass, least, lt_one, uses, pos),
II.50(b) (the inclusion–exclusion, one production).

Oracles (independent of the library): my own listing of every derivation to a size cap (`spine_oracle`), where each
avoidance mass is a sub-mass of one, so `0 ≤ formula − listed ≤ 1 − listed total`; my own Kleene iteration of the masked
system from zero (the least solution) and a check that the library's value is a fixed point; seeded Monte Carlo of the
covering time (5 standard errors); the closed form `1/x` of one linear rule. Checked on every battery shape at random
charges and share vectors (seeded), every production as `{p}` and random sets of up to four productions, every start;
and at a cut pricing (the cut law's rows, II.D13(i)). NOT checked: a closed share vector (zero shares).
"""

import itertools
import math

import moracle as X
import numpy as np
import pytest
import spine_oracle as B

import scfg
from scfg import measure

SEEDS = range(2)
SMALL = ["acyclic", "right_linear", "middle_linear", "branching", "mutual_linear", "unit_chain"]


def small_grammars():
    import grammars as G
    return [getattr(G, n) for n in SMALL]


def masked_kleene(g, P, avoided, steps=20000):
    """My own least solution of q(R) = Σ_{p∈R, p∉A} P(p|R) Π_S q(S)^{c_p(S)}, iterated from zero."""
    kids = [[g.rule_positions[s] for s in p.refs] for p in g.productions]
    q = np.zeros(len(g.rules))
    for _ in range(steps):
        new = np.zeros(len(g.rules))
        for pos in range(len(g.productions)):
            if pos not in avoided:
                new[g.prod_rule[pos]] += P[pos] * np.prod([q[S] for S in kids[pos]])
        if np.max(np.abs(new - q)) < 1e-16:
            return new
        q = new
    return q


def keys(g, positions):
    return [g.productions[i].key for i in positions]


@pytest.mark.parametrize("seed", SEEDS)
def test_avoidance_mass_is_the_least_solution_of_the_masked_system(grammar, seed):
    """II.50(a), least: the library's masses are a fixed point of the masked system and equal my Kleene limit from
    zero; below one at every rule that reaches A, one at a rule that does not (no A-production reachable)."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    rng = np.random.default_rng(seed)
    sets = [(i,) for i in range(len(g.productions))]
    sets += [tuple(sorted(rng.choice(len(g.productions), size=min(3, len(g.productions)), replace=False)))
             for _ in range(3)]
    for A in sets:
        lib = measure.avoidance_masses(p, keys(g, A)).array
        mine = masked_kleene(g, I.P, set(A))
        assert np.allclose(lib, mine, rtol=1e-8, atol=1e-11)
        kids = [[g.rule_positions[s] for s in q.refs] for q in g.productions]
        step = np.zeros(len(g.rules))
        for pos in range(len(g.productions)):
            if pos not in A:
                step[g.prod_rule[pos]] += I.P[pos] * np.prod([lib[S] for S in kids[pos]])
        assert np.allclose(step, lib, rtol=1e-9, atol=1e-12)
        for R, name in enumerate(g.rules):
            reaches = any(g.rule_index(g.productions[i].rule) in _reached(g, R) for i in A)
            if reaches:
                assert lib[R] < 1.0
            else:
                assert lib[R] == pytest.approx(1.0, abs=1e-12)
            assert measure.avoidance_mass(p, keys(g, A), name) == pytest.approx(lib[R], rel=1e-12, abs=1e-15)


def _reached(g, R):
    seen, stack = {R}, [R]
    while stack:
        T = stack.pop()
        for q in g.productions:
            if g.rule_index(q.rule) == T:
                for S in q.refs:
                    j = g.rule_index(S)
                    if j not in seen:
                        seen.add(j)
                        stack.append(j)
    return seen


@pytest.mark.parametrize("seed", SEEDS)
def test_every_production_is_used_with_positive_chance_from_the_start(grammar, seed):
    """II.50(a), uses and pos: 1 − q({p})(s) is the use probability, positive for every production at the start of an
    admissible grammar; and the use probability at a rule not reaching p is zero."""
    g = grammar
    I = X.make(g, seed)
    p = I.priced()
    for q in g.productions:
        u = measure.use_probability(p, q.key)
        assert u == pytest.approx(1 - measure.avoidance_mass(p, q.key), abs=1e-14)
        assert u > 0
        for R, name in enumerate(g.rules):
            if g.rule_index(q.rule) not in _reached(g, R):
                assert measure.use_probability(p, q.key, name) == 0.0


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
@pytest.mark.parametrize("seed", SEEDS)
def test_avoidance_mass_by_brute_force_over_derivations(make, seed):
    """II.50(a), mass: Σ over the derivations from s using no production of A of P(τ) equals q_A(s), within the mass
    the listing misses."""
    g = make()
    I = X.make(g, seed)
    p = I.priced()
    s = g.start_index
    listed = B.listing(g, I.P, s, 16 if len(g.rules) < 3 else 10)
    missing = 1 - sum(prob for _, prob, _ in listed)
    assert missing + 1e-12 >= 0 and missing < 0.2
    used = [(d, prob, B.uses(d)) for d, prob, _ in listed]
    n = len(g.productions)
    for k in (1, 2):
        for A in itertools.combinations(range(n), k):
            listed_mass = sum(prob for _, prob, u in used if not (u & set(A)))
            formula = measure.avoidance_mass(p, keys(g, A))
            assert formula - missing - 1e-12 <= listed_mass <= formula + 1e-12


def test_one_linear_rule_closed_forms():
    """II.50(b) on S → a S | b with stay output x: q({stay}) = 1 − x, q({exit}) = 0, covering both takes
    1/x + 1/1 − 1/1 = 1/x draws, and one production 1/(1 − q)."""
    g = scfg.Grammar.from_text('S -> "a" S | "b"')
    p = g.import_probabilities({"S": [0.3, 0.7]})
    assert measure.avoidance_mass(p, ("S", 0)) == pytest.approx(0.7, abs=1e-14)
    assert measure.avoidance_mass(p, ("S", 1)) == 0.0
    assert measure.covering_time(p, [("S", 0), ("S", 1)]) == pytest.approx(1 / 0.3, rel=1e-12)
    assert measure.covering_time(p, ("S", 0)) == pytest.approx(1 / 0.3, rel=1e-12)
    assert measure.covering_time(p, ("S", 1)) == pytest.approx(1.0, abs=1e-14)
    assert measure.covering_time(p, []) == 0.0


@pytest.mark.parametrize("make", small_grammars(), ids=SMALL)
def test_covering_time_by_monte_carlo(make):
    """II.50(b): the inclusion–exclusion against seeded Monte Carlo (5 standard errors) of the number of draws until
    every production of A has been used, for A = every production (up to four) and A = {one production}."""
    g = make()
    I = X.make(g, 0)
    p = I.priced()
    rng = np.random.default_rng(3)
    A = list(range(min(4, len(g.productions))))
    for target in (A, [A[-1]]):
        formula = measure.covering_time(p, keys(g, target))
        if len(target) == 1:
            assert formula == pytest.approx(1 / measure.use_probability(p, keys(g, target)[0]), rel=1e-12)
        times = []
        for _ in range(1500):
            missing, k = set(target), 0
            while missing:
                d = p.sample(seed=rng)
                k += 1
                missing -= {g.production_positions[u.production.key] for u in d.nodes()}
            times.append(k)
        times = np.array(times, dtype=float)
        assert abs(times.mean() - formula) <= 5 * times.std(ddof=1) / math.sqrt(len(times)) + 1e-9


def test_covering_time_is_infinite_when_a_production_is_unreachable():
    """II.50(b): a production `s` cannot reach is never used: from T in the chain grammar, S's productions."""
    import grammars as G
    p = G.chain().price()
    assert measure.covering_time(p, [("S", 0), ("D", 1)], "T") == math.inf
    assert measure.use_probability(p, ("S", 1), "T") == 0.0
    assert math.isfinite(measure.covering_time(p, [("D", 0), ("D", 1)], "T"))


def test_coverage_reads_a_cut_law():
    """Standing clause (i) at a cut pricing: the avoidance mass is read at the cut law's rows on the full grammar, against
    my own Kleene iteration at those rows."""
    g = scfg.Grammar.from_text('A -> A T | "a"\nT -> "t1" | "t2"')
    p = g.price(charge=scfg.DiversityCharge())
    assert p.cut
    P = p.probabilities.array
    for A in [(0,), (2,), (1, 3)]:
        assert np.allclose(measure.avoidance_masses(p, keys(g, A)).array, masked_kleene(g, P, set(A)), rtol=1e-9)
