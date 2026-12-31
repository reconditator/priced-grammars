"""Singular points, regular mixtures and other readings, each at the cases where a shortcut would go wrong.

- `flat.singular_bracket` (I.D18, I.29(a), I.30(a)): the singular point `x_G` is a certified bracket to a relative
  `1e-10` at a LINEAR wall (a pole of the counting series) as at a branching one, where probes in the
  counting series' margin mode would sit a relative `≈ 1e-7` below a linear wall.
- `draw.Mixture` (VII.D28, VII.50(b)): the regular mixture by rejection (`method="rejection"`) is drawn for ANY
  automaton, as the drawing layer's docstrings say, a non-fold one among them. The kept draws have the mixture's law
  `w(q(τ)) P(τ) / Σ_q w(q) P_𝒜(s, q)` (exact on the acyclic shape: every derivation enumerated); its state
  masses (`structure.automaton_draw.StateMasses`, read on CONSTRAIN's product with every state offered) are my Kleene iteration's on every battery shape at three charge
  families; a mixture whose accepting states have no mass at a positive weight is refused, and so is one whose
  automaton accepts no derivation (VII.25(a)); a non-fold automaton drawn top-down stays `WrongType`.

Coverage: the battery (`tests/grammars.py`) at the step charge, the unit charge and a fixed log-uniform cost read
through `charge.resolve`, random share vectors. The automata (none a fold automaton): my parity of the node count,
its product with the node counter (`ProductAutomaton`), and the shipped `ForbiddenChildren` (VII.D10's instance).

NOT CHECKED: the drawn law on a cyclic shape beyond the state frequencies (5 sigma at 2,000 draws): the draws within
a state are the base's draws kept unchanged, which the acyclic shape checks exactly; the margin mode's offset at a
linear wall on a real grammar (none of `grammars/real/` has its singular point at a linear wall).
"""

from __future__ import annotations

import itertools
import math
from collections import Counter, defaultdict

import numpy as np
import pytest
from scipy.stats import chisquare

import grammars as GR
import scfg
from scfg import Derivation, charge, flat
from scfg.draw import Drawer, Mixture
from scfg.structure import NodeCounter, ProductAutomaton
from scfg.structure.automaton import Automaton, ForbiddenChildren, run
from scfg.structure.automaton_draw import FoldTables, StateMasses

LINEAR_WALLS = (GR.right_linear, GR.left_linear, GR.middle_linear, GR.mutual_linear, GR.unit_chain)
FAMILIES = ("step", "unit", "fixed")
CYCLIC = [m for m in GR.BATTERY if not flat.has_finite_derivations(m())]


# ------------------------------------------------------------------------------------- the singular point at a wall
@pytest.mark.parametrize("make", LINEAR_WALLS, ids=[m.__name__ for m in LINEAR_WALLS])
def test_singular_bracket_at_a_linear_wall_meets_its_tolerance(make):
    """At a linear wall the counting series has a pole at `x_G = 1` on these five shapes (e.g. `C = x(1 + C)` for
    `S → a S | b`; `C_L = 8x²/(1 − x²)` for `unit_chain`): the bracket holds 1, both ends certified, width at most a
    relative `1e-10`; `singular_point` is its lower end."""
    g = make()
    b = flat.singular_bracket(g)
    assert b.lo_certified and b.hi_certified
    assert b.lo <= 1.0 <= b.hi
    assert b.hi - b.lo <= 1e-10 * b.hi
    assert flat.singular_point(g) == b.lo
    assert 1.0 - b.lo <= 1e-10  # the former margin mode left 1e-7 here


def test_singular_bracket_at_a_linear_wall_off_one():
    """A widening beside the battery: `S → a S | b S | c S | d`, `C = x(1 + 3C)`, a pole at `x_G = 1/3`."""
    g = scfg.Grammar.from_text('S -> "a" S | "b" S | "c" S | "d"')
    b = flat.singular_bracket(g)
    assert b.lo <= 1 / 3 <= b.hi and b.hi - b.lo <= 1e-10 * b.hi


@pytest.mark.parametrize("make,exact", [(GR.branching, 0.5), (GR.ternary, 1 / 3), (GR.epsilon, 0.5)],
                         ids=["branching", "ternary", "epsilon"])
def test_singular_bracket_at_a_branching_wall_is_unchanged(make, exact):
    """At a branching wall (a square root; `C = x(1 + C²)` at `1/2`, `C = x(2 + C³)` at `1/3`) the bracket holds the
    closed form to a relative `1e-10`."""
    b = flat.singular_bracket(make())
    assert b.lo <= exact * (1 + 1e-15) and exact * (1 - 1e-15) <= b.hi
    assert b.hi - b.lo <= 1e-10 * b.hi


# ------------------------------------------------------------------------------------------- my oracles (mixture)
class Parity(Automaton):
    """My automaton: the parity of the node count (not a fold automaton); accepting odd sizes."""

    states = (0, 1)

    def step(self, production, child_states):
        return (1 + sum(child_states)) % 2

    def accepts(self, state):
        return state == 1


class Never(Automaton):
    """My automaton accepting nothing (its one state is not accepting)."""

    states = (0,)

    def step(self, production, child_states):
        return 0

    def accepts(self, state):
        return False


def priced(g, family, seed):
    """`g` at a charge of `family` (read through `charge.resolve`) and a random share vector (log-normal spread 1)."""
    rng = np.random.default_rng(seed)
    if family == "fixed":
        rules = {r: [] for r in g.rules}
        for q, c in zip(g.productions, np.exp(rng.uniform(math.log(1e-2), math.log(1e2), len(g.productions)))):
            rules[q.rule].append((list(q.body), {"cost": float(c)}))
        g = scfg.Grammar(rules, start=g.rules[g.start_index])
    spec = scfg.UnitCharge() if family == "unit" else scfg.StepCharge()
    assert np.all(np.asarray(charge.resolve(spec, g).values) > 0)
    w = np.exp(rng.normal(0.0, 1.0, len(g.productions)))
    tot = np.bincount(g.prod_rule, w, minlength=len(g.rules))
    return g.price(charge=spec, shares=w * g.n[g.prod_rule] / tot[g.prod_rule])


def my_state_masses(g, P, aut, tol=1e-15, maxit=200_000):
    """My `P_𝒜(R, q)`: the Kleene iteration of the tree system from zero over every tuple of child states."""
    beta = {R: {} for R in g.rules}
    for _ in range(maxit):
        new = {R: defaultdict(float) for R in g.rules}
        for k, q in enumerate(g.productions):
            combos = [((), 1.0)]
            for S in q.refs:
                combos = [(c + (s,), w * m) for c, w in combos for s, m in beta[S].items() if m > 0]
            for c, w in combos:
                new[q.rule][aut.step(q, c)] += P[k] * w
        gap = max((abs(new[R][s] - beta[R].get(s, 0.0)) for R in g.rules for s in new[R]), default=0.0)
        beta = {R: dict(new[R]) for R in g.rules}
        if gap <= tol:
            return beta
    raise AssertionError("my state masses did not settle")


def every_derivation(g):
    """Every derivation from the start of the acyclic shape (my enumerator, bottom-up over the rules)."""
    done: dict[str, list] = {}
    while len(done) < len(g.rules):
        for r in g.rules:
            if r in done:
                continue
            prods = g.rule(r)
            if all(S in done for q in prods for S in q.refs):
                done[r] = [Derivation(q, kids) for q in prods
                           for kids in itertools.product(*(done[S] for S in q.refs))]
    return done[g.rules[g.start_index]]


def prob(t, P, g):
    return math.prod(P[g.production_positions[u.production.key]] for u in t.nodes())


def the_automata(g):
    """Three non-fold automata: my parity, its product with the node counter, and the shipped forbidden-children
    automaton forbidding, at the first reference of the first production with a reference, the referenced rule's
    first production (states: the root production, or `DEAD`)."""
    p = next(q for q in g.productions if q.refs)
    child = g.rule(p.refs[0])[0]
    return {"parity": Parity(), "product": ProductAutomaton(NodeCounter(3), Parity()),
            "forbidden": ForbiddenChildren(g, {(p.key, 0, child.key)})}


def a_factor(aut, rng):
    return {q: float(rng.uniform(0.2, 3.0)) for q in aut.states if aut.accepts(q)}


# ------------------------------------------------------------------------------------- the mixture by rejection
@pytest.mark.parametrize("family", FAMILIES)
@pytest.mark.parametrize("name", ["product", "forbidden"])
def test_the_mixture_by_rejection_has_the_mixture_law_exactly_on_the_acyclic_shape(name, family):
    """VII.50(b) on the acyclic shape (seven derivations, every one enumerated): the state masses, start law and
    density are the formula `π(q) P(τ) / P_𝒜(s, q)`, `π ∝ w P_𝒜(s, ·)`, exactly (1e-12); the kept draws have that law
    (chi-square at N = 20,000 over the cells); the caller's pricing is unchanged. The acyclic shape's sizes are 1 and
    3, so my parity alone is constant there; the product separates the sizes (two accepting states with mass) and
    the forbidden-children automaton the root productions (two accepting states and a dead one with mass)."""
    p = priced(GR.acyclic(), family, 3)
    g, P = p.grammar, p.probabilities.array
    aut = the_automata(g)[name]
    w = a_factor(aut, np.random.default_rng(11))
    before = p.shares.array.copy()
    mix = Drawer(p).mixture(aut, w, method="rejection")
    derivs = every_derivation(g)
    assert sum(prob(t, P, g) for t in derivs) == pytest.approx(1.0, abs=1e-12)
    mass = defaultdict(float)
    for t in derivs:
        mass[run(aut, t)] += prob(t, P, g)
    assert sum(1 for q in w if mass[q] > 0) >= 2  # not a degenerate mixture: two accepting states carry mass
    Z = sum(w.get(q, 0.0) * mass[q] for q in mass)
    law = {t: w.get(run(aut, t), 0.0) * prob(t, P, g) / Z for t in derivs}
    tabled, start = mix.law.state_mass(), mix.law.start_law()
    for q in aut.states:
        assert tabled[q] == pytest.approx(mass[q], abs=1e-12)
        assert start[q] == pytest.approx(w.get(q, 0.0) * mass[q] / Z, abs=1e-12)
    for t in derivs:
        assert mix.density(t) * prob(t, P, g) == pytest.approx(law[t], abs=1e-12)
    N = 20_000
    seen = Counter(tuple(u.production.key for u in d.nodes()) for d in mix.draws(N, seed=17))
    cells = [t for t in derivs if law[t] > 0]
    observed = [seen.get(tuple(u.production.key for u in t.nodes()), 0) for t in cells]
    assert sum(observed) == N  # nothing off the support
    assert chisquare(observed, [law[t] * N for t in cells]).pvalue > 1e-4
    assert np.array_equal(p.shares.array, before)


@pytest.mark.parametrize("family", FAMILIES)
@pytest.mark.parametrize("make", GR.BATTERY, ids=[m.__name__ for m in GR.BATTERY])
def test_the_state_masses_of_any_automaton_are_the_tree_system(make, family):
    """VII.25(d): `StateMasses` (CONSTRAIN's product, every state offered) is my Kleene iteration at the start for
    the three non-fold automata (1e-10), every state (accepting or not), on every battery shape, and `FoldTables`'
    for the node counter (a fold automaton: two independent routes in the package)."""
    p = priced(make(), family, 5)
    g, P = p.grammar, p.probabilities.array
    s = g.rules[g.start_index]
    for aut in the_automata(g).values():
        mine = my_state_masses(g, P, aut)[s]
        lib = StateMasses(p, aut)
        for i, q in enumerate(lib.states):
            assert lib.beta[g.start_index, i] == pytest.approx(mine.get(q, 0.0), abs=1e-10)
        assert lib.acceptance() == pytest.approx(sum(v for q, v in mine.items() if aut.accepts(q)), abs=1e-10)
    nc = NodeCounter(3)
    np.testing.assert_allclose(StateMasses(p, nc).beta[g.start_index], FoldTables(p, nc).beta[g.start_index],
                               atol=1e-10)


@pytest.mark.parametrize("make", CYCLIC, ids=[m.__name__ for m in CYCLIC])
def test_the_mixture_by_rejection_draws_land_on_the_start_law(make):
    """VII.50(b) on every cyclic shape: the state of each kept draw follows `π` (5 sigma of the binomial at 2,000
    draws), and the kept draws' density is the factor over the normaliser."""
    p = priced(make(), "step", 7)
    aut = ProductAutomaton(NodeCounter(3), Parity())
    w = a_factor(aut, np.random.default_rng(23))
    mine = my_state_masses(p.grammar, p.probabilities.array, aut)[p.grammar.rules[p.grammar.start_index]]
    if not sum(mine.get(q, 0.0) for q in w) > 0:  # unit_chain: every size is even, so no odd size is accepted
        assert all(len(list(d.nodes())) % 2 == 0 for d in p.sample(200, seed=1))
        with pytest.raises(scfg.Refused):
            Drawer(p).mixture(aut, w, method="rejection")
        return
    mix = Drawer(p).mixture(aut, w, method="rejection")
    pi = mix.law.start_law()
    n = 2000
    draws = mix.draws(n, seed=29)
    hits = Counter(run(aut, d) for d in draws)
    for q, x in pi.items():
        assert abs(hits[q] / n - x) <= 5 * math.sqrt(x * (1 - x) / n) + 1e-12, (q, hits[q], x)
    for d in draws[:50]:
        assert mix.log_density(d) == pytest.approx(math.log(w[run(aut, d)]) - mix.law.log_normaliser(), rel=1e-12)


def test_the_mixture_by_rejection_refuses():
    """A non-fold automaton is drawn by rejection only (top-down: `WrongType`); no derivation accepted (VII.25(a)),
    or no accepting state of positive mass at a positive weight: `Refused`."""
    p = priced(GR.branching(), "step", 1)
    with pytest.raises(scfg.WrongType):
        Mixture(Parity(), {1: 1.0})
    with pytest.raises(scfg.WrongType):
        Drawer(p).mixture(Parity(), {1: 1.0})
    with pytest.raises(scfg.Refused):
        Drawer(p).mixture(Never(), {}, method="rejection")
    with pytest.raises(scfg.Refused):  # an accepting state with mass, but at weight zero
        Drawer(p).mixture(Parity(), {1: 0.0}, method="rejection")
    acyclic = priced(GR.acyclic(), "step", 1)  # sizes 1 and 3 only: no derivation of even size
    even = type("Even", (Parity,), {"accepts": lambda self, q: q == 0})()
    with pytest.raises(scfg.Refused):
        Drawer(acyclic).mixture(even, {0: 1.0}, method="rejection")


def test_the_mixture_by_rejection_at_unit_weights_is_the_conditional_law():
    """VII.50(c): at `w ≡ 1` on the accepting states the mixture by rejection is the conditional law given acceptance:
    its density is the rejection drawer's, `1/P(A)` on `A`."""
    p = priced(GR.acyclic(), "unit", 2)
    aut = ProductAutomaton(NodeCounter(3), Parity())
    mix = Drawer(p).mixture(aut, lambda q: 1.0, method="rejection")
    cond = Drawer(p, aut)
    for t in every_derivation(p.grammar):
        assert mix.density(t) == pytest.approx(cond.density(t), rel=1e-12)
