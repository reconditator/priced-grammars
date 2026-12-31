"""G95 -- the regular mixture is the closest law with a given image law (VII.60; VII.D34).

Guarantee G95 (quoted):

    "… Among the probability laws on the derivations from the start with a given probability law `q` of an
    automaton's states (positive only where the pricing `P` reaches the state), the regular mixture of the pricing at
    the factor `q(k)/P_𝒜(s, k)`, `P_𝒜(s, k)` the mass `P` gives the derivations from the start that evaluate to `k`,
    is the unique probability law closest to the pricing in relative entropy, at `Σ_k q(k) ln(q(k)/P_𝒜(s, k))`, every
    other such probability law `μ` exceeding it by `Σ_k q(k)·KL(μ(·|k) ‖ P(·|k))`; within each state it keeps the
    pricing's odds, and it is a draw law with its door share vector, installed nowhere. For an event an automaton
    checks, of probability strictly between zero and one, the closest probability law with the event's probability in
    a closed interval is the mixture at the point of the interval nearest that probability; two automata act through
    their product; the quota law and the conditional law given acceptance are instances; and on a countable set
    partitioned into cells, where some probability law with prescribed cell masses is at finite relative entropy from
    a reference law, the closest such probability law is unique and keeps the reference's conditional law within
    every cell of positive mass (VII.60)."

VII.D34 (the image law `μ_𝒜(s, ·)`; at `μ = P` the state masses) and VII.60(a)–(e). Lean:
`PricedGrammars.Skeleton.TreeAutomaton.imageLaw`, `PricedGrammars.Book.ChapterVII.imageLaw_closest_theory`,
`PricedGrammars.Book.ChapterVII.imageLaw_closest_regularMixture`,
`PricedGrammars.Book.ChapterVII.imageLaw_interval_closest_theory`, `PricedGrammars.Book.ChapterVII.prod_imageLaw_closest`,
`PricedGrammars.Book.ChapterVII.quotaLaw_imageLaw_closest`, `PricedGrammars.Book.ChapterVII.cond_imageLaw_closest`,
`PricedGrammars.Book.ChapterVII.jeffrey_closest_theory`. Public entries: `scfg.measure.image_laws.image_law`,
`closest_image_law`, `closest_in_interval` (`ClosestImageLaw.density`, `.excess`, `.drawer`); `Drawer.quota`,
`ConditionalLaw.divergence` for the instances.

Oracles (independent of the package's state masses and mixtures): my state masses `P_𝒜(R, q)` by the Kleene
iteration of the tree system over every tuple of child states (any automaton, read only through its `step`); my
enumerator of the derivations by size and my products of rows `P(τ)`; my relative entropies as finite sums over
finitely supported rival laws; scipy's SLSQP for (e). Every claim runs on every battery shape at three charge
families through `charge.resolve` (the step charge, the unit charge, a fixed log-uniform charge) and random share
vectors (log-normal spread 1), re-drawn until `ρ < 0.9`, with four automata: the node counter `NodeCounter(3)`, the
height automaton `HeightAutomaton(2)`, the coverage automaton of a rule (fold automata) and my own parity of the
node count (not a fold automaton).

  * VII.D34: `image_law` equals my state masses at the start (1e-10) and sums to one;
  * VII.60(a): at a random law `q` on the states the pricing reaches, the factor is `q/P_𝒜`, the value
    `Σ q ln(q/P_𝒜)`; the density of every enumerated derivation is the factor at its state (within-state odds kept);
    every finitely supported rival `μ` with image law `q` (supported on enumerated derivations) has
    `KL(μ ‖ P) = value + Σ_k q(k) KL(μ(·|k) ‖ P(·|k))` (both sides my finite sums; the right side reads my state
    masses) and so lies strictly above the value (unique minimiser: no rival at or below it); on the acyclic shape
    the mixture's whole law is enumerated, its image law is `q` and its divergence is the value; for a fold automaton
    the drawer's start law is `q`, seeded draws land on the states at `q` (5 sigma) and the drawer's door copy prices
    the fresh start's row at `q` while the caller's pricing is unchanged (installed nowhere); the same for my parity
    and for its product with the node counter (non-fold automata), drawn by rejection (`drawer(method="rejection")`;
    top-down they are `WrongType`) at a target within a factor 4 of the state masses (rejection's cost is `max w`);
  * VII.60(b): for intervals below, around and above `P(A)` (A the accepting set), the target puts the nearest
    point `x` on `A` in `P`'s proportions, the divergence is the binary `x ln(x/P(A)) + (1−x) ln((1−x)/(1−P(A)))`,
    no point `y` of the interval does better at the closest law with `μ(A) = y`, finitely supported rivals with
    `μ(A)` in the interval lie above it, and at `P(A)` inside the interval the law is `P` (factor one);
  * VII.60(c): at the product of two automata and of three (nested pairs), `image_law` is my state masses on the
    tuples, the closest law's marginal image laws are `q`'s marginals (enumerated on the acyclic shape), and (a)'s
    identities hold;
  * VII.60(d): the quota law (`Drawer.quota`) has the closest law's density on every enumerated derivation and its
    divergence; the conditional law given acceptance is the closest law at `q ∝ P_𝒜` on the accepting states, at
    `−ln P(A)` (`ConditionalLaw.divergence`), density `1/P(A)` on `A`;
  * VII.60(e): on random finite sets with a partition, reference law and cell masses, Jeffrey's update is SLSQP's
    minimiser (1e-4) and below every random rival; uniqueness as no rival at its value; on a countable set (a
    geometric law on ℕ, cells by residue mod 3) the update's divergence is `Σ_c q(c) ln(q(c)/P(c))` (closed form,
    tail-bounded sum) and every finitely supported rival is above it; the finiteness hypothesis is needed: a cell of
    reference mass zero with positive prescribed mass leaves no law at finite divergence (`Refused` in the package's
    reading at a state no derivation reaches).

NOT CHECKED: uniqueness among laws of INFINITE support on cyclic shapes (the rivals here are finitely supported, or
the whole law on the acyclic shape: the excess identity is what makes them strictly worse).
"""

from __future__ import annotations

import itertools
import math
from collections import Counter, defaultdict

import numpy as np
import oracle as O
import pytest
from scipy.optimize import minimize

import scfg
from scfg import Derivation, Drawer, Refused, WrongType, charge
from scfg.draw import ConditionalLaw
from scfg.measure.image_laws import closest_image_law, closest_in_interval, image_law
from scfg.structure import Coverage, FoldAutomaton, HeightAutomaton, NodeCounter, ProductAutomaton
from scfg.structure.automaton import Automaton

FAMILIES = ("step", "unit", "fixed")


# ------------------------------------------------------------------------------------------------ my oracles
class Parity(Automaton):
    """My automaton: the parity of the node count (not a fold automaton); accepting odd sizes."""

    states = (0, 1)

    def step(self, production, child_states):
        return (1 + sum(child_states)) % 2

    def accepts(self, state):
        return state == 1


def automata(g):
    """The four automata of the file (the coverage automaton of the start's last-named rule)."""
    return [NodeCounter(3), HeightAutomaton(2), Coverage(g.rules[-1]), Parity()]


def with_costs(g, costs):
    """The same skeleton with the given cost on each production: its step charge `1 + cost` is the file's "fixed"
    charge, a data family (so CONSTRAIN charges its fresh start, VII.D3), with ratios up to 1e2."""
    rules = {r: [] for r in g.rules}
    for q, c in zip(g.productions, costs):
        rules[q.rule].append((list(q.body), {"cost": float(c)}))
    return scfg.Grammar(rules, start=g.rules[g.start_index])


def priced(g, family, seed):
    """`g` at a charge of `family` (read through `charge.resolve`) and a random share vector, `ρ < 0.9`."""
    rng = np.random.default_rng(seed)
    for _ in range(60):
        h, spec = g, {"step": scfg.StepCharge(), "unit": scfg.UnitCharge(), "fixed": scfg.StepCharge()}[family]
        if family == "fixed":
            h = with_costs(g, O.random_charge(g, rng, 1e-2, 1e2))
        assert np.all(np.asarray(charge.resolve(spec, h).values) > 0)
        p = h.price(charge=spec, shares=O.random_shares(h, rng, 1.0))
        if O.rho(O.mean_matrix(h, p.probabilities.array)) < 0.9:
            return p
    pytest.fail(f"no share vector with rho < 0.9 on {g.rules}")  # never met on the battery


def rows(p):
    return {q.key: float(p.probabilities.array[k]) for k, q in enumerate(p.grammar.productions)}


def state_masses(g, P, aut, tol=1e-15, maxit=50_000):
    """My `P_𝒜(R, q)`: Kleene iteration of the tree system from zero over every tuple of child states."""
    beta = {R: {} for R in g.rules}
    for _ in range(maxit):
        new = {R: defaultdict(float) for R in g.rules}
        for q in g.productions:
            combos = [((), 1.0)]
            for S in q.refs:
                combos = [(c + (k,), w * m) for c, w in combos for k, m in beta[S].items() if m > 0]
            for c, w in combos:
                new[q.rule][aut.step(q, c)] += P[q.key] * w
        gap = max((abs(new[R][k] - beta[R].get(k, 0.0)) for R in g.rules for k in new[R]), default=0.0)
        beta = {R: dict(new[R]) for R in g.rules}
        if gap <= tol:
            return beta
    raise AssertionError("my state masses did not settle")


def state_of(aut, t):
    return aut.step(t.production, [state_of(aut, c) for c in t.children])


def prob(t, P):
    out = 1.0
    for u in t.nodes():
        out *= P[u.production.key]
    return out


def _compositions(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for first in range(1, total - parts + 2):
        for rest in _compositions(total - first, parts - 1):
            yield (first,) + rest


def start_derivations(g, cap=1500, nmax=9):
    """Every derivation from the start of size at most N, N the largest with at most `cap` of them (my enumerator)."""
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


def kl(mu, P):
    """My `KL(μ ‖ P)` over a finite support `{τ: μ(τ)}` with `P(τ)` given."""
    return sum(m * math.log(m / P[t]) for t, m in mu.items() if m > 0)


def random_target(rng, masses, support=None):
    keys = [k for k, v in masses.items() if v > 1e-12 and (support is None or k in support)]
    w = rng.dirichlet(np.ones(len(keys)))
    return {k: float(x) for k, x in zip(keys, w)}


def rival(rng, derivs, states, P, q):
    """A finitely supported law with image law `q`, on the enumerated derivations, random within each state."""
    mu = {}
    for k, qk in q.items():
        ts = [t for t in derivs if states[t] == k]
        w = rng.uniform(0.05, 1.0, len(ts)) * np.array([P[t] for t in ts]) ** rng.uniform(0, 1)
        for t, x in zip(ts, w / w.sum()):
            mu[t] = qk * float(x)
    return mu


def setup(g, family, seed):
    p = priced(g, family, seed)
    P = rows(p)
    derivs = start_derivations(p.grammar)
    Pt = {t: prob(t, P) for t in derivs}
    return p, P, derivs, Pt


# ------------------------------------------------------------------------------------------------ VII.D34
@pytest.mark.parametrize("family", FAMILIES)
def test_image_law_is_the_state_masses(grammar, family):
    """VII.D34 at `μ = P`: the image law is `P_𝒜(s, ·)`, my iteration's, a law on the states."""
    p = priced(grammar, family, 1)
    P = rows(p)
    s = grammar.rules[grammar.start_index]
    for aut in automata(grammar):
        lib = image_law(p, aut)
        mine = state_masses(grammar, P, aut)[s]
        assert set(lib) == set(aut.states)
        for k in aut.states:
            assert lib[k] == pytest.approx(mine.get(k, 0.0), abs=1e-10), (aut, k)
        assert sum(lib.values()) == pytest.approx(1.0, abs=1e-10)


def test_image_law_by_enumeration_on_the_acyclic_shape():
    """VII.D34 by its definition, the push-forward of `P` by the evaluation, over every derivation."""
    from grammars import acyclic

    g = acyclic()
    for family in FAMILIES:
        p, P, derivs, Pt = setup(g, family, 2)
        assert sum(Pt.values()) == pytest.approx(1.0, abs=1e-14)  # all seven derivations enumerated
        for aut in automata(g):
            push = defaultdict(float)
            for t in derivs:
                push[state_of(aut, t)] += Pt[t]
            lib = image_law(p, aut)
            for k in aut.states:
                assert lib[k] == pytest.approx(push.get(k, 0.0), abs=1e-14)


# ------------------------------------------------------------------------------------------------ VII.60(a)
@pytest.mark.parametrize("family", FAMILIES)
def test_closest_law_factor_value_and_odds(grammar, family):
    """VII.60(a): the factor `q/P_𝒜`, the value `Σ q ln(q/P_𝒜)`, the density at the state (the odds within a state)."""
    p, P, derivs, Pt = setup(grammar, family, 3)
    s = grammar.rules[grammar.start_index]
    rng = np.random.default_rng(30)
    for aut in automata(grammar):
        beta = state_masses(grammar, P, aut)[s]
        q = random_target(rng, beta)
        c = closest_image_law(p, aut, q)
        value = sum(v * math.log(v / beta[k]) for k, v in q.items() if v > 0)
        assert c.divergence == pytest.approx(value, rel=1e-9, abs=1e-12)
        for k in aut.states:
            assert c.factor[k] == pytest.approx(q.get(k, 0.0) / beta[k] if q.get(k, 0.0) > 0 else 0.0, rel=1e-9)
        by_state = defaultdict(list)
        for t in derivs:
            by_state[state_of(aut, t)].append(t)
            assert c.density(t) == pytest.approx(q.get(state_of(aut, t), 0.0) / beta[state_of(aut, t)]
                                                 if q.get(state_of(aut, t), 0.0) > 0 else 0.0, rel=1e-9)
        for ts in by_state.values():  # M(τ) P(τ′) = M(τ′) P(τ) within a state
            for t, u in itertools.pairwise(ts):
                assert c.density(t) * Pt[t] * Pt[u] == pytest.approx(c.density(u) * Pt[u] * Pt[t], rel=1e-12)


@pytest.mark.parametrize("family", FAMILIES)
def test_every_rival_exceeds_the_value_by_the_conditional_divergences(grammar, family):
    """VII.60(a): `KL(μ ‖ P) = value + Σ_k q(k) KL(μ(·|k) ‖ P(·|k))` for finitely supported rivals `μ` with image law
    `q`; so each lies strictly above the value (none at or below it: the minimiser is unique)."""
    p, P, derivs, Pt = setup(grammar, family, 4)
    s = grammar.rules[grammar.start_index]
    rng = np.random.default_rng(40)
    for aut in automata(grammar):
        beta = state_masses(grammar, P, aut)[s]
        states = {t: state_of(aut, t) for t in derivs}
        seen = {states[t] for t in derivs}
        q = random_target(rng, beta, support=seen)
        c = closest_image_law(p, aut, q)
        for _ in range(4):
            mu = rival(rng, derivs, states, Pt, q)
            cond = {}
            for k, qk in q.items():
                cond[k] = sum((m / qk) * math.log((m / qk) / (Pt[t] / beta[k]))
                              for t, m in mu.items() if states[t] == k and m > 0)
            total = kl(mu, Pt)
            assert total == pytest.approx(c.divergence + c.excess(cond), rel=1e-9, abs=1e-12)
            assert total > c.divergence + 1e-9


def test_the_whole_closest_law_on_the_acyclic_shape():
    """VII.60(a) on every derivation: the mixture's image law is `q`, its divergence the value, and every rival with
    image law `q` (all supported on the seven derivations) is at least as far, equality only at the mixture."""
    from grammars import acyclic

    g = acyclic()
    rng = np.random.default_rng(5)
    for family in FAMILIES:
        p, P, derivs, Pt = setup(g, family, 5)
        for aut in automata(g):
            beta = image_law(p, aut)
            q = random_target(rng, beta)
            c = closest_image_law(p, aut, q)
            M = {t: c.density(t) * Pt[t] for t in derivs}
            push = defaultdict(float)
            for t, m in M.items():
                push[state_of(aut, t)] += m
            for k in aut.states:
                assert push.get(k, 0.0) == pytest.approx(q.get(k, 0.0), abs=1e-13)
            assert kl(M, Pt) == pytest.approx(c.divergence, abs=1e-12)
            states = {t: state_of(aut, t) for t in derivs}
            for _ in range(5):
                assert kl(rival(rng, derivs, states, Pt, q), Pt) >= c.divergence - 1e-13


@pytest.mark.parametrize("family", FAMILIES)
def test_the_closest_law_is_drawn_and_installed_nowhere(grammar, family):
    """VII.60(a), last sentence: the closest law is a draw law (the regular mixture drawer): its start law is `q`, its
    door copy prices the fresh start at `q`, the caller's pricing is unchanged; draws land on the states at `q`. A
    fold automaton top-down; my parity and its product with the node counter (non-fold) by rejection, top-down
    `WrongType`."""
    p = priced(grammar, family, 6)
    before = p.shares.array.copy()
    rng = np.random.default_rng(60)
    for aut, method in ((NodeCounter(3), "topdown"), (Parity(), "rejection"),
                        (ProductAutomaton(NodeCounter(3), Parity()), "rejection")):
        assert isinstance(aut, FoldAutomaton) == (method == "topdown")
        masses = image_law(p, aut)
        if method == "topdown":
            q = random_target(rng, masses)
        else:  # q ∝ P_𝒜(s, ·)·u, u in [1/2, 2]: the factor stays below 4, so rejection keeps one draw in four or more
            u = {k: float(rng.uniform(0.5, 2.0)) * v for k, v in masses.items() if v > 1e-12}
            q = {k: v / sum(u.values()) for k, v in u.items()}
        c = closest_image_law(p, aut, q)
        if method == "rejection":
            with pytest.raises(WrongType):
                c.drawer()
        d = c.drawer(method=method)
        for k in aut.states:
            assert d.law.start_law()[k] == pytest.approx(q.get(k, 0.0), abs=1e-10)
        door, product = d.oracle()
        start = door.grammar.rules[door.grammar.start_index]
        for r in door.grammar.rule(start):
            assert door.probabilities.array[door.grammar.production_positions[r.key]] == pytest.approx(
                q[product.start_state[r.key]], rel=1e-8)
        assert np.array_equal(p.shares.array, before)
        n = 1000  # seeded draws on every shape; 5 sigma of the binomial
        hits = Counter(state_of(aut, t) for t in d.draws(n, 7))
        for k, qk in q.items():
            assert abs(hits[k] / n - qk) <= 5 * math.sqrt(qk * (1 - qk) / n) + 1e-12


def test_the_target_must_be_reached():
    """VII.60's hypothesis: `q(k) > 0` only where `P_𝒜(s, k) > 0` — on the acyclic shape no derivation has two nodes,
    so no law has image law `δ_2` under the node counter: refused, with the reason."""
    from grammars import acyclic

    p = acyclic().price()
    assert image_law(p, NodeCounter(3))[2] == 0.0
    with pytest.raises(Refused):
        closest_image_law(p, NodeCounter(3), {2: 1.0})


# ------------------------------------------------------------------------------------------------ VII.60(b)
def binary(x, a):
    out = 0.0
    if x > 0:
        out += x * math.log(x / a)
    if x < 1:
        out += (1 - x) * math.log((1 - x) / (1 - a))
    return out


@pytest.mark.parametrize("family", FAMILIES)
def test_interval_on_one_event(grammar, family):
    """VII.60(b): the closest law with `μ(A)` in `[lo, hi]` is the mixture at the nearest point, in `P`'s proportions
    on each side; it is `P` itself when `P(A)` is inside."""
    p, P, derivs, Pt = setup(grammar, family, 8)
    rng = np.random.default_rng(80)
    checked = 0
    for aut in automata(grammar):
        beta = image_law(p, aut)
        pa = sum(v for k, v in beta.items() if aut.accepts(k))
        if pa <= 0.0 or pa >= 1.0:
            with pytest.raises(Refused):
                closest_in_interval(p, aut, 0.0, 1.0)
            continue
        if not 1e-9 < pa < 1 - 1e-9:  # a split within rounding of a side: read, not compared
            continue
        checked += 1
        states = {t: state_of(aut, t) for t in derivs}
        for lo, hi in ((pa / 3, pa / 2), (pa / 2, (1 + pa) / 2), ((1 + pa) / 2, (3 + pa) / 4), (0.0, 1.0)):
            c = closest_in_interval(p, aut, lo, hi)
            x = min(max(pa, lo), hi)
            for k in aut.states:
                want = x * beta[k] / pa if aut.accepts(k) else (1 - x) * beta[k] / (1 - pa)
                assert c.target[k] == pytest.approx(want, abs=1e-12)
            assert c.divergence == pytest.approx(binary(x, pa), rel=1e-9, abs=1e-13)
            for y in np.linspace(lo, hi, 7):  # no point of the interval does better
                assert binary(y, pa) >= c.divergence - 1e-12
            if lo <= pa <= hi:
                assert c.divergence == pytest.approx(0.0, abs=1e-13)
                assert all(c.density(t) == pytest.approx(1.0, rel=1e-12) for t in derivs)
            # finitely supported rivals with μ(A) in the interval, every enumerated side reached
            on_a = [k for k in set(states.values()) if aut.accepts(k)]
            off_a = [k for k in set(states.values()) if not aut.accepts(k)]
            if on_a and off_a:
                for _ in range(3):
                    y = float(rng.uniform(lo, hi))
                    qa = rng.dirichlet(np.ones(len(on_a))) * y
                    qb = rng.dirichlet(np.ones(len(off_a))) * (1 - y)
                    mu = rival(rng, derivs, states, Pt, dict(zip(on_a + off_a, list(qa) + list(qb))))
                    assert kl(mu, Pt) >= c.divergence - 1e-12
    assert checked >= 1  # the coverage automaton at least splits every battery shape's mass


# ------------------------------------------------------------------------------------------------ VII.60(c)
@pytest.mark.parametrize("family", FAMILIES)
def test_several_automata_act_through_the_product(grammar, family):
    """VII.60(c): (a) at the product of two and of three automata (nested pairs): the image law on the tuples, the
    factor, the value; marginal image laws of the closest law are `q`'s marginals (enumerated)."""
    p, P, derivs, Pt = setup(grammar, family, 9)
    s = grammar.rules[grammar.start_index]
    rng = np.random.default_rng(90)
    two = ProductAutomaton(NodeCounter(3), Parity())
    three = ProductAutomaton(ProductAutomaton(HeightAutomaton(2), Coverage(grammar.rules[-1])), Parity())
    for aut in (two, three):
        beta = state_masses(grammar, P, aut)[s]
        lib = image_law(p, aut)
        for k in aut.states:
            assert lib[k] == pytest.approx(beta.get(k, 0.0), abs=1e-10)
        for t in derivs:  # the product's state is the tuple of the states (my evaluations, one automaton at a time)
            st = state_of(aut, t)
            assert st == (state_of(aut.first, t), state_of(Parity(), t))
        seen = {state_of(aut, t) for t in derivs}
        q = random_target(rng, beta, support=seen)
        c = closest_image_law(p, aut, q)
        assert c.divergence == pytest.approx(sum(v * math.log(v / beta[k]) for k, v in q.items()), rel=1e-9)
        states = {t: state_of(aut, t) for t in derivs}
        mu = rival(rng, derivs, states, Pt, q)
        assert kl(mu, Pt) > c.divergence
    from grammars import acyclic

    if grammar.rules == acyclic().rules:  # the whole law: the closest law's marginals are q's
        c = closest_image_law(p, two, q := random_target(rng, image_law(p, two)))
        marg = defaultdict(float)
        for t in derivs:
            marg[state_of(NodeCounter(3), t)] += c.density(t) * Pt[t]
        for k in NodeCounter(3).states:
            assert marg[k] == pytest.approx(sum(v for kk, v in q.items() if kk[0] == k), abs=1e-13)


# ------------------------------------------------------------------------------------------------ VII.60(d)
@pytest.mark.parametrize("family", FAMILIES)
def test_the_quota_law_is_the_closest_law_at_the_node_counter(grammar, family):
    """VII.60(d): the quota law at quotas `q` is the closest law with size-class law `q` (density, divergence)."""
    p, P, derivs, Pt = setup(grammar, family, 10)
    rng = np.random.default_rng(100)
    J = 3
    beta = image_law(p, NodeCounter(J))
    q = random_target(rng, beta)
    quotas = [q.get(k, 0.0) for k in range(1, J + 1)]
    c = closest_image_law(p, NodeCounter(J), q)
    d = Drawer(p).quota(quotas)
    for t in derivs:
        assert d.density(t) == pytest.approx(c.density(t), rel=1e-8, abs=1e-14)
    assert d.law.relative_entropy == pytest.approx(c.divergence, rel=1e-7, abs=1e-12)


@pytest.mark.parametrize("family", FAMILIES)
def test_the_conditional_law_is_the_closest_law_at_its_image_law(grammar, family):
    """VII.60(d): the conditional law given acceptance is the closest law at `q ∝ P_𝒜` on the accepting states:
    divergence `−ln P(A)`, density `1/P(A)` on `A` and zero off it."""
    p, P, derivs, Pt = setup(grammar, family, 11)
    for aut in automata(grammar):
        beta = image_law(p, aut)
        pa = sum(v for k, v in beta.items() if aut.accepts(k))
        if not pa > 1e-12:
            continue
        q = {k: (v / pa if aut.accepts(k) else 0.0) for k, v in beta.items()}
        c = closest_image_law(p, aut, q)
        assert c.divergence == pytest.approx(-math.log(pa), rel=1e-9, abs=1e-12)
        assert c.divergence == pytest.approx(ConditionalLaw(p, aut).divergence(), rel=1e-8, abs=1e-12)
        for t in derivs:
            assert c.density(t) == pytest.approx(1 / pa if aut.accepts(state_of(aut, t)) else 0.0, rel=1e-9)


# ------------------------------------------------------------------------------------------------ VII.60(e)
def jeffrey(P, cells, q):
    mass = defaultdict(float)
    for t, c in enumerate(cells):
        mass[c] += P[t]
    return np.array([q[c] * P[t] / mass[c] if q[c] > 0 else 0.0 for t, c in enumerate(cells)])


def kl_arrays(mu, P):
    pos = mu > 0
    return float(np.sum(mu[pos] * np.log(mu[pos] / P[pos]))) if np.all(P[pos] > 0) else math.inf


@pytest.mark.parametrize("seed", range(6))
def test_classical_form_on_a_finite_partition(seed):
    """VII.60(e): the closest law with prescribed cell masses is Jeffrey's update (SLSQP's minimiser, 1e-4), keeps the
    reference's conditional law within every cell of positive mass, and no other law with those masses is as close (the
    statement on finite vectors: no code of the package runs)."""
    rng = np.random.default_rng(seed)
    n, ncell = 14, 4
    cells = rng.integers(0, ncell, n)
    cells[:ncell] = np.arange(ncell)
    P = rng.dirichlet(np.ones(n))
    P[rng.random(n) < 0.15] = 0.0  # reference zeros, every cell keeping some mass
    for c in range(ncell):
        if P[cells == c].sum() == 0:
            P[np.flatnonzero(cells == c)[0]] = 0.05
    P /= P.sum()
    q = dict(enumerate(rng.dirichlet(np.ones(ncell))))
    q[ncell - 1] = 0.0
    total = sum(q.values())
    q = {c: v / total for c, v in q.items()}
    star = jeffrey(P, cells, q)
    value = kl_arrays(star, P)
    assert value == pytest.approx(sum(v * math.log(v / P[cells == c].sum()) for c, v in q.items() if v > 0), rel=1e-12)
    for c in range(ncell):  # conditional within the cell kept
        idx = cells == c
        if q[c] > 0:
            assert np.allclose(star[idx] / star[idx].sum(), P[idx] / P[idx].sum(), atol=1e-14)
    support = P > 0
    cons = [{"type": "eq", "fun": (lambda x, c=c: x[cells[support] == c].sum() - q[c])} for c in range(ncell)]
    x0 = np.concatenate([rng.dirichlet(np.ones((cells[support] == c).sum())) * q[c] for c in range(ncell)])
    order = np.concatenate([np.flatnonzero(cells[support] == c) for c in range(ncell)])
    start = np.empty_like(x0)
    start[order] = x0
    res = minimize(lambda x: float(np.sum(x * np.log(np.maximum(x, 1e-300) / P[support]))), start, method="SLSQP",
                   bounds=[(0, 1)] * int(support.sum()), constraints=cons, options={"ftol": 1e-14, "maxiter": 500})
    assert res.success
    assert np.allclose(res.x, star[support], atol=1e-4)
    assert res.fun >= value - 1e-9
    for _ in range(20):  # random rivals with the cell masses: strictly farther
        mu = np.zeros(n)
        for c in range(ncell):
            idx = np.flatnonzero((cells == c) & support)
            mu[idx] = rng.dirichlet(np.ones(len(idx))) * q[c]
        assert kl_arrays(mu, P) > value


def test_classical_form_on_a_countable_set_and_its_hypothesis():
    """VII.60(e) on ℕ: a geometric reference law `P(t) = (1 − r) r^t`, cells `t mod 3`; the update's divergence is
    `Σ_c q(c) ln(q(c)/P(c))`, every finitely supported rival is farther; and the hypothesis is needed: with a cell of
    reference mass zero (the multiples of 3 removed from the support) and positive prescribed mass, every law with
    those masses puts mass where the reference has none (infinite divergence). No code of the package runs."""
    r, T = 0.7, 400
    t = np.arange(T)
    P = (1 - r) * r ** t  # tail beyond T below r^T = 1e-62
    cells = t % 3
    Pc = np.array([(1 - r) * r**c / (1 - r**3) for c in range(3)])  # closed form of the cell masses
    assert np.allclose(np.bincount(cells, P), Pc, atol=1e-15)
    q = {0: 0.5, 1: 0.3, 2: 0.2}
    star = jeffrey(P, cells, q)
    assert kl_arrays(star, P) == pytest.approx(sum(v * math.log(v / Pc[c]) for c, v in q.items()), rel=1e-12)
    rng = np.random.default_rng(12)
    for _ in range(10):
        mu = np.zeros(T)
        for c in range(3):
            idx = np.flatnonzero(cells == c)[:10]
            mu[idx] = rng.dirichlet(np.ones(10)) * q[c]
        assert kl_arrays(mu, P) > kl_arrays(star, P)
    P0 = np.where(cells == 0, 0.0, P)
    P0 /= P0.sum()
    mu = np.zeros(T)
    for c in range(3):  # any law with q(0) = 0.5 > 0 = P0(cell 0)
        idx = np.flatnonzero(cells == c)[:5]
        mu[idx] = q[c] / 5
    assert kl_arrays(mu, P0) == math.inf
