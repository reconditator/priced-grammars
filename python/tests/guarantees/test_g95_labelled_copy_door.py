"""G95 — the labelled-copy door: every conditioned law of the drawing layer is a draw law.

Guarantee G95 (quoted):

    "The labelled-copy door: a weight table on a labelled copy of the grammar with a start law and a finite
    size-weighted total, not every weight zero, names a proper, strictly positive, subcritical pricing of the copy's
    live part at exactly one share vector at every positive charge on it, and its forgotten image is a probability law
    on the caller's derivations of finite expected size with an explicit mass (VII.45); the stage law, the forced law
    and the conditional law given acceptance are instances (VII.46); conditioning on acceptance diverges from the base
    by exactly `−ln P(A)`, and rejection costs `e^{D}` draws (VII.47); three more draw laws (the reach label, the
    windows, the quota law, VII.48), coverage conditioning (VII.49), the regular mixture as the stage law's general
    form (VII.50), and the density reading with the importance identity (VII.51)."

(Chapters 12 and 13: VII.D26–VII.D28, VII.45–VII.51; the VII.52 witness, a window at the caller's own odds, closes the file.)

Everything is read through the public API: `scfg.Drawer` and its conditionings (`window`, `coverage`, `quota`,
`mixture`, `reach`, a sweep `Member` for the stage law, a Laps `ForcedLaw`), each drawer's `law`, `density` /
`log_density`, `importance`, `importance_weights`, and `Drawer.oracle()` — the materialised labelled copy priced at
the door share vector, which the package documents as the tests' oracle. The oracles here are my own, written from the
chapter's definitions:

  * my enumerator of the derivations of a grammar by size (as `Derivation` objects), my product of rows `P(τ)`;
  * my automata (coverage, production counter, height window, node counter) as folds over the references, my state
    masses `P_𝒜(R, q)` by the Kleene iteration of their least fixed point, hence my `P(A)`, my class masses `p_k`,
    my conditional rows `P(p|R) Π_i P_𝒜(S_i, c_i) / P_𝒜(R, q)` (VII.46(c));
  * my fibre sum of the reach label (VII.D27, VII.51(a)) node by node;
  * the chart read-off and the fixed point of `oracle.py` for the door share vector (VII.45(a)).

What is checked, clause by clause, on the battery of `tests/grammars.py` (every shape) at random positive charges and
random share vectors (seeded, `rho < 0.9`):

  * VII.45(a) on the oracle copy of every drawer that forms one (windows, coverage, regular mixtures, the quota law,
    the stage law): its rows are proper, strictly positive and subcritical (my mean matrix), its shares are my chart
    read-off of its rows, and at a second random positive charge my read-off prices back (my fixed point) to the same
    rows — one share vector per positive charge;
  * VII.45(b): every draw law puts on each enumerated derivation the mass my formula gives (checked through
    `density`, exactly), the masses sum to at most one and the draws follow them (seeded sampling, 4.5 sigma), and the
    mean size of the draws is the oracle copy's expected size less one (finite);
  * VII.46(a) the stage law at a random class factor, VII.46(b) the forced law (a probability law on the derivations;
    draws at its masses), VII.46(c) the conditional law given acceptance (the oracle rows are my conditional rows, the
    fresh root's row my start law over the accepting states);
  * VII.47: the divergence is `−ln P(A)` (the library's, and my exact relative entropy on the acyclic shape) and the
    rejection draws average `e^{D}`;
  * VII.48: the reach label's density is my fibre sum at budgets 0, 1, 2 (at 0 the law is P), R₀ occurs at least as
    often as under P, the witness W-VII.48 (odds `c` and `c²` at K = 2, one odds `c` at K = 1); the windows'
    conditional laws; the quota law's size law `q`, its odds within a class and its divergence `Σ q_k ln(q_k/p_k)`;
  * VII.49: acceptance is occurrence, refusal of `s → A | B` given both, the conditional law and its cost, and the
    difference from the reach label on the witness;
  * VII.50: the mixture's state masses, start law, normaliser, density and draws, its instances (w ≡ 1 the
    conditional, w = q/p the quota law), top-down and by rejection;
  * VII.51: the density reading and the importance identity (`importance` estimates `𝔼_P f` within 5 sigma), the
    inverse density as the importance weight, `P(A)` times the conditional mean at a conditional law.

"For every" is checked on random instances, not proved. Not checked through the public API: the door share vector of
the reach label and of the forced law (VII.48(a), VII.46(b)), which no public name forms (`Drawer.oracle()` raises
`NotFormed` there; the test records it).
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
from scfg import Derivation, Drawer, NotFormed, Refused
from scfg.structure import Coverage, HeightWindow, NodeCounter, ProductionCounter, acceptance_probability, rejection_sampler

ids = [f.__name__ for f in BATTERY]
SLOW_IN_BATTERY = ("wide",)                    # seven references: the oracle copy's product is large
BATTERY_PARAMS = [pytest.param(f, marks=pytest.mark.slow) if f.__name__ in SLOW_IN_BATTERY else f for f in BATTERY]
DRAWN = ("acyclic", "right_linear", "branching", "mutual")   # the shapes whose draws are also sampled by default
SMALL = [f for f in BATTERY if f.__name__ in ("acyclic", "right_linear", "branching", "mutual", "chain", "costs",
                                              "unit_chain", "epsilon", "parallel", "tangled")]


# ------------------------------------------------------------------------------------------------ my oracles
def with_costs(g, costs):
    """The same grammar with the given cost on each production: the step charge `1 + cost` is then a random positive
    charge of a data family, which a constrained copy carries to its fresh root (VII.D3)."""
    rules = {r: [] for r in g.rules}
    for q, c in zip(g.productions, costs):
        rules[q.rule].append((list(q.body), {"cost": float(c)}))
    return scfg.Grammar(rules, start=g.rules[g.start_index])


def priced(g, seed, spread=1.0):
    """A random positive charge (the step charge on random costs, charge ratios up to 5) and a random share vector,
    re-drawn until rho < 0.9 (equal shares at the unit costs if none)."""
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
        c = counts(g, N + 1)
        if sum(sum(v) for v in c.values()) > cap:
            break
        N += 1
    return N


def derivations(g, N):
    """Every derivation of size at most N, from every rule: {rule: [Derivation, ...]} (my enumerator)."""
    by = {r: [[] for _ in range(N + 1)] for r in g.rules}
    for n in range(1, N + 1):
        for q in g.productions:
            for split in _compositions(n - 1, len(q.refs)):
                for kids in itertools.product(*(by[S][k] for S, k in zip(q.refs, split))):
                    by[q.rule][n].append(Derivation(q, tuple(kids)))
    return {r: [t for lst in by[r] for t in lst] for r in g.rules}


def start_derivations(g, N):
    return derivations(g, N)[g.rules[g.start_index]]


def lib_state(aut, t):
    return aut.step(t.production, [lib_state(aut, c) for c in t.children])


class Spec:
    """My bottom-up automaton as a fold over the references: `finish(p, fold(unit, children))`."""

    def state(self, t):
        a = self.unit
        for c in t.children:
            a = self.combine(a, self.state(c))
        return self.finish(t.production, a)


class MyCoverage(Spec):
    def __init__(self, rules):
        self.rules = tuple(rules)
        self.unit = tuple(False for _ in self.rules)

    def combine(self, a, s):
        return tuple(x or y for x, y in zip(a, s))

    def finish(self, p, a):
        return tuple(x or (p.rule == r) for x, r in zip(a, self.rules))

    def accepts(self, s):
        return all(s)


class MyCounter(Spec):
    def __init__(self, key, cap, lo, hi):
        self.key, self.cap, self.lo, self.hi, self.unit = key, cap, lo, hi, 0

    def combine(self, a, s):
        return min(self.cap, a + s)

    def finish(self, p, a):
        return min(self.cap, a + (p.key == self.key))

    def accepts(self, s):
        return self.lo <= s <= self.hi


class MyHeight(Spec):
    def __init__(self, lo, hi):
        self.lo, self.hi, self.unit = lo, hi, 0

    def combine(self, a, s):
        return "saturated" if "saturated" in (a, s) else max(a, s)

    def finish(self, p, a):
        return "saturated" if a == "saturated" or a + 1 > self.hi else a + 1

    def accepts(self, s):
        return s != "saturated" and self.lo <= s <= self.hi


class MyNodes(Spec):
    def __init__(self, J):
        self.J, self.unit = J, 0

    def combine(self, a, s):
        return min(self.J, a + s)

    def finish(self, p, a):
        return min(self.J, a + 1)

    def accepts(self, s):
        return True


def state_masses(g, P, spec, tol=1e-15, iters=20000):
    """P_𝒜(R, q): my least fixed point, by Kleene iteration from zero over the fold of the references."""
    mass = {r: {} for r in g.rules}
    for _ in range(iters):
        new = {r: defaultdict(float) for r in g.rules}
        for q in g.productions:
            dist = {spec.unit: 1.0}
            for S in q.refs:
                nd = defaultdict(float)
                for a, x in dist.items():
                    for s, y in mass[S].items():
                        nd[spec.combine(a, s)] += x * y
                dist = nd
            for a, x in dist.items():
                new[q.rule][spec.finish(q, a)] += P[q.key] * x
        diff = max((abs(new[r].get(s, 0.0) - mass[r].get(s, 0.0)) for r in g.rules for s in set(new[r]) | set(mass[r])),
                   default=0.0)
        mass = {r: dict(v) for r, v in new.items()}
        if diff < tol:
            return mass
    raise AssertionError("my state masses did not converge")


def accepted_mass(g, mass, spec):
    return sum(x for s, x in mass[g.rules[g.start_index]].items() if spec.accepts(s))


def reach_set(g, target):
    reach, changed = {target}, True
    while changed:
        changed = False
        for q in g.productions:
            if q.rule not in reach and any(c in reach for c in q.refs):
                reach.add(q.rule)
                changed = True
    return reach


def my_reach_ratio(g, P, target, K):
    """VII.D27 / VII.51(a): P^{R₀,K}(τ)/P(τ) as the fibre sum over the labellings, node by node (my reading)."""
    reach = reach_set(g, target)
    rowmass = defaultdict(float)
    for q in g.productions:
        if any(c in reach for c in q.refs):
            rowmass[q.rule] += P[q.key]

    def ratio(t, k):
        if k == 0 or t.rule == target or rowmass[t.rule] == 0.0:
            return 1.0
        E = [j for j, c in enumerate(t.production.refs) if c in reach]
        if not E:
            return 0.0
        return sum(ratio(t.children[j], k - 1) for j in E) / (rowmass[t.rule] * len(E))

    return lambda t: ratio(t, K)


def occurs(t, rule):
    return any(u.rule == rule for u in t.nodes())


# ------------------------------------------------------------------------------------------- shared checks
def check_door(drawer, g, P, spec, mass, weight=lambda s: 1.0, seed=0):
    """VII.45(a) and VII.46 on the oracle copy: my conditional rows, proper / positive / subcritical, and one share
    vector per positive charge (my read-off prices back to the rows). Returns the copy's expected size less one."""
    pr, product = drawer.oracle()
    G = pr.grammar
    Pq = pr.probabilities.array
    assert np.all(Pq > 0)
    assert np.allclose(np.bincount(G.prod_rule, Pq, minlength=len(G.n)), 1.0, atol=1e-10)
    M = O.mean_matrix(G, Pq)
    assert O.rho(M) < 1.0
    # the conditional rows below the root, the start law over the accepting states at the root (VII.46(c), VII.50)
    s = g.rules[g.start_index]
    norm = sum(weight(q) * x for q, x in mass[s].items() if spec.accepts(q))
    for k, q in enumerate(G.productions):
        o = product.origin[q.key]
        if o is None:
            st = product.start_state[q.key]
            want = weight(st) * mass[s][st] / norm
        else:
            src = g.productions[o]
            R, st = product.rule_state[q.rule]
            assert src.rule == R
            want = P[src.key] * math.prod(mass[product.rule_state[c][0]][product.rule_state[c][1]] for c in q.refs)
            want /= mass[R][st]
        assert Pq[k] == pytest.approx(want, rel=1e-7, abs=1e-13), q.key
    # the door share vector: my read-off at the copy's charge is its shares ...
    gam = pr.charge.array
    m = O.read_off(G, gam, Pq)
    assert m is not None
    assert O.rel(pr.shares.array, m) < 1e-7
    # ... and at another positive charge exactly one share vector prices to the same rows (my fixed point)
    rng = np.random.default_rng(seed)
    gam2 = O.random_charge(G, rng, 0.2, 5.0)
    m2 = O.read_off(G, gam2, Pq)
    P2, _ = O.output(G, gam2, m2, O.solve_fixed_point(G, gam2, m2))
    assert O.rel(P2, Pq) < 1e-7
    # VII.45(b): the expected size of the draw law is the copy's expected size less one
    x = np.linalg.solve(np.eye(len(G.n)) - M, np.ones(len(G.n)))
    return float(x[G.start_index]) - 1.0


def check_masses(drawer, ds, P, mass_of, tol=1e-8):
    """VII.45(b), VII.51(a): `density(τ) = Q(τ)/P(τ)` with my Q on every enumerated derivation; Σ Q ≤ 1."""
    total = 0.0
    exact = {}
    for t in ds:
        q = mass_of(t)
        p = prob(t, P)
        ld = drawer.log_density(t)
        if q == 0.0:
            assert ld == -math.inf
        else:
            assert ld == pytest.approx(math.log(q / p), abs=tol), sig(t)
            exact[sig(t)] = q
            total += q
    assert total <= 1.0 + 1e-9
    return exact


def check_draws(drawer, exact, N, n=1500, seed=1, expected_size=None, z=4.5, only=None):
    """Seeded sampling against the exact masses: the likeliest derivations within z sigma; draws of size at most N lie
    in the support; the mean size within 5 standard errors of the expected size. With `only` (the battery shape), the
    sampling runs on the shapes of DRAWN and returns None on the others (their exact checks still run): drawing is the
    one slow step, and every shape's draw law is checked exactly through `density`."""
    if only is not None and only.__name__ not in DRAWN:
        return None
    draws = drawer.draws(n, seed=seed)
    c = Counter(sig(t) for t in draws)
    for t in draws:
        if t.size <= N:
            assert sig(t) in exact, "a draw off the draw law's support"
    for s in sorted(exact, key=exact.get, reverse=True)[:6]:
        q = exact[s]
        assert abs(c[s] / n - q) <= z * math.sqrt(q * (1 - q) / n) + 1.0 / n, (s, c[s] / n, q)
    if expected_size is not None:
        sizes = np.array([t.size for t in draws], dtype=float)
        se = max(sizes.std(), 1e-9) / math.sqrt(n)
        assert abs(sizes.mean() - expected_size) < 5 * se + 1e-9, (sizes.mean(), expected_size)
    return draws


def target_of(g):
    s = g.rules[g.start_index]
    others = [r for r in g.rules if r != s]
    return others[-1] if others else s


def window_cases(g):
    """(name, drawer factory, my automaton, library automaton) for the windows and coverage (VII.48(b), VII.49)."""
    key = g.productions[0].key
    R0 = target_of(g)
    return [
        ("count", lambda d: d.window("count", 1, 2, production=key), MyCounter(key, 3, 1, 2),
         ProductionCounter(key, 3, 1, 2)),
        ("height", lambda d: d.window("height", 2, 4), MyHeight(2, 4), HeightWindow(2, 4)),
        ("coverage", lambda d: d.coverage(R0), MyCoverage([R0]), Coverage(R0)),
    ]


# ------------------------------------------------------- VII.45, VII.46(c), VII.47, VII.48(b), VII.49 on the battery
@pytest.mark.parametrize("make", BATTERY_PARAMS, ids=ids)
def test_conditional_laws_are_draw_laws_through_the_door(make):
    """VII.46(c) at the windows and coverage: P(A), the divergence `−ln P(A)`, the automaton's evaluation, the mass
    `P(τ)/P(A)` on every enumerated accepted derivation and zero elsewhere; the oracle copy is the door (VII.45(a))."""
    p = priced(make(), 11)
    g = p.grammar
    P = rows(p)
    N = choose_N(g, cap=1500, nmax=9)
    ds = start_derivations(g, N)
    ran = 0
    for name, make_drawer, spec, aut in window_cases(g):
        mass = state_masses(g, P, spec)
        pa = accepted_mass(g, mass, spec)
        for t in ds:
            assert aut.accepts(lib_state(aut, t)) == spec.accepts(spec.state(t)), (name, sig(t))
        if pa < 1e-14:
            with pytest.raises(Refused):
                make_drawer(Drawer(p))
            continue
        d = make_drawer(Drawer(p))
        assert d.law.acceptance_probability() == pytest.approx(pa, rel=1e-8), name
        assert acceptance_probability(p, aut) == pytest.approx(pa, rel=1e-8), name
        assert d.law.divergence() == pytest.approx(-math.log(pa), rel=1e-8, abs=1e-12), name
        check_masses(d, ds, P, lambda t: prob(t, P) / pa if spec.accepts(spec.state(t)) else 0.0)
        check_door(d, g, P, spec, mass, seed=ran)
        ran += 1
    assert ran >= 1


@pytest.mark.parametrize("make", [f if f.__name__ in DRAWN else pytest.param(f, marks=pytest.mark.slow)
                                  for f in SMALL if f.__name__ in DRAWN + ("chain", "epsilon")],
                         ids=lambda f: f.__name__)
def test_conditional_draws_follow_the_draw_law(make):
    """VII.45(b), VII.48(b), VII.49(b): draws (top-down, and by rejection for the count window) at the exact masses;
    every draw accepted; the mean size is the oracle copy's expected size less one."""
    p = priced(make(), 12)
    g = p.grammar
    P = rows(p)
    N = choose_N(g, cap=1500, nmax=9)
    ds = start_derivations(g, N)
    for name, make_drawer, spec, aut in window_cases(g):
        mass = state_masses(g, P, spec)
        pa = accepted_mass(g, mass, spec)
        if pa < 1e-3:
            continue
        d = make_drawer(Drawer(p))
        exact = {sig(t): prob(t, P) / pa for t in ds if spec.accepts(spec.state(t))}
        size = check_door(d, g, P, spec, mass)
        draws = check_draws(d, exact, N, expected_size=size)
        assert all(spec.accepts(spec.state(t)) for t in draws)
        if name == "count":
            r = Drawer(p).window("count", 1, 2, production=spec.key, method="rejection")
            check_draws(r, exact, N, seed=2)


def test_divergence_is_the_relative_entropy_and_rejection_costs_its_exponential():
    """VII.47(a): on the acyclic shape (seven derivations) my exact relative entropy of the conditional law from P is
    `−ln P(A)`; VII.47(b): the base draws to the first accepted one average `1/P(A) = e^{D}`."""
    from grammars import acyclic, branching
    p = priced(acyclic(), 13)
    g = p.grammar
    P = rows(p)
    ds = start_derivations(g, 5)
    assert len(ds) == 7
    for spec, d in ((MyCounter(("A", 0), 2, 1, 1), Drawer(p).window("count", 1, 1, production=("A", 0))),
                    (MyCoverage(["B"]), Drawer(p).coverage("B"))):
        pa = sum(prob(t, P) for t in ds if spec.accepts(spec.state(t)))
        kl = sum((prob(t, P) / pa) * math.log(1 / pa) for t in ds if spec.accepts(spec.state(t)))
        assert d.law.divergence() == pytest.approx(kl, rel=1e-10)
        assert kl == pytest.approx(-math.log(pa), rel=1e-12)
    p = priced(branching(), 14)
    g = p.grammar
    P = rows(p)
    aut = HeightWindow(2, 3)
    pa = accepted_mass(g, state_masses(g, P, MyHeight(2, 3)), MyHeight(2, 3))
    D = Drawer(p).window("height", 2, 3).law.divergence()
    draw = rejection_sampler(p, aut, seed=3)
    n = 3000
    k = np.array([draw().draws for _ in range(n)], dtype=float)
    sd = math.sqrt((1 - pa) / pa**2 / n)
    assert abs(k.mean() - math.exp(D)) < 5 * sd
    assert math.exp(D) == pytest.approx(1 / pa, rel=1e-8)


# ------------------------------------------------------------------------------------- VII.46(a): the stage law
def class_masses(g, P, J):
    mass = state_masses(g, P, MyNodes(J))
    return mass[g.rules[g.start_index]], mass


@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_stage_law_is_a_draw_law(make):
    """VII.46(a): the stage law at a random class factor f is drawn with the start law `∝ f(k) p_k` and the base's odds
    within a class (density `f_c / Z`); the oracle copy carries my conditional rows on the counter skeleton."""
    from scfg.sweep.family import Classes, Member
    p = priced(make(), 15)
    g = p.grammar
    P = rows(p)
    J = 4
    pk, mass = class_masses(g, P, J)
    sizes = sorted(k for k, x in pk.items() if x > 1e-300)
    rng = np.random.default_rng(16)
    f = {k: float(np.exp(rng.normal(0, 1))) for k in sizes}
    Z = sum(f[k] * pk[k] for k in sizes)
    member = Member(Classes(J, sizes, mass=[pk[k] for k in sizes], saturated=J in sizes),
                    np.log([f[k] for k in sizes]), math.log(Z))
    d = Drawer(p, member)
    N = choose_N(g, cap=1500, nmax=9)
    ds = start_derivations(g, N)
    spec = MyNodes(J)
    exact = check_masses(d, ds, P, lambda t: f[spec.state(t)] * prob(t, P) / Z)
    size = check_door(d, g, P, spec, mass, weight=lambda k: f.get(k, 0.0))
    draws = check_draws(d, exact, N, expected_size=size, only=make)
    c = Counter(spec.state(t) for t in draws or ())
    for k in sizes if draws else ():
        pi = f[k] * pk[k] / Z
        assert abs(c[k] / len(draws) - pi) <= 4.5 * math.sqrt(pi * (1 - pi) / len(draws)) + 1e-9


# ------------------------------------------------------------------------------------- VII.46(b): the forced law
@pytest.mark.parametrize("text, L, w, N", [('S -> "a" S | "b"', (2,), (2,), 40),
                                           ('S -> "a" S | "b" S | "c"', (1,), (3,), 9),
                                           ('A -> "a" B | "x"\nB -> "b" A | "y"', (2,), (2,), 40)])
def test_forced_law_is_a_probability_law_on_the_derivations(text, L, w, N):
    """VII.46(b), VII.45(b): the forced law of a Laps setting is a probability law on the caller's derivations (its
    masses over my enumeration sum to one up to a geometric tail), its draws follow its masses, and its density is
    the mass over P. Its door share vector is formed by no public name (`oracle()` raises)."""
    from scfg.sweep.laps import ForcedLaw, Ranges
    p = priced(scfg.Grammar.from_text(text), 17)
    g = p.grammar
    P = rows(p)
    fl = ForcedLaw(p, Ranges(L, w))
    d = Drawer(p, fl)
    ds = start_derivations(g, N)
    exact = {}
    for t in ds:
        lm = fl.log_mass(t)
        if lm > -math.inf:
            exact[sig(t)] = math.exp(lm)
            assert d.log_density(t) == pytest.approx(lm - math.log(prob(t, P)), abs=1e-9)
    total = sum(exact.values())
    assert total <= 1 + 1e-9
    if len(ds) == N:                                  # one derivation per size: the enumeration leaves a tiny tail
        assert total > 1 - 1e-6, total
    check_draws(d, exact, N)
    with pytest.raises(NotFormed):
        d.oracle()


# ------------------------------------------------------------------------- VII.48(a): the reach label
@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_reach_label_density_is_my_fibre_sum(make):
    """VII.48(a), VII.51(a): at budgets 0, 1, 2 the reach-label law's density is my fibre sum on every enumerated
    derivation (at K = 0 it is one: the law is P); its masses sum to at most one; draws follow them; R₀ occurs at
    least as often as under P."""
    p = priced(make(), 18)
    g = p.grammar
    P = rows(p)
    R0 = target_of(g)
    N = choose_N(g, cap=1500, nmax=9)
    ds = start_derivations(g, N)
    p_occ = accepted_mass(g, state_masses(g, P, MyCoverage([R0])), MyCoverage([R0]))
    for K in (0, 1, 2):
        d = Drawer(p).reach(R0, K)
        ratio = my_reach_ratio(g, P, R0, K)
        exact = check_masses(d, ds, P, lambda t: prob(t, P) * ratio(t))
        if K == 0:
            assert all(d.log_density(t) == pytest.approx(0.0, abs=1e-12) for t in ds)
        draws = check_draws(d, exact, N, seed=K + 1, only=make)
        if draws is None:
            continue
        f = np.mean([occurs(t, R0) for t in draws])
        assert f >= p_occ - 4.5 * math.sqrt(p_occ * (1 - p_occ) / len(draws)) - 1e-9, (K, f, p_occ)
    with pytest.raises(NotFormed):
        Drawer(p).reach(R0, 2).oracle()


def test_reach_label_witness_two_odds():
    """W-VII.48: on `S → ⟨S⟩⟨S⟩ | ⟨R₀⟩ | a`, `R₀ → a`, at K = 2 the reach-label law has the odds `c` on `S → R₀ → a`
    and `c²` on `S → (S → R₀ → a)(S → R₀ → a)` against P, `c = 1/(1 − P(a)) > 1`: not a conditional of P. At K = 1 it is P
    given "the root's production lies in the reach row": one odds `c`."""
    g = scfg.Grammar.from_text('S -> S S | R | "a"\nR -> "a"')
    for p in (g.price(charge=scfg.UnitCharge()), priced(g, 19)):
        g = p.grammar
        P = rows(p)
        c = 1 / (1 - P[("S", 2)])
        leaf_R = Derivation(g.production("R", 0))
        t1 = Derivation(g.production("S", 1), (leaf_R,))
        t2 = Derivation(g.production("S", 0), (t1, t1))
        d2 = Drawer(p).reach("R", 2)
        assert d2.density(t1) == pytest.approx(c, rel=1e-10)
        assert d2.density(t2) == pytest.approx(c * c, rel=1e-10)
        assert d2.density(t1) != pytest.approx(d2.density(t2), rel=1e-6)
        d1 = Drawer(p).reach("R", 1)
        assert d1.density(t1) == pytest.approx(c, rel=1e-10)
        assert d1.density(t2) == pytest.approx(c, rel=1e-10)
        # VII.49(c): the coverage conditional has one odds 1/P(R occurs) on both
        cov = Drawer(p).coverage("R")
        assert cov.density(t1) == pytest.approx(cov.density(t2), rel=1e-12)


# -------------------------------------------------------------------------------- VII.48(c): the quota law
@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_quota_law(make):
    """VII.48(c), VII.50(c): the quota law's size law is q exactly (zero quotas never drawn), its density is
    `q_k / p_k` (the base's odds within each class), its divergence `Σ q_k ln(q_k / p_k)`; the regular mixture by the
    node counter at `w = q/p` has the start law q; the oracle copy carries the conditional rows at the start law q."""
    p = priced(make(), 20)
    g = p.grammar
    P = rows(p)
    J = 4
    pk, mass = class_masses(g, P, J)
    pos = [k for k in range(1, J + 1) if pk.get(k, 0.0) > 1e-300]
    rng = np.random.default_rng(21)
    q = np.zeros(J)
    q[[k - 1 for k in pos]] = rng.dirichlet(np.ones(len(pos)))
    if len(pos) >= 2:
        q[pos[0] - 1] = 0.0                               # a zero quota on a class of positive base mass
        q /= q.sum()
    d = Drawer(p).quota(list(q))
    spec = MyNodes(J)
    want_kl = sum(q[k - 1] * math.log(q[k - 1] / pk[k]) for k in pos if q[k - 1] > 0)
    assert d.law.relative_entropy == pytest.approx(want_kl, rel=1e-8, abs=1e-12)
    N = choose_N(g, cap=1500, nmax=9)
    ds = start_derivations(g, N)
    exact = check_masses(d, ds, P, lambda t: q[spec.state(t) - 1] / pk[spec.state(t)] * prob(t, P))
    size = check_door(d, g, P, spec, mass, weight=lambda k: q[k - 1] / pk[k] if pk.get(k, 0.0) > 0 else 0.0)
    draws = check_draws(d, exact, N, expected_size=size, only=make)
    c = Counter(spec.state(t) for t in draws or ())
    for k in range(1, J + 1) if draws else ():
        if q[k - 1] == 0.0:
            assert c[k] == 0
        else:
            assert abs(c[k] / len(draws) - q[k - 1]) <= 4.5 * math.sqrt(q[k - 1] * (1 - q[k - 1]) / len(draws))
    mix = Drawer(p).mixture(NodeCounter(J), {k: (q[k - 1] / pk[k] if k in pos else 0.0) for k in range(1, J + 1)})
    sl = mix.law.start_law()
    for k in range(1, J + 1):
        assert float(sl.get(k, 0.0)) == pytest.approx(q[k - 1], abs=1e-10)


# ----------------------------------------------------------------------------------------- VII.49: coverage
@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_coverage_conditioning(make):
    """VII.49(a),(b): acceptance by the coverage automaton is occurrence (one rule, and a set of two by the product);
    the conditional law has the mass `P(τ)/P(occurs)` and the cost `−ln P(occurs)`; every draw uses the rule(s)."""
    p = priced(make(), 22)
    g = p.grammar
    P = rows(p)
    N = choose_N(g, cap=1500, nmax=9)
    ds = start_derivations(g, N)
    s = g.rules[g.start_index]
    sets = [[target_of(g)]] + ([[r for r in g.rules if r != s][:2]] if len(g.rules) >= 3 else [])
    for rules_ in sets:
        aut = Coverage(rules_ if len(rules_) > 1 else rules_[0])
        for t in ds:
            assert aut.accepts(lib_state(aut, t)) == all(occurs(t, r) for r in rules_)
        spec = MyCoverage(rules_)
        mass = state_masses(g, P, spec)
        pa = accepted_mass(g, mass, spec)
        if pa < 1e-14:
            with pytest.raises(Refused):
                Drawer(p).coverage(rules_)
            continue
        d = Drawer(p).coverage(rules_ if len(rules_) > 1 else rules_[0])
        assert d.law.divergence() == pytest.approx(-math.log(pa), rel=1e-8, abs=1e-12)
        exact = check_masses(d, ds, P, lambda t: prob(t, P) / pa if spec.accepts(spec.state(t)) else 0.0)
        draws = check_draws(d, exact, N, seed=5, only=make)
        assert all(all(occurs(t, r) for r in rules_) for t in draws or ())


def test_coverage_of_a_set_refused_when_no_derivation_uses_all():
    """VII.49(a): `s → ⟨A⟩ | ⟨B⟩` with the set {A, B} is refused; each rule alone is not (it is reachable)."""
    g = scfg.Grammar.from_text('s -> A | B\nA -> "a"\nB -> "b"')
    p = g.price()
    with pytest.raises(Refused):
        Drawer(p).coverage(["A", "B"])
    for r in ("A", "B"):
        assert Drawer(p).coverage(r).law.divergence() == pytest.approx(math.log(2), rel=1e-10)


# ------------------------------------------------------------------------------------ VII.50: the regular mixture
@pytest.mark.parametrize("make", SMALL, ids=lambda f: f.__name__)
def test_regular_mixture(make):
    """VII.50(a),(b): the mixture's state masses `P_𝒜(s, q)`, start law `π(q) ∝ w(q) P_𝒜(s, q)`, normaliser, density
    `w(q)/Σ w P_𝒜` and draws (top-down and by rejection) — for the node counter and a production counter at random
    factors; (c): at `w ≡ 1` it is the conditional law given acceptance (density `1/P(A)`)."""
    p = priced(make(), 23)
    g = p.grammar
    P = rows(p)
    N = choose_N(g, cap=1500, nmax=9)
    ds = start_derivations(g, N)
    s = g.rules[g.start_index]
    key = g.productions[0].key
    rng = np.random.default_rng(24)
    for spec, aut in ((MyNodes(4), NodeCounter(4)), (MyCounter(key, 3, 0, 2), ProductionCounter(key, 3, 0, 2))):
        mass = state_masses(g, P, spec)
        acc = [q for q in aut.states if aut.accepts(q)]
        w = {q: float(np.exp(rng.normal(0, 1))) for q in acc}
        norm = sum(w[q] * mass[s].get(q, 0.0) for q in acc)
        d = Drawer(p).mixture(aut, w)
        sm, sl = d.law.state_mass(), d.law.start_law()
        for q in aut.states:
            assert float(sm.get(q, 0.0)) == pytest.approx(mass[s].get(q, 0.0), rel=1e-8, abs=1e-14)
            want = w.get(q, 0.0) * mass[s].get(q, 0.0) / norm
            assert float(sl.get(q, 0.0)) == pytest.approx(want, rel=1e-8, abs=1e-14)
        assert d.law.log_normaliser() == pytest.approx(math.log(norm), rel=1e-9, abs=1e-12)
        exact = check_masses(d, ds, P, lambda t: w.get(spec.state(t), 0.0) * prob(t, P) / norm)
        size = check_door(d, g, P, spec, mass, weight=lambda q: w.get(q, 0.0))
        check_draws(d, exact, N, expected_size=size, only=make)
        check_draws(Drawer(p).mixture(aut, w, method="rejection"), exact, N, seed=7, only=make)
        one = Drawer(p).mixture(aut, dict.fromkeys(acc, 1.0))
        pa = sum(mass[s].get(q, 0.0) for q in acc)
        for t in ds[:50]:
            if aut.accepts(lib_state(aut, t)):
                assert one.density(t) == pytest.approx(1 / pa, rel=1e-8)


# --------------------------------------------------------------------- VII.51: density reading, importance identity
def test_density_reading_and_importance_identity():
    """VII.51(a)-(c): `importance_weights = 1/density`; `importance(f, draws)` estimates `𝔼_P f` within 5 standard
    errors for f supported where Q > 0 (coverage and the reach label: f supported on "R occurs"; the quota law and the
    mixture: every f); at a conditional law the estimate of `f·1_A` is `P(A)` times the conditional mean."""
    from grammars import mutual
    p = priced(mutual(), 25)
    g = p.grammar
    P = rows(p)
    R0 = "B"
    J = 4
    pk, _ = class_masses(g, P, J)
    small = start_derivations(g, 6)

    def f_small(t):
        return float(t.size <= 6)

    def f_occ(t):
        return float(t.size <= 6 and occurs(t, R0))

    exact_small = sum(prob(t, P) for t in small)
    exact_occ = sum(prob(t, P) for t in small if occurs(t, R0))
    drawers = [(Drawer(p).coverage(R0), f_occ, exact_occ),
               (Drawer(p).reach(R0, 2), f_occ, exact_occ),
               (Drawer(p).quota([0.4, 0.3, 0.2, 0.1]), f_small, exact_small),
               (Drawer(p).mixture(NodeCounter(J), {1: 1.0, 2: 3.0, 3: 0.5, 4: 2.0}), f_small, exact_small)]
    for k, (d, f, want) in enumerate(drawers):
        draws = d.draws(3000, seed=30 + k)
        wts = d.importance_weights(draws)
        dens = np.array([d.density(t) for t in draws])
        assert np.allclose(wts * dens, 1.0, rtol=1e-9)
        vals = np.array([f(t) for t in draws]) * wts
        est = d.importance(f, draws)
        assert est == pytest.approx(vals.mean(), rel=1e-9)
        se = max(vals.std(), 1e-12) / math.sqrt(len(draws))
        assert abs(est - want) < 5 * se, (k, est, want)
    cov = Drawer(p).coverage(R0)
    pa = cov.law.acceptance_probability()
    draws = cov.draws(500, seed=40)
    assert np.allclose(cov.importance_weights(draws), pa, rtol=1e-9)
    assert cov.importance(f_occ, draws) == pytest.approx(pa * np.mean([f_occ(t) for t in draws]), rel=1e-9)


# ------------------------------------------------------------------ VII.52's witness: a window at the caller's odds
def test_window_at_the_callers_own_odds_witness():
    """VII.52 witness: `S → ⟨S⟩⟨S⟩ | ε` at Q = (1/2, 1/2) (critical), window [1, 5]: the sizes 1, 3, 5 get 8/11, 2/11,
    1/11 (each size-5 derivation 1/22), at every size target of the recast (the factor undoes the tilt)."""
    g = scfg.Grammar.from_text("S -> S S | ε")
    table = {"S": [0.5, 0.5]}
    want = {1: 8 / 11, 3: 2 / 11, 5: 1 / 11}
    n = 2500
    for target in (None, 7.0):
        d = Drawer.window_own_odds(g, table, 1, 5, target=target)
        draws = d.draws(n, seed=9)
        c = Counter(t.size for t in draws)
        assert set(c) <= {1, 3, 5}
        for k, q in want.items():
            assert abs(c[k] / n - q) <= 4.5 * math.sqrt(q * (1 - q) / n)
        c5 = Counter(sig(t) for t in draws if t.size == 5)
        assert len(c5) == 2
        for v in c5.values():
            assert abs(v / n - 1 / 22) <= 4.5 * math.sqrt((1 / 22) * (21 / 22) / n)
