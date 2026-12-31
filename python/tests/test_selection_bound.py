"""The selection bound and the explicit ceiling: `moves.mixing.selection_bound` (policy iteration,
against brute force over all selections) and `ceiling_bound`, against I.19(a)–(d) and III.15(a), (b)."""

import itertools

import numpy as np
import pytest

import scfg
from grammars import BATTERY, branching, mutual
from scfg.moves.mixing import ceiling_bound, selection_bound


def random_shares(g, rng, spread=1.0):
    w = np.exp(rng.normal(0.0, spread, len(g.productions)))
    return w * g.n[g.prod_rule] / np.bincount(g.prod_rule, w)[g.prod_rule]


def brute_selection_bound(g, m):
    C = g.C
    options = [np.flatnonzero(C[p] > 0) for p in range(len(g.productions))]
    best = 0.0
    for sel in itertools.product(*[o if len(o) else [-1] for o in options]):
        E = np.zeros((len(g.rules), len(g.rules)))
        for p, s in enumerate(sel):
            if s >= 0:
                E[g.prod_rule[p], s] += m[p] / g.n[g.prod_rule[p]]
        best = max(best, float(np.max(np.abs(np.linalg.eigvals(E)))))
    return best


def brute_witness_share(g, m):
    depth = np.zeros(len(g.rules), int)  # productive depth (I.D1), my own layering
    stage = 0
    while np.any(depth == 0):
        stage += 1
        done = depth > 0
        new = [g.prod_rule[p] for p in range(len(g.productions))
               if depth[g.prod_rule[p]] == 0 and np.all(done[np.flatnonzero(g.C[p] > 0)])]
        depth[new] = stage
    best = np.zeros(len(g.rules))
    for p in range(len(g.productions)):
        r = g.prod_rule[p]
        if np.all(depth[np.flatnonzero(g.C[p] > 0)] < depth[r]):
            best[r] = max(best[r], m[p] / g.n[r])
    return float(best.min())


@pytest.mark.parametrize("make", BATTERY)
def test_policy_iteration_finds_the_best_selection(make):
    """I.D15: ρ_sel = max over selections of ρ(E_{sel,m}); the policy iteration's value equals brute force where
    the selections are few, and its Collatz–Wielandt upper end brackets it."""
    g = make()
    rng = np.random.default_rng(0)
    for m in (np.ones(len(g.productions)), random_shares(g, rng), random_shares(g, rng, 3.0)):
        sb = selection_bound(g, m)
        assert sb.value <= sb.upper * (1 + 1e-12) + 1e-15
        count = np.prod([max(1, int(np.sum(g.C[p] > 0))) for p in range(len(g.productions))])
        if count <= 20000:
            assert sb.value == pytest.approx(brute_selection_bound(g, m), rel=1e-9, abs=1e-12)
        assert sb.upper - sb.value <= 1e-6
        for key, rule in sb.selection.items():
            assert g.C[g.production_positions[key], g.rule_positions[rule]] > 0


@pytest.mark.parametrize("make", BATTERY)
def test_charge_ceiling_at_every_charge(make):
    """I.19(a), (b): at fixed shares every charge gives ρ(M_{γ,m}) ≤ ρ_sel(G, m) < 1 (charges from 1e-3 to 1e3);
    III.15(a): ρ_sel(G, m) and every ρ(M_{γ,m}) are at most (1 − (m^wit_m)^{|V|})^{1/|V|}."""
    g = make()
    rng = np.random.default_rng(1)
    for m in (None, random_shares(g, rng)):
        sb = selection_bound(g, m)
        cb = ceiling_bound(g, m)
        assert sb.value < 1 and sb.upper < 1
        assert sb.upper <= cb.bound * (1 + 1e-12) + 1e-15
        for _ in range(4):
            gamma = np.exp(rng.uniform(np.log(1e-3), np.log(1e3), len(g.productions)))
            p = g.price(charge=gamma, shares=m)
            assert p.spectral_radius() <= sb.upper * (1 + 1e-9) + 1e-12
            assert p.spectral_radius() <= cb.bound * (1 + 1e-9) + 1e-12


@pytest.mark.parametrize("make", BATTERY)
def test_witness_share_and_the_skeleton_constant(make):
    """III.D11: m^wit is the best witness choice's least m_p/n_R (my own brute force); III.15(b): at equal shares
    m^wit ≥ 1/n_max and the bound is at most (1 − n_max^{−|V|})^{1/|V|}, a constant of the skeleton."""
    g = make()
    rng = np.random.default_rng(2)
    m = random_shares(g, rng)
    assert ceiling_bound(g, m).witness_share == pytest.approx(brute_witness_share(g, m), rel=1e-12)
    cb = ceiling_bound(g)
    nmax, V = int(g.n.max()), len(g.rules)
    assert cb.witness_share >= 1 / nmax - 1e-15
    assert cb.rules == V
    assert cb.bound <= (1 - nmax ** (-V)) ** (1 / V) + 1e-15


@pytest.mark.parametrize("make", [m for m in BATTERY if m.__name__ != "acyclic"])
def test_selection_bound_not_bounded_away_from_one(make):
    """I.19(c): with a cyclic component, shares on the stays of a cycle tending to the production counts drive
    ρ_sel(G, m) to one."""
    g = make()
    comp = next(c for c in g.condensation if c.cyclic)
    inside = np.zeros(len(g.rules), bool)
    inside[list(comp.rules)] = True
    for eps in (1e-1, 1e-3, 1e-6):
        w = np.full(len(g.productions), eps)
        for r in comp.rules:
            prods = np.flatnonzero(g.prod_rule == r)
            stay = next(p for p in prods if np.any(g.C[p][inside] > 0))
            w[stay] = 1.0
        m = w * g.n[g.prod_rule] / np.bincount(g.prod_rule, w)[g.prod_rule]
        assert selection_bound(g, m).value >= 1 - 3 * eps * g.n.max()


def test_selection_bound_reads_only_the_referenced_sets():
    """I.19(d): ρ_sel reads the production counts, the shares and the referenced sets only — the same skeleton
    with multiplicities changed (`S -> S S | ""` against `S -> S | ""`, `A -> A A B | ...`) has the same ρ_sel."""
    pairs = [('S -> S S | ""', 'S -> S | ""'),
             ('A -> A A B | "a"\nB -> B A | "b"', 'A -> A B | "a"\nB -> B B A A | "b"')]
    rng = np.random.default_rng(3)
    for one, two in pairs:
        g, h = scfg.Grammar.from_text(one), scfg.Grammar.from_text(two)
        m = random_shares(g, rng)
        assert selection_bound(g, m).value == pytest.approx(selection_bound(h, m).value, rel=1e-12)


def test_selection_bound_takes_a_pricing_and_names():
    """The shares may be a pricing (its share vector) or `{rule: [...]}`; the equal-share default is m ≡ 1."""
    g = mutual()
    p = g.price()
    assert selection_bound(g, p).value == pytest.approx(selection_bound(g).value)
    named = {r: [1.0] * int(g.n[i]) for i, r in enumerate(g.rules)}
    assert selection_bound(g, named).value == pytest.approx(selection_bound(g).value)
    assert selection_bound(branching()).value == pytest.approx(0.5)  # S -> S S | "": E = (1/2), the self-loop
