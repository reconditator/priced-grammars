"""G1 — the charged operator has exactly one nonnegative fixed point.

Guarantee G1 (quoted):

    "The charged operator at any share vector has exactly one nonnegative fixed point; it is strictly positive and
    every fair iteration from any nonnegative start converges to it; off the productive set the iteration from zero
    diverges, and the stopping rule at any tolerance in `(0, γ_min)` never falsely stops."

Checked on every shape of the battery at random positive charges (ratios 1e-3..1e3) and random share
vectors (seeded). "Exactly one" and "every fair iteration" are universally quantified: they are checked
on many random starts and many random fair schedules, never proved. The oracle is `oracle.py`
(its own Picard + Newton solve of Phi = n_R / sum_p m_p / γ_x(p)).

The stopping rule ("never falsely stops", I.10(d)) is public (`scfg.solve.stopping_rule`, `fair_iteration`) and is
tested in `test_g10_solver.py` against my own stopping rule. The gate half of "off the productive set" is tested at the
gate (`NotProductive`) and the divergence of the iteration from 0 by my own operator `oracle.phi` on the
skeletons of two refused grammars, built by hand (the gate refuses them, so the library has no object to run).
"""

import numpy as np
import oracle as O
import pytest

import scfg
from scfg.operator import System, operator

SEEDS = range(4)


def instance(g, seed, spread=1.5):
    rng = np.random.default_rng(1000 + seed)
    return O.random_charge(g, rng), O.random_shares(g, rng, spread)


@pytest.mark.parametrize("seed", SEEDS)
def test_library_expected_charge_is_a_fixed_point_strictly_positive(grammar, seed):
    g = grammar
    gamma, m = instance(g, seed)
    p = g.price(charge=gamma, shares=m)
    gbar = p.solved_charge.array
    assert np.all(gbar > 0) and np.all(np.isfinite(gbar))
    assert O.rel(O.phi(g, gamma, m, gbar), gbar) < 1e-10          # Phi(Γ̄) = Γ̄, by my Phi
    assert gbar.min() >= gamma.min() * (1 - 1e-12)             # floor: Γ̄ >= least charge γ_min


@pytest.mark.parametrize("seed", SEEDS)
def test_library_expected_charge_equals_independent_solution(grammar, seed):
    g = grammar
    gamma, m = instance(g, seed)
    gbar = g.price(charge=gamma, shares=m).solved_charge.array
    assert O.rel(gbar, O.solve_fixed_point(g, gamma, m)) < 1e-9


def test_step_charge_default_is_one_plus_cost(grammar):
    g = grammar
    p = g.price()
    assert O.rel(p.charge.array, 1.0 + g.cost) < 1e-15
    assert O.rel(p.solved_charge.array, O.solve_fixed_point(g, 1.0 + g.cost, np.ones(len(g.cost)))) < 1e-9


@pytest.mark.parametrize("seed", SEEDS)
def test_iteration_from_zero_is_monotone_increasing_and_converges(grammar, seed):
    g = grammar
    gamma, m = instance(g, seed)
    gbar = g.price(charge=gamma, shares=m).solved_charge.array
    x = np.zeros(len(g.n))
    for _ in range(60):
        y = O.phi(g, gamma, m, x)
        assert np.all(y >= x * (1 - 1e-15))                  # monotone from below
        assert np.all(y <= gbar * (1 + 1e-12))                  # never exceeds the fixed point
        x = y
    for _ in range(100000):
        y = O.phi(g, gamma, m, x)
        if np.max(np.abs(y - x) / y) < 1e-15:
            break
        x = y
    assert np.all(x <= gbar * (1 + 1e-12))                      # never overshoots
    assert O.rel(x, gbar) < 1e-6                                  # converges to Γ̄ (I.10(c), from zero)


@pytest.mark.parametrize("seed", SEEDS)
def test_fair_iteration_from_dominating_and_random_starts_reaches_the_same_point(grammar, seed):
    """Random start (not only dominating) and a random fair schedule (Gauss-Seidel in random order, every
    rule updated infinitely often) converge to the one fixed point; polish by Newton to compare tightly."""
    g = grammar
    gamma, m = instance(g, seed)
    gbar = g.price(charge=gamma, shares=m).solved_charge.array
    rng = np.random.default_rng(77 + seed)
    nR = len(g.n)
    starts = [gbar * 2.0, gbar * 1e3, np.full(nR, 1e6), log_start(rng, nR, gbar), log_start(rng, nR, gbar)]
    for x0 in starts:
        x = x0.copy()
        for epoch in range(20000):
            order = rng.permutation(nR)
            for r in order:                                   # asynchronous, one rule at a time
                idx = np.flatnonzero(g.prod_rule == r)
                gamma_x = gamma[idx] + g.C[idx] @ x
                x[r] = g.n[r] / np.sum(m[idx] / gamma_x)
            if np.max(np.abs(O.phi(g, gamma, m, x) - x) / x) < 1e-13:
                break
        assert O.rel(x, gbar) < 1e-8


def log_start(rng, nR, gbar):
    return gbar * np.exp(rng.uniform(-3, 5, nR))


@pytest.mark.parametrize("seed", range(3))
def test_no_second_nonnegative_fixed_point(grammar, seed):
    """Uniqueness, checked as: Newton (my own) from random nonnegative starts, including starts far from Γ̄
    and near 0, only ever lands on Γ̄; and no random nonnegative point other than Γ̄ has Phi(x) = x."""
    g = grammar
    gamma, m = instance(g, seed)
    gbar = g.price(charge=gamma, shares=m).solved_charge.array
    rng = np.random.default_rng(5 + seed)
    nR = len(g.n)
    for _ in range(6):
        x = gbar * np.exp(rng.uniform(-6, 6, nR))
        for _ in range(500):
            gamma_x = O.through_of(g, gamma, x)
            s = np.bincount(g.prod_rule, m / gamma_x, minlength=nR)
            F = g.n / s - x
            coef = (m / gamma_x ** 2)[:, None] * g.C
            D = np.zeros((nR, nR))
            np.add.at(D, g.prod_rule, coef)
            D *= (g.n / s ** 2)[:, None]
            if np.max(np.abs(F) / x) < 1e-13:
                break
            trial = x + np.linalg.solve(np.eye(nR) - D, F)
            x = trial if np.all(trial > 0) else O.phi(g, gamma, m, x)   # safeguard: Picard step
        assert O.rel(x, gbar) < 1e-8
    # random points: Phi(x) = x only at Γ̄
    for _ in range(200):
        x = gbar * np.exp(rng.normal(0, 0.3, nR))
        if np.max(np.abs(x - gbar) / gbar) > 1e-3:
            assert np.max(np.abs(O.phi(g, gamma, m, x) - x) / x) > 1e-6


def test_warm_start_from_a_dominating_point_gives_the_same_pricing(grammar):
    g = grammar
    rng = np.random.default_rng(9)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng)
    ref = g.price(charge=gamma, shares=m)
    for scale in (1.0, 3.0, 1e4):
        try:
            q = g.price(charge=gamma, shares=m, warm_start=ref.solved_charge.array * scale)
        except TypeError:                                     # the accepted type of warm_start is undocumented
            q = g.price(charge=gamma, shares=m, warm_start=ref.solved_charge * scale)
        assert O.rel(q.solved_charge.array, ref.solved_charge.array) < 1e-9


def test_extreme_charge_ratios_still_have_exactly_the_one_fixed_point(grammar):
    g = grammar
    rng = np.random.default_rng(31)
    gamma = O.random_charge(g, rng, 1e-6, 1e6)
    m = O.random_shares(g, rng, 2.0)
    gbar = g.price(charge=gamma, shares=m).solved_charge.array
    assert O.rel(O.phi(g, gamma, m, gbar), gbar) < 1e-9
    assert O.rel(gbar, O.solve_fixed_point(g, gamma, m)) < 1e-8


# ----------------------------------------------------------------------------- off the productive set
UNPRODUCTIVE = [
    'S -> A | "b"\nA -> A "x"',
    'S -> A\nA -> B "x"\nB -> A "y"',
    'S -> "a" | A B\nA -> "a"\nB -> B B',
]


@pytest.mark.parametrize("text", UNPRODUCTIVE)
def test_gate_refuses_non_productive_grammars(text):
    with pytest.raises(scfg.NotProductive):
        scfg.Grammar.from_text(text)


def _skeleton(n, prod_rule, C):
    """The numerical views `oracle.phi` reads (`n`, `prod_rule`, `C`) of a skeleton the gate refuses."""
    from types import SimpleNamespace

    return SimpleNamespace(n=np.asarray(n, dtype=float), prod_rule=np.asarray(prod_rule), C=np.asarray(C, dtype=float))


@pytest.mark.parametrize("which", [0, 1])
def test_iteration_from_zero_diverges_on_a_non_productive_skeleton(which):
    """The phenomenon behind the gate, on the charged operator itself (`scfg.operator.operator`) at the skeletons of the first
    two refused grammars above, built by hand from their production counts and reference counts (the gate refuses
    them, so no `Grammar` exists): from zero the iterates of the non-productive rules grow without bound (by at
    least the least charge per sweep: no finite fixed point), while the productive rules stay bounded."""
    if which == 0:  # S -> A | "b" ; A -> A "x"     rules (S, A), productions S->A, S->b, A->A
        g = _skeleton([2, 1], [0, 0, 1], [[0, 1], [0, 0], [0, 1]])
        dead = [1]
    else:           # S -> A ; A -> B "x" ; B -> A "y"   rules (S, A, B)
        g = _skeleton([1, 1, 1], [0, 1, 2], [[0, 1, 0], [0, 0, 1], [0, 1, 0]])
        dead = [0, 1, 2]
    rng = np.random.default_rng(3 + which)
    gamma = O.log_uniform(rng, len(g.prod_rule), 0.1, 10.0)
    m = np.ones(len(g.prod_rule))
    system = System(gamma, np.asarray(g.C, dtype=float), m, np.asarray(g.n, dtype=float), np.asarray(g.prod_rule))
    x = np.zeros(len(g.n))
    for k in range(1, 2001):
        y = operator(system, x)                                     # the package's operator
        assert np.all(y >= x)                                       # monotone from zero
        x = y
    assert np.all(x[dead] >= 1000 * gamma.min())                    # unbounded: grows linearly in the sweeps
    y = O.phi(g, gamma, m, x)                                       # and mine agrees at the end
    assert np.allclose(operator(system, x), y, rtol=1e-12)
    assert np.all(y[dead] - x[dead] >= 0.5 * gamma.min())           # and is still growing: no fixed point
    if which == 0:
        assert x[0] < 2 * gamma[1]                                  # S is productive: bounded by its exit (2 / (1/γ_b))


# The stopping rule (tolerance in (0, γ_min), never a false stop) is tested in test_g10_solver.py (scfg.solve.stopping_rule).
