"""G5 — rescaling the charge.

Guarantee G5 (quoted):

    "Rescaling the charge by `c > 0` rescales `Γ̄` and every solver iterate by `c` (tolerances alike) and
    leaves the pricing output, the mean matrix and the chart unchanged; every positive charge can be written as
    a step charge up to scale (one family's accounting among those a caller may bring)."

Clauses and checks (every shape of the battery, random charges 1e-3..1e3 and random shares, scales
c in 1e-6..1e6 plus exact powers of two):
  * Γ̄(c*gamma) = c Γ̄(gamma) (library vs library, and vs the oracle);
  * Γ̄(·) scales by c; P, M, rho unchanged; the shares carried unchanged;
  * the chart is unchanged: importing the pricing output at charge c*gamma returns the same shares;
  * "every positive charge is a step charge up to scale": gamma = c (1 + cost') with c = min gamma and
    cost' = gamma/c - 1 >= 0, and the library's pricing at gamma equals c times the pricing of the step
    family on a grammar whose production costs are cost';
  * "every solver iterate by c (tolerances alike)": the solver's work is scale-free: at a power-of-two
    scaling (exact in floating point) the iteration counts reported in `solution` (epochs, newton_steps)
    are identical. Only the reported counts are visible through the public API; the iterates themselves
    are not exposed, so this is the observable form of the clause.
"""

import numpy as np
import oracle as O
import pytest

import scfg


def pricing(g, gamma, m):
    return g.price(charge=gamma, shares=m)


@pytest.mark.parametrize("c", [1e-6, 1e-3, 0.37, 2.0, 1e3, 1e6])
def test_expected_charge_scales_and_the_pricing_output_does_not(grammar, c):
    g = grammar
    rng = np.random.default_rng(8)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 1.5)
    a, b = pricing(g, gamma, m), pricing(g, c * gamma, m)
    assert O.rel(b.solved_charge.array, c * a.solved_charge.array) < 1e-9
    assert O.rel(b.solved_charge_through.array, c * a.solved_charge_through.array) < 1e-9
    assert O.rel(b.probabilities.array, a.probabilities.array) < 1e-9
    assert np.allclose(b.mean_matrix(), a.mean_matrix(), rtol=1e-9, atol=1e-12)
    assert b.spectral_radius() == pytest.approx(a.spectral_radius(), abs=1e-10)
    assert np.array_equal(b.shares.array, a.shares.array)
    assert O.rel(b.solved_charge.array, O.solve_fixed_point(g, c * gamma, m)) < 1e-8     # and the oracle


def test_rescaled_unit_and_step_charges(grammar):
    g = grammar
    a = g.price()
    b = g.price(charge=7.5 * (1.0 + g.cost))
    assert O.rel(b.solved_charge.array, 7.5 * a.solved_charge.array) < 1e-9
    assert O.rel(b.probabilities.array, a.probabilities.array) < 1e-9


def test_chart_is_unchanged_by_rescaling(grammar):
    """Import the same law at gamma and at c*gamma: the same share vector (I.18, I.27(c))."""
    g = grammar
    rng = np.random.default_rng(12)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 1.5)
    P = pricing(g, gamma, m).probabilities.array
    law = O.law_dict(g, P)
    s1 = g.import_probabilities(law, charge=gamma).shares.array
    for c in (1e-4, 3.0, 1e4):
        s2 = g.import_probabilities(law, charge=c * gamma).shares.array
        assert O.rel(s1, s2) < 1e-8
    assert O.rel(s1, m) < 1e-7                                          # and both are the original shares


def test_every_positive_charge_is_a_step_charge_up_to_scale(grammar):
    g = grammar
    rng = np.random.default_rng(14)
    gamma = O.random_charge(g, rng)
    c = gamma.min()
    cost = gamma / c - 1.0
    assert np.all(cost >= -1e-15)
    # the same skeleton with costs `cost`, priced by the step family, equals gamma/c scaled back by c
    rules = {}
    for pr in g.productions:
        rules.setdefault(pr.rule, []).append((pr.body, {"cost": float(max(cost[g.productions.index(pr)], 0.0))}))
    g2 = scfg.Grammar(rules, start=g.rules[g.start_index])
    if g2.rules != g.rules:                                              # pruning cannot occur: the battery is reachable
        pytest.skip("rule order changed")
    step = g2.price()                                                    # StepCharge: 1 + cost'
    mine = g.price(charge=gamma)
    assert O.rel(mine.solved_charge.array, c * step.solved_charge.array) < 1e-9
    assert O.rel(mine.probabilities.array, step.probabilities.array) < 1e-9


@pytest.mark.parametrize("k", [-20, -7, 7, 20])
def test_solver_work_is_scale_free_at_power_of_two_scalings(grammar, k):
    """Iterates scale state for state, so the counts cannot change (exact scaling in floating point)."""
    g = grammar
    rng = np.random.default_rng(15)
    gamma, m = O.random_charge(g, rng), O.random_shares(g, rng, 1.5)
    a = pricing(g, gamma, m)
    b = pricing(g, gamma * 2.0 ** k, m)
    assert b.solution.epochs == a.solution.epochs
    assert b.solution.newton_steps == a.solution.newton_steps
    assert O.rel(b.solution.solved_charge, a.solution.solved_charge * 2.0 ** k) < 1e-12
    assert O.rel(b.solution.charge, a.solution.charge * 2.0 ** k) < 1e-15


def test_residual_is_relative_so_scale_free(grammar):
    g = grammar
    rng = np.random.default_rng(16)
    gamma = O.random_charge(g, rng)
    for c in (1e-8, 1.0, 1e8):
        assert g.price(charge=c * gamma).certificate().residual < 1e-10
