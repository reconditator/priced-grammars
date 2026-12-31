"""G49, CONSTRAIN by rejection: the expected cost of rejection (VII.29(c),(d)).

Guarantee G49 (quoted):

    "Intersecting an admissible grammar with a finite constraint automaton (a replicating duplication by automaton
    states with a fresh start, restricted in one step along the transitions the automaton allows) gives an admissible
    grammar whenever some derivation is accepted by the automaton, and is refused otherwise; its pricing is safe, and
    its relation to the exact conditional law is stated; the conditional share vector is a chart-defined share
    operation and may be installed (exact size and windows), or drawn from as a draw law with that share vector its
    door share vector (the ramp's stage law on the counter skeleton, Part V); drawing the base and keeping the draw
    iff it is accepted draws exactly the same conditional law, at an expected `1/P(accepted)` base draws. Two
    constraints in sequence are one constraint, by the product automaton: the same skeleton below the fresh roots up
    to renaming, the same accepted derivations, the same conditional share vector there (VII.44)."

Drawing base derivations until one is accepted, the expected total cost of the draws up to and including the
accepted one is `𝔼_P[c]/P(A)` (Wald): `1/P(A)` base draws, `𝔼_P|τ|/P(A)` generated nodes. Read exactly
(`structure.expected_rejection_cost`, `ConditionalLaw.expected_rejection_cost`) and checked against simulated
rejection runs. The draw-law and door clause of the quote is tested in `test_g95_labelled_copy_door.py`
(`test_conditional_laws_are_draw_laws_through_the_door`), the rest of G49 in `test_g49_constrain.py`."""

import numpy as np
import pytest

import scfg
from grammars import BATTERY
from scfg import Grammar
from scfg.structure import HeightAutomaton, SizeWindow, acceptance_probability, expected_rejection_cost
from scfg.structure.automaton import run


def _simulate(p, automaton, runs, seed, cost):
    rng = np.random.default_rng(seed)
    totals = []
    for _ in range(runs):
        total = 0.0
        while True:
            d = p.sample(seed=rng)
            total += cost(d)
            if automaton.accepts(run(automaton, d)):
                break
        totals.append(total)
    return np.mean(totals), np.std(totals) / np.sqrt(runs)


@pytest.mark.parametrize("automaton", [HeightAutomaton(2), SizeWindow(3, 6)], ids=["height<=2", "size 3..6"])
def test_wald_identity(automaton):
    """VII.29(c),(d): the generated nodes and the base draws up to acceptance, simulated, against
    `𝔼|τ|/P(A)` and `1/P(A)`."""
    p = Grammar.from_text('s -> s s | "a" | "b"').price(shares={"s": [2.4, 0.3, 0.3]})
    accept = acceptance_probability(p, automaton)
    assert 0.05 < accept < 0.95
    nodes = expected_rejection_cost(p, automaton, "nodes")
    assert nodes == pytest.approx(p.expected_size() / accept, rel=1e-9)
    assert expected_rejection_cost(p, automaton, "draws") == pytest.approx(1 / accept, rel=1e-12)
    mean, se = _simulate(p, automaton, 3000, 1, lambda d: d.size)
    assert abs(mean - nodes) < 5 * se
    mean, se = _simulate(p, automaton, 3000, 2, lambda d: 1.0)
    assert abs(mean - 1 / accept) < 5 * se


def test_charge_and_a_cost_per_production():
    """A cost per production and the accumulated charge: `𝔼_P[c]` read from the expected uses."""
    p = BATTERY[0]().price()
    a = HeightAutomaton(4)
    gamma = {q.key: float(p.charge[q.key]) for q in p.grammar.productions}
    accept = acceptance_probability(p, a)
    by_map = expected_rejection_cost(p, a, gamma)
    assert by_map == pytest.approx(expected_rejection_cost(p, a, "charge"), rel=1e-12)
    sample = p.sample(4000, seed=3)
    mean = np.mean([d.accumulated_charge(gamma) for d in sample])
    se = np.std([d.accumulated_charge(gamma) for d in sample]) / np.sqrt(len(sample))
    assert abs(mean / accept - by_map) < 5 * se / accept


def test_the_drawer_reads_it():
    """The rejection drawer's law presents the same reading (`Drawer.law().expected_rejection_cost`)."""
    p = Grammar.from_text('s -> s s | "a" | "b"').price(shares={"s": [2.4, 0.3, 0.3]})
    a = HeightAutomaton(3)
    law = scfg.draw.ConditionalLaw(p, a)
    assert law.expected_rejection_cost() == pytest.approx(expected_rejection_cost(p, a), rel=1e-12)
    assert law.expected_rejection_cost("draws") == pytest.approx(np.exp(law.divergence()), rel=1e-12)
