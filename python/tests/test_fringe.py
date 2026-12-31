"""`measure.fringe`, the fringe decomposition `𝔼[Σ_{u∈τ_s, R_u=S} χ_S((τ_s)_u)] = v_s(S) χ̄(S)` (II.4; Lean
PricedGrammars.Book.ChapterII.lintegral_derivFringeTotal_eq_expectedVisits_mul, PricedGrammars.Book.ChapterII.witness_stayGrammar_fringeAncestry), against sums over enumerated derivations (the oracle), and W-II.4's numbers."""

import math

import numpy as np
import pytest
from witnesses import W_II_4

import scfg
from scfg import measure
from scfg.errors import InvalidArgument


def _oracle(p, statistic, rule, count):
    """`Σ_τ P(τ) Σ_{u: R_u = rule} statistic(τ_u)` over the first `count` derivations (by size)."""
    total = 0.0
    for d in scfg.enumerate(p, count=count):
        w = measure.derivation_probability(p, d)
        total += w * sum(statistic(u) for u in d.nodes() if u.rule == rule)
    return total


def test_W_II_4_numbers():
    """II.4, witness: `v_s(S) = 2`; at `χ = |σ|·[|σ| ≥ 2]` (mean `3/2`) the fringe total is `3`, at `χ = |σ|` it is
    `4`; the wrong product (count of the restricted nodes `1` × expected size `2`) is `2`."""
    p = W_II_4.priced()
    every = measure.fringe(p, "size")
    assert every.visits["S"] == pytest.approx(2.0, abs=1e-12)
    assert every.means["S"] == pytest.approx(2.0, abs=1e-12)
    assert every.total == pytest.approx(4.0, abs=1e-12)
    chi_bar = sum(measure.derivation_probability(p, d) * d.size for d in scfg.enumerate(p, count=90) if d.size >= 2)
    assert chi_bar == pytest.approx(1.5, abs=1e-12)
    restricted = measure.fringe(p, {"S": chi_bar})
    assert restricted.total == pytest.approx(3.0, abs=1e-12)
    assert restricted.total == pytest.approx(_oracle(p, lambda u: u.size if u.size >= 2 else 0, "S", 90), abs=1e-12)
    count = measure.fringe(p, {"S": 1 - p.probability("S", 1)})  # the chance that a subtree has ≥ 2 applications
    assert count.total == pytest.approx(1.0, abs=1e-12)
    assert abs(restricted.total - count.total * every.means["S"]) == pytest.approx(1.0, abs=1e-12)  # 3 ≠ 1·2


GRAMMAR = '''
    S -> S A | A "x" | "y"
    A -> "a" | "b" A | B
    B -> "c" | "d" B B
'''


@pytest.mark.parametrize("rule", ["S", "A", "B"])
def test_size_and_charge_fringe_against_enumeration(rule):
    """II.4 at the subtree size and the accumulated charge, every rule of a branching grammar, against the
    enumerated sums over 3000 derivations (their tail mass is about 1e-9)."""
    g = scfg.Grammar.from_text(GRAMMAR)
    p = g.price(charge=np.array([1.0, 0.5, 2.0, 1.0, 3.0, 0.7, 1.5, 4.0]),
                shares={"S": [0.1, 0.5, 2.4], "A": [2.2, 0.3, 0.5], "B": [1.9, 0.1]})
    size = measure.fringe(p, "size", rules=rule)
    assert size.total == pytest.approx(_oracle(p, lambda u: u.size, rule, 3000), rel=1e-6)
    gamma = dict(zip((q.key for q in g.productions), p.charge.array))
    charge = measure.fringe(p, "charge", rules=[rule])
    accumulated = lambda u: sum(gamma[n.production.key] for n in u.nodes())  # noqa: E731
    assert charge.total == pytest.approx(_oracle(p, accumulated, rule, 3000), rel=1e-6)
    ones = measure.fringe(p, "one", rules=rule)
    assert ones.total == pytest.approx(measure.visits(p)[rule], rel=1e-12)


def test_charge_mean_is_the_expected_charge_at_a_share_vector():
    """At a share vector the solved charge `Γ̄` of each rule is the expected charge of a derivation from it (I.13(e)),
    so `χ̄ = Γ̄` at `"charge"`, and the fringe over every rule at the unit charge is `Σ_S v_s(S) Γ̄(S)`."""
    g = scfg.Grammar.from_text(GRAMMAR)
    p = g.price(charge=scfg.UnitCharge())
    f = measure.fringe(p, "charge")
    assert np.allclose(f.means.array, p.solved_charge.array, rtol=1e-11)
    assert f.total == pytest.approx(float(np.dot(measure.visits(p).array, p.solved_charge.array)), rel=1e-12)


def test_infinite_mean_and_unvisited_rule():
    """`0 · ∞ = 0`: a rule never visited from the start contributes nothing; a visited rule of infinite mean gives `∞`."""
    g = scfg.Grammar.from_text(GRAMMAR)
    p = g.price()
    assert measure.fringe(p, {"S": math.inf}, start="B", rules="S").total == 0.0
    assert measure.fringe(p, {"B": math.inf}, rules="B").total == math.inf


def test_refusals():
    p = W_II_4.priced()
    with pytest.raises(InvalidArgument):
        measure.fringe(p, "height")
    with pytest.raises(InvalidArgument):
        measure.fringe(p, {"S": -1.0})
    with pytest.raises(InvalidArgument):
        measure.fringe(p, {"T": 1.0})
