"""Bases: the three recipes build priced grammars whose output is the named law (V.D11)."""

import numpy as np
import pytest

import scfg
from grammars import BATTERY, branching, expression, mutual
from scfg import PricedGrammar, StepCharge, UnitCharge, flat
from scfg.bases import FlatBase, UnitBase, as_priced
from scfg.sweep import Sweep


@pytest.mark.parametrize("make", BATTERY)
def test_flat_base_is_the_flat_law_at_x_U(make):
    g = make()
    p = FlatBase().build(g)
    assert isinstance(p, PricedGrammar) and isinstance(p.family, UnitCharge)
    assert np.allclose(p.probabilities.array, flat.flat_rows(g, flat.unit_parameter(g)), rtol=1e-9)
    q = FlatBase(x=0.9 * flat.unit_parameter(g)).build(g, charge=StepCharge())
    assert np.allclose(q.probabilities.array, flat.flat_rows(g, 0.9 * flat.unit_parameter(g)), rtol=1e-9)
    assert isinstance(q.family, StepCharge)


def test_unit_base_is_equal_shares_at_the_unit_charge():
    g = expression()
    p = UnitBase().build(g)
    assert np.allclose(p.shares.array, 1.0) and np.allclose(p.charge.array, 1.0)
    q = UnitBase().build(g, charge=StepCharge())  # the same law, read at the step charge
    assert np.allclose(q.probabilities.array, p.probabilities.array, rtol=1e-9)


def test_a_users_law_enters_through_import_and_is_a_base():
    """IMPORT: import_probabilities, whose result the sweep takes as the base."""
    from scfg.sweep import Sweep

    g = expression()
    p = g.import_probabilities(g.price().probabilities.array)  # the step pricing's law: not flat
    sw = Sweep(p, budget=0.5)
    assert sw.base is p and sw.route == "collision"


def test_as_priced_dispatch():
    g = branching()
    assert isinstance(as_priced(g), PricedGrammar)
    p = g.price()
    assert as_priced(p) is p
    with pytest.raises(scfg.InvalidArgument):
        as_priced(p, base=UnitBase())
    with pytest.raises(scfg.WrongType):
        as_priced("S -> a")


# -- IMPORT
def test_an_imported_law_is_its_own_base():
    p = mutual().import_probabilities(mutual().price().probabilities.array)
    assert Sweep(p, budget=0.5).base is p


# -- the default (the unit base) and the Diversity base (IV.D5, IV.17) -------------------------------------


def test_a_bare_grammar_defaults_to_the_unit_base():
    g = expression()
    assert as_priced(g).base == UnitBase()
    assert Sweep(g, budget=0.5).base.base == UnitBase()
    assert Sweep(g, budget=0.5, base=FlatBase()).base.base == FlatBase()  # the flat base, by name


def test_diversity_base_is_equal_shares_at_the_frozen_diversity_charge():
    """IV.19(e)'s witness: on `A → a | ⟨T⟩⟨A⟩⟨A⟩, T → t1..t4` the base has `Γ̄_D(A) = (11 + √185)/16`."""
    from scfg.bases import DiversityBase
    from scfg.families import DiversityCharge

    g = scfg.Grammar.from_text('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')
    p = DiversityBase().build(g)
    assert p.cut and isinstance(p.family, DiversityCharge) and p.base == DiversityBase()
    assert np.allclose(p.shares.array, 1.0)
    assert p.solved_charge["A"] == pytest.approx((11 + 185 ** 0.5) / 16, rel=1e-12)
    assert np.allclose(p.probabilities.array, g.price(charge=DiversityCharge()).probabilities.array)
    q = DiversityBase().build(g, charge=UnitCharge())     # the same law read through the unit chart
    assert not q.cut and np.allclose(q.probabilities.array, p.probabilities.array, rtol=1e-10)


def test_diversity_base_is_uniform_where_a_rule_is_acyclic_below():
    """IV.17(d), IV.10: the base's law from an acyclic-below rule is uniform on its derivations
    (oracle: every derivation enumerated, its probability the product of its rows)."""
    import math

    from scfg.bases import DiversityBase

    g = scfg.Grammar.from_text('S -> A B | "x" | A\nA -> "a1" | "a2"\nB -> "b1" | "b2" | "b3" | C\nC -> "c1" | "c2"')
    p = DiversityBase().build(g)
    P = p.probabilities.array
    derivations = list(scfg.enumerate(g, first=0, count=13))
    assert len(derivations) == 2 * 5 + 1 + 2
    probs = [math.prod(P[g.production_positions[n.production.key]] for n in d.nodes()) for d in derivations]
    assert np.allclose(probs, 1 / len(derivations), rtol=1e-12)


def test_diversity_base_is_re_based_across_a_structure_change():
    """A recipe, not a value: a change at the Keep policy hands the base recomputed on the new skeleton
    (IV.20(a): an admissible mask solves a new base on its cut)."""
    from scfg.bases import DiversityBase

    g = scfg.Grammar.from_text('S -> S S | A | "x"\nA -> "a1" | "a2" | "a3"')
    p = DiversityBase().build(g)
    change = p.mask(("A", 2))
    rebuilt = DiversityBase().build(change.priced.grammar)
    assert change.priced.base == DiversityBase() and change.priced.cut
    assert np.allclose(change.priced.probabilities.array, rebuilt.probabilities.array, rtol=1e-12)
    assert change.priced.charge["S", 1] == pytest.approx(1 / 2) and p.charge["S", 1] == pytest.approx(1 / 3)


def test_the_sweep_reads_only_the_law_of_a_diversity_base():
    """The stage law is a law named by the base's law (V.D15): the cut base and the same law read at
    the unit charge (a full base, drawn top-down) give the same stages."""
    from scfg.bases import DiversityBase

    g = scfg.Grammar.from_text('A -> "a" | T A A\nT -> "t1" | "t2" | "t3" | "t4"')
    cut_base = Sweep(g, budget=0.2, base=DiversityBase())
    full = Sweep(DiversityBase().build(g, charge=UnitCharge()), budget=0.2)
    for count in (3, 9, 25):
        a, b = cut_base.stage(count), full.stage(count)
        assert a.frontier == b.frontier and a.strength == pytest.approx(b.strength, rel=1e-6)
        law_a, law_b = a.size_law, b.size_law
        assert law_a.keys() == law_b.keys()
        assert np.allclose([law_a[n] for n in law_a], [law_b[n] for n in law_a], rtol=1e-6, atol=1e-14)
