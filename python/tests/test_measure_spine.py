"""The spine's surface (`scfg.measure.spine`): shapes of the results, refusals, records; the witness numbers.

The guarantee checks (every battery shape, brute force, Monte Carlo) are in `tests/guarantees/test_g03_spine.py`.
"""

import numpy as np
import pytest
from witnesses import W_II_41_c

import scfg
from scfg import measure
from scfg.errors import InvalidArgument, Refused, UnknownName, WrongType


def test_witness_numbers_E_II_51_b():
    """Occupation (1, 1/4) against stopping (3/4, 1/4) on II.41(c)'s grammar; mean depth 1/4; depth law (1, 1/4, 0)."""
    p = W_II_41_c.priced()
    assert measure.occupation(p).array == pytest.approx([1.0, 0.25], abs=1e-15)
    assert measure.stopping_law(p).rules.array == pytest.approx([0.75, 0.25], abs=1e-15)
    assert measure.stopping_law(p).productions.array == pytest.approx([0.5, 0.25, 0.25], abs=1e-15)
    assert measure.mean_depth(p) == pytest.approx(0.25, abs=1e-15)
    assert measure.depth_law(p, kmax=2) == pytest.approx([1.0, 0.25, 0.0], abs=1e-15)
    assert measure.trajectory_probability(p, ["s", "A"]) == pytest.approx(0.25, abs=1e-15)
    assert measure.trajectory_probability(p, ["s"]) == pytest.approx(0.75, abs=1e-15)
    assert measure.root_choice(p, "s") == {("s", 0): 0.5, ("s", 1): 0.5}
    k = measure.spine_kernel(p)
    assert k.moves[("s", 1)] == (("A", pytest.approx(0.5)),)
    assert k.survival(1, "s") == pytest.approx(0.25) and k.survival(2, "s") == 0.0


def test_draws_and_records():
    p = W_II_41_c.priced()
    one = measure.draw_charge_pointed(p, seed=1)
    assert isinstance(one, measure.PointedDerivation)
    assert one.rules[0] == "s" and one.marked.rule == one.rules[-1]
    many = measure.draw_charge_pointed(p, 5, seed=1)
    assert len(many) == 5
    assert measure.draw_charge_pointed(p, 5, seed=1)[0].path == many[0].path   # seeded: reproducible
    m = measure.pointed_mean(p, lambda x: 1.0, 10, seed=0)
    assert m.value == pytest.approx(4 / 3) and m.stderr == 0.0


def test_refusals():
    p = W_II_41_c.priced()
    with pytest.raises(UnknownName):
        measure.occupation(p, "nope")
    with pytest.raises(WrongType):
        measure.trajectory_probability(p, "s")
    with pytest.raises(WrongType):
        measure.pointed_mean(p, 3, 10)
    with pytest.raises(InvalidArgument):
        measure.depth_law(p, kmax=-1)
    g = scfg.Grammar.from_text('A -> A T | "a"\nT -> "t1" | "t2"')
    cut = g.price(charge=scfg.DiversityCharge())
    assert cut.cut
    with pytest.raises(Refused):
        measure.spine_kernel(cut)


def test_rows_of_the_kernel_on_a_branching_grammar():
    p = scfg.Grammar.from_text('S -> S S | "x"').import_probabilities({"S": [0.3, 0.7]})
    k = measure.spine_kernel(p)
    assert k.kernel.sum(axis=1) + k.killing.array == pytest.approx([1.0])
    assert np.all(k.kernel >= 0)
