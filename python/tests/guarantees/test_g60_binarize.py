"""G60, FACTOR iterated: binarization (VII.D15). Every marked production with more than two references
is factored at its references after the first, again and again, into one `Chain` of `Factor` steps: every
production of the result holds at most two references; the tree map is a bijection adding one node per factored
reference beyond two (VII.27(a) once per step); the undo inlines the steps back.

Guarantee G60 (quoted):

    "FACTOR: factoring a production of an admissible grammar through a fresh rule gives an admissible grammar whose
    derivations correspond bijectively to the original's with one extra node per use of the factored production;
    under the carried charge every production but the factored one keeps its charge, and the factored and fresh
    productions are charged on their content (the factored one keeps its charge when one reference is moved or the
    family ignores the number of references, as the step charge does; the fresh one carries zero surcharge, one step under the
    step charge, like a fresh start production); under the re-based charge a new base is solved and the export of the
    factored rule can move (stated witness: a stay of a cyclic component factored through a fresh rule); its inverse
    is lifting the two-node block and masking the factored production."
"""

import numpy as np
import pytest
from structure_oracle import assert_same, random_shares, uses

from scfg import Grammar
from scfg.errors import Refused
from scfg.structure import Chain, Factor, Law, binarize

TEXT = 's -> A B C D | "x"\nA -> "a" | A B C\nB -> "b"\nC -> "c" | "c" C\nD -> "d"'


def test_binarize_is_a_chain_of_factors():
    g = Grammar.from_text(TEXT)
    p = g.price(shares=random_shares(g, 1))
    change = binarize(p)
    assert isinstance(change, Chain) and all(isinstance(s.change, Factor) for s in change.steps)
    assert len(change.steps) == 3  # 4 refs: two steps; 3 refs: one
    assert all(len(q.refs) <= 2 for q in change.priced.grammar.productions)
    for d in p.sample(100, seed=3):
        t = change.forward(d)
        assert t.size == d.size + 2 * uses(d, ("s", 0)) + uses(d, ("A", 1))
        assert change.back(t) == d
    assert_same(change.undo().priced, p)


def test_binarize_marked_and_law():
    """Only the marked productions are binarized; at LAW each step carries the law of `G` (VII.35(c), factor),
    so the result's law read back through the map is the law of `G`."""
    g = Grammar.from_text(TEXT)
    p = g.price(shares=random_shares(g, 2))
    change = binarize(p, [("A", 1)], shares=Law())
    assert len(change.steps) == 1 and len(change.priced.grammar.production("s", 0).refs) == 4
    for d in p.sample(50, seed=4):
        t = change.forward(d)
        pt = np.prod([change.priced.probabilities[n.production.key] for n in t.nodes()])
        pd = np.prod([p.probabilities[n.production.key] for n in d.nodes()])
        assert pt == pytest.approx(pd, rel=1e-9)


def test_binarize_fixed_charge_needs_new_charge():
    g = Grammar.from_text(TEXT)
    p = g.price(charge=np.full(len(g.productions), 2.0))
    with pytest.raises(Refused):
        binarize(p)
    change = binarize(p, new_charge=lambda q: 1.5)
    assert np.all(change.priced.charge.array > 0)
