"""G84, the lift budget's ceiling (VII.40(b),(c), VII.40′(b): VII.40(b) at KEEP, VII.40(c)'s witness).

Guarantee G84 (quoted):

    "The lift budget's ceiling: every lifted skeleton has its own charge ceiling below one at every share vector (at
    equal shares G6's), one ceiling serves every lift within a finite budget of blocks, whatever their orders, at
    equal shares and at the shares kept from any one share vector of the grammar, and no ceiling below one need serve
    all lifts (VII.40(c)), nor, on a grammar with a cyclic component, is one uniform over share vectors."

Over every lift of at most `B` blocks `ρ_sel(G[ℬ])` takes finitely many values, so their largest `κ_B(G) < 1` is
one ceiling for the whole budget: `ρ(M) ≤ κ_B` on every such lift at every positive charge and under every family
holding the positivity condition; at KEEP from a share vector `m` the same with `κ_B(G, m)`. The witness `s → ⟨s⟩ | e` shows an
unbounded budget keeps none: `ρ_sel(G[ℬ_L]) = L/(L + 1)`."""

import itertools

import numpy as np
import pytest
from witnesses import W_VII_40_c

import scfg
from scfg import Grammar
from scfg.families import DiversityCharge
from scfg.structure import Lift, budget_ceiling
from scfg.structure.lift import _selection_bound


@pytest.mark.parametrize("L", [1, 2, 3, 5, 8])
def test_unbounded_budget_witness(L):
    """VII.40(c): lifting the chain blocks of orders 2..L gives `s` `L` stays and `ρ_sel = L/(L + 1)`, and the
    radius at the step charge stays below it."""
    p = W_VII_40_c.priced()
    blocks = W_VII_40_c.blocks(L)
    q = Lift(blocks).apply(p, scfg.structure.Equal()).priced if blocks else p
    assert sum(1 for x in q.grammar.rule("s") if x.refs) == L
    rho_sel = _selection_bound(q.grammar, np.ones(len(q.grammar.productions)))
    assert rho_sel == pytest.approx(W_VII_40_c.selection_bound(L), rel=1e-12)
    assert q.spectral_radius() <= rho_sel + 1e-12


@pytest.mark.parametrize("B", [0, 1, 2, 3])
def test_one_ceiling_for_a_budget(B):
    """VII.40(b) on the witness grammar: over every lift of at most `B` blocks of order at most `B + 1` the
    largest `ρ_sel` is `(B + 1)/(B + 2)` (every block a stay), attained, below one; the values are finitely many."""
    bc = budget_ceiling(W_VII_40_c.priced(), blocks=B, max_order=max(2, B + 1))
    assert bc.ceiling == pytest.approx((B + 1) / (B + 2), rel=1e-12)
    assert bc.ceiling < 1 and len(bc.values) <= bc.lifts and bc.ceiling == max(bc.values)
    assert len(bc.blocks) == B


def test_ceiling_bounds_every_radius_and_family():
    """VII.40(b): on every lift of the budget, at random positive charges and under the step charge and the
    Diversity family, `ρ(M)` at equal shares is at most `κ_B`; at KEEP from `m`, at most `κ_B(G, m)`."""
    g = Grammar.from_text('E -> E "+" T | T\nT -> "x" | "(" E ")"')
    p = g.price(shares={"E": [1.4, 0.6], "T": [1.2, 0.8]})
    B, K = 2, 3
    equal = budget_ceiling(p, blocks=B, max_order=K)
    keep = budget_ceiling(p, blocks=B, max_order=K, shares="keep")
    assert equal.ceiling < 1 and keep.ceiling < 1
    fragments = [b for of_rule in scfg.structure.lift._fragments(g, K).values() for b in of_rule if b.order >= 2]
    rng = np.random.default_rng(0)
    for chosen in itertools.islice(itertools.combinations(fragments, B), 0, None, 7):
        lifted = Lift(chosen).skeleton(g).grammar
        for _ in range(3):
            gamma = rng.uniform(0.05, 5.0, len(lifted.productions))
            assert lifted.price(charge=gamma).spectral_radius() <= equal.ceiling + 1e-9
        assert lifted.price(charge=DiversityCharge()).spectral_radius() <= equal.ceiling + 1e-9
        lift = Lift(chosen).apply(p)
        for _ in range(3):
            gamma = rng.uniform(0.05, 5.0, len(lifted.productions))
            assert lift.priced.grammar.price(charge=gamma, shares=lift.priced.shares.array).spectral_radius() \
                <= keep.ceiling + 1e-9


def test_selection_bound_by_enumeration():
    """`ρ_sel` (I.D15) against a brute-force maximum over every selection of the whole grammar."""
    g = Grammar.from_text('s -> A B | B s | "x"\nA -> s A | "a"\nB -> A s | B B "b" | "c"')
    m = np.random.default_rng(2).uniform(0.5, 1.5, len(g.productions))
    m *= g.n[g.prod_rule] / np.bincount(g.prod_rule, m)[g.prod_rule]
    choices = [sorted(set(q.refs)) or [None] for q in g.productions]
    best = 0.0
    for pick in itertools.product(*choices):
        E = np.zeros((len(g.rules), len(g.rules)))
        for q, S in zip(g.productions, pick):
            if S is not None:
                E[g.rule_index(q.rule), g.rule_index(S)] += m[g.production_positions[q.key]] / g.n[g.rule_index(q.rule)]
        best = max(best, float(np.max(np.abs(np.linalg.eigvals(E)))))
    assert _selection_bound(g, m) == pytest.approx(best, rel=1e-12)
