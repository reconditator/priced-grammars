"""`moves.charge_ceiling`, the ceiling constant `κ(G, m) = sup_{γ>0} ρ(M_{γ,m})` as a bracket (I.D15, I.19;
Lean PricedGrammars.Book.ChapterI.chargeCeiling_equalShares, PricedGrammars.Book.ChapterI.chargeCeiling, PricedGrammars.Book.ChapterI.ceiling_reads): `ρ(M_{γ,m}) ≤ κ ≤ ρ_sel < 1` at every charge, the lower end certified at the
charge found, the upper end the selection bound."""

import numpy as np
import pytest

import grammars as G
import scfg
from scfg import moves
from scfg.moves.mixing import selection_bound

SHAPES = ["left_linear", "branching", "mutual", "mutual_linear", "chain", "expression", "tangled"]


def _rho(g, gamma, shares=None):
    return g.price(charge=np.asarray(gamma, dtype=float), shares=shares).spectral_radius()


@pytest.mark.parametrize("text", ['S -> S "a" | "b"', 'S -> S S | "a"', 'S -> S S S | S "x" | "a" | "b"'])
def test_one_rule_ceilings_are_one_half_approached_not_attained(text):
    """At equal shares on one rule with two kinds of production the ceiling is `ρ_sel = 1/2`: the stays' charges
    tending to zero bring `ρ(M)` to `1/2` (I.19(a)); the bracket closes to rounding."""
    c = moves.charge_ceiling(scfg.Grammar.from_text(text))
    assert c.selection == pytest.approx(0.5, abs=1e-15)
    assert 0.5 - 1e-9 < c.lower <= c.value < 0.5 <= c.upper < 0.5 + 1e-13


@pytest.mark.parametrize("name", SHAPES)
def test_every_charge_lies_below_the_bracket(name):
    """I.19(a), (b): the radius at the unit charge and at random charges (to 1e±6) is at most the upper end, the lower
    end is at least the unit charge's radius and the radius at the charge returned, `upper < 1`."""
    g = getattr(G, name)()
    rng = np.random.default_rng(19)
    for shares in (None, rng.uniform(0.2, 1.8, len(g.productions))):
        m = None if shares is None else {r: list(shares[g.prod_rule == k] * g.n[k] / shares[g.prod_rule == k].sum())
                                         for k, r in enumerate(g.rules)}
        c = moves.charge_ceiling(g, m, starts=1)
        assert c.lower <= c.value <= c.upper < 1
        assert c.selection <= c.upper
        assert c.value >= _rho(g, np.ones(len(g.productions)), m) - 1e-12
        assert c.lower == pytest.approx(_rho(g, c.charge.array, m), abs=1e-9)
        for _ in range(5):
            assert _rho(g, np.exp(rng.uniform(-6, 6, len(g.productions))), m) <= c.upper


def test_a_ceiling_strictly_below_the_selection_bound_is_reported_as_a_bracket():
    """`A → ⟨A⟩⟨B⟩ | a`, `B → ⟨A⟩ | b⟨B⟩ | c`: the search's best radius stays below `ρ_sel` (the bracket has width)."""
    g = scfg.Grammar.from_text('A -> A B | "a"\nB -> A | "b" B | "c"')
    c = moves.charge_ceiling(g)
    assert c.selection == pytest.approx(selection_bound(g).value)
    assert 0.59 < c.lower < c.upper and c.upper == pytest.approx(c.selection, rel=1e-12)


def test_invariance_E_I_19_d():
    """I.19(d): reordering productions (a bijection keeping the multiplicities) carries the charge found to one of
    the same radius and keeps `ρ_sel`; changing a multiplicity but not the referenced set keeps `ρ_sel` exactly."""
    g = scfg.Grammar.from_text('A -> A B | "a"\nB -> A | "b" B | "c"')
    h = scfg.Grammar.from_text('A -> "a" | A B\nB -> "c" | A | "b" B')
    order = [1, 0, 4, 2, 3]  # h's production i is g's production order[i]
    c = moves.charge_ceiling(g, starts=1)
    gamma = c.charge.array[order]
    assert _rho(h, gamma) == pytest.approx(c.value, rel=1e-12)
    assert selection_bound(h).value == pytest.approx(selection_bound(g).value, rel=1e-14)
    d = moves.charge_ceiling(h, starts=1)
    assert max(c.lower, d.lower) <= min(c.upper, d.upper)
    k = scfg.Grammar.from_text('A -> A A B | "a"\nB -> A | "b" B | "c"')  # same referenced sets
    assert selection_bound(k).value == pytest.approx(selection_bound(g).value, rel=1e-14)


def test_acyclic_grammar_has_ceiling_zero():
    c = moves.charge_ceiling(G.acyclic(), starts=0)
    assert c.lower == c.value == c.selection == 0.0 and c.upper < 1e-300
