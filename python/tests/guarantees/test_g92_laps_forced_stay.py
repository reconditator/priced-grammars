"""G92 -- what a forced stay does.

Guarantee G92 (quoted):

    "What a forced stay does: on a cyclic component every round of whose exit rules passes a choice or a side
    reference (a further child inside the component), the mass of every derivation that enters it falls at least
    geometrically in the minimum, at every width, at one rate whatever the ranges of the other components and the
    switch; on a component with one derivation per number of forced stays the minimum moves no mass (one exit rule) or
    can concentrate or spread it (several exit rules), and the width spreads it, at the birthday rate `g/W` with `g`
    the exit rules on the cycle; on a grammar without a reachable cyclic component the Diversity base is the uniform
    probability law on its finitely many derivations, the one of least collision, and no probability law drawn i.i.d.
    repeats less."

Chapter 12: V.39 (a)-(c), V.39(a)′ (Lean `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_spine`, `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_rounds`, `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_perForcedStay`, the theorems of V.39(b), `PricedGrammars.Book.ChapterV.forcedLaw_exitRulePassCount_le`,
`PricedGrammars.Book.ChapterV.witness_coarsestMergeStartGrammar_collision_tendsto`), V.42 (`PricedGrammars.Book.ChapterV.diversity_acyclicBelow_leastCollision`).

Oracles (mine): `forced_oracle.outcomes` (every decorated outcome of the generator, summed per derivation) for the
heaviest mass and the collision probability `Σ_τ μ(τ)²` (enumerated, the tail bounded by the remaining mass); V.39(a)'s and V.39(a)′'s and V.39(a)′'s
constants by hand from the rows (`c_C` the heaviest caller's subtree, the segment masses, the rounds); closed forms of
the no-choice components with one and with two exit rules; random laws on a finite set against the uniform one.
"""


import numpy as np
import pytest
from forced_oracle import outcomes

import scfg
from scfg.bases import DiversityBase
from scfg.sweep.laps import ForcedLaw, Laps, Ranges


def text(t):
    return scfg.Grammar.from_text(t)


def heaviest(law, size):
    return max(outcomes(law, max_size=size).values())


def test_a_component_with_choice_falls_geometrically_in_the_minimum():
    """V.39(a) on `S → a S (0.2) | b S (0.3) | c (0.5)`: one exit rule, two stays and no side reference, so `f_C` is the
    larger stay's conditional probability `0.3/0.5 = 0.6` and `c_C = 0.5` (the heaviest caller's subtree, `c`); the
    heaviest derivation at minimum `m` (enumerated) is at most `c_C f_C^m`, and here equal to it (`b^m c`)."""
    q = text('S -> "a" S | "b" S | "c"').import_probabilities({"S": [0.2, 0.3, 0.5]})
    for m in range(7):
        h = heaviest(ForcedLaw(q, Ranges((m,), (1,))), m + 2)
        assert h == pytest.approx(0.5 * 0.6 ** m, rel=1e-12)
    rf, = ForcedLaw.base_law(q).forced_stay_factors().values()
    assert (rf.c, rf.f, rf.g) == (pytest.approx(0.5), pytest.approx(0.6), 1)


def test_a_round_of_the_exit_rules_falls_when_one_segment_has_probability_one():
    """V.39(a)′, the round: `A → a B | b B | x`, `B → c A | y` (rows `(0.25, 0.25, 0.5)`, `(0.6, 0.4)`): `B`'s segment
    has probability one, so `f_C = 1`, but a round of the `g_C = 2` exit rules multiplies by `f_round = 1/2`; the
    enumerated heaviest mass at minimum `m` is at most `c_C (1/2)^{⌊m/2⌋}` and at most
    `(c_C / f_round) (f_round^{1/2})^m`, `c_C = 0.5` (`A → x`)."""
    q = text('A -> "a" B | "b" B | "x"\nB -> "c" A | "y"').import_probabilities({"A": [0.25, 0.25, 0.5],
                                                                                 "B": [0.6, 0.4]})
    for m in range(9):
        h = heaviest(ForcedLaw(q, Ranges((m,), (1,))), m + 3)
        assert h <= 0.5 * 0.5 ** (m // 2) * (1 + 1e-12)
        assert h <= 0.5 / 0.5 * (0.5 ** 0.5) ** m * (1 + 1e-12)
    rf, = ForcedLaw.base_law(q).forced_stay_factors().values()
    assert (rf.c, rf.f, rf.g, rf.f_round) == (pytest.approx(0.5), pytest.approx(1.0), 2, pytest.approx(0.5))


@pytest.mark.parametrize("L", [0, 1, 4, 9])
def test_one_exit_rule_no_choice_the_minimum_moves_no_mass(L):
    """V.39(b): "When `C`'s cycle has ONE exit rule, the forced law at any `L_C` and `W_C = 1` gives "`L_C` forced stays
    then the caller's exit" exactly the mass the caller's shortest derivation through `C` had":
    `S → a S (0.3) | b (0.7)`, the derivation `a^L b` has mass `0.7`."""
    q = text('S -> "a" S | "b"').import_probabilities({"S": [0.3, 0.7]})
    table = outcomes(ForcedLaw(q, Ranges((L,), (1,))), max_size=L + 1)
    assert table[(0,) * L + (1,)] == pytest.approx(0.7, rel=1e-12)


def test_several_exit_rules_the_minimum_can_concentrate_mass():
    """V.39(b)'s witness: "`A → a B (½) | x (½)`, `B → b A (0.1) | y (0.9)`; at `L = 1` the derivation "`a B y`" has
    mass `0.9` against the base's heaviest `0.5`"."""
    q = text('A -> "a" B | "x"\nB -> "b" A | "y"').import_probabilities({"A": [0.5, 0.5], "B": [0.1, 0.9]})
    assert heaviest(ForcedLaw.base_law(q), 6) == pytest.approx(0.5)
    table = outcomes(ForcedLaw(q, Ranges((1,), (1,))), max_size=6)
    assert table[(0, 3)] == pytest.approx(0.9, rel=1e-12) and max(table.values()) == pytest.approx(0.9)


def _collision(law, size):
    """`(lower, upper)` of `Σ_τ μ(τ)²` by enumeration; the tail's part is at most the tail's mass (each `μ(τ) ≤ 1`)."""
    t = outcomes(law, max_size=size)
    lo = sum(p * p for p in t.values())
    return lo, lo + max(0.0, 1 - sum(t.values()))


@pytest.mark.parametrize("W", [1, 2, 3, 5, 8])
def test_only_the_width_spreads_a_no_choice_component_at_the_birthday_rate(W):
    """V.39(c): "two independent entries have the same count with probability at most `g_C / W_C`": one exit rule
    (`S → a S | b`) at most `1/W`, two exit rules (`A → a B | x`, `B → b A | y`) at most `2/W`; the minimum alone does
    not spread (`W = 1` at any `L` keeps a heavy derivation), the width does."""
    one = text('S -> "a" S | "b"').import_probabilities({"S": [0.4, 0.6]})
    two = text('A -> "a" B | "x"\nB -> "b" A | "y"').import_probabilities({"A": [0.3, 0.7], "B": [0.8, 0.2]})
    for q, g, size in ((one, 1, 120), (two, 2, 60)):
        for L in (0, 3):
            lo, hi = _collision(ForcedLaw(q, Ranges((L,), (W,))), size)
            assert lo <= g / W * (1 + 1e-12)
            assert hi - lo < 1e-9


def test_the_residues_witness_passes_one_in_w_below_g_over_w():
    """V.39(c)'s witness: "`A → a B (p) | x`, `B → b A (q) | y`, `W = 3`, collision `→ 5/9 > 1/3` as `p → 0`,
    `q → 1`"; enumerated."""
    p, qq = 1e-7, 1 - 1e-7
    q = text('A -> "a" B | "x"\nB -> "b" A | "y"').import_probabilities({"A": [p, 1 - p], "B": [qq, 1 - qq]})
    lo, hi = _collision(ForcedLaw(q, Ranges((0,), (3,))), 12)
    assert lo == pytest.approx(5 / 9, abs=1e-5) and 1 / 3 < lo <= 2 / 3


def test_the_acyclic_grammar_at_diversity_is_uniform_and_of_least_collision():
    """V.42: "the Diversity law is uniform on it (IV.10(a)); among all laws on a finite set the uniform law has the
    least collision probability, hence the least collision measure at every count; no i.i.d. stage law repeats less":
    the seven derivations of the acyclic battery grammar, each `1/7` at Diversity; 2000 random laws on the seven
    (Dirichlet) collide at least `1/7`; Laps at Diversity draws the base at every stage, and its collision reading
    brackets the uniform law's `C(N, 2)/(7N) = (N − 1)/14`."""
    g = text('S -> A B | "c"\nA -> "a1" | "a2"\nB -> "b1" | "b2" | "b3"')
    q = DiversityBase().build(g)
    table = outcomes(ForcedLaw.base_law(q), max_size=3)
    assert len(table) == 7 and all(v == pytest.approx(1 / 7, rel=1e-12) for v in table.values())
    rng = np.random.default_rng(0)
    for _ in range(2000):
        x = rng.dirichlet(np.ones(7) * rng.uniform(0.2, 5))
        assert float(x @ x) >= 1 / 7 - 1e-15
    sw = Laps(g, budget=0.05)
    for j in range(5):
        st = sw.stage(sw.clock.end(j))
        assert st.law.is_base and st.steps == 0
        N = st.last
        assert st.collision_reading.upper >= (N - 1) / 2 / 7 * (1 - 1e-12)
        assert st.collision_reading.lower <= (N - 1) / 2 / 7 * (1 + 1e-12)
