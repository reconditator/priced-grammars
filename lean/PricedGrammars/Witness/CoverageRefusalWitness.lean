/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ConstrainYieldWitness
public import PricedGrammars.StructureChange.DrawLawReadings
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Witness.YieldAutomatonWitness

/-!
# A set of rules no derivation uses together

On `s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` (`YieldConstraintWitness.yieldGraph`) with start `s`,
admissible at the unit charge, no derivation from `s` uses both `T` and `U`. The coverage automaton
of one rule is never refused on an admissible grammar
(`Skeleton.coverageAutomaton_not_isConstrainRefused`); the coverage automaton of a set of rules can
be.

## Main results

* `YieldAutomatonWitness.coverageAutomatonOf_isConstrainRefused` — the grammar is admissible at the
  unit charge, and CONSTRAIN by the coverage automaton of `{T, U}` is refused at `s`.

## Modeling decisions

* The rules are `s = 0`, `T = 1`, `U = 2`; "uses" is `0 < τ.visitCount r`, and the refusal is read
  through `Skeleton.coverageAutomatonOf_isConstrainRefused_iff`.

## Scope

This module is a witness: one grammar and one pair of its rules, at the unit charge. It gives no
criterion for which sets of rules are refused.

## Tags

witness, coverage automaton, refusal
-/

@[expose] public section

namespace PricedGrammars

namespace YieldAutomatonWitness

open Skeleton YieldConstraintWitness

/-- **The coverage automaton of a set of rules can be refused on an admissible grammar.** On
`s → ⟨T⟩ | ⟨U⟩`, `T → a | b`, `U → a` with start `s`, admissible at the unit charge, no derivation
from `s` uses both `T` and `U`, so CONSTRAIN by the coverage automaton of `{T, U}` is refused. -/
theorem coverageAutomatonOf_isConstrainRefused :
    yieldGraph.IsAdmissibleGrammar 0 yieldGraph.unitCharge ∧
      (yieldGraph.coverageAutomatonOf {1, 2}).IsConstrainRefused 0 := by
  refine ⟨yieldGraph_isAdmissibleGrammar,
    (coverageAutomatonOf_isConstrainRefused_iff (G := yieldGraph) 0 {1, 2}).2 ?_⟩
  rintro ⟨τ, hτ⟩
  have hleaf : ∀ {S : Fin 3} (hS : S ≠ 0) (σ : yieldGraph.Derivation S) (r : Fin 3),
      0 < σ.visitCount r → S = r := by
    intro S hS σ r h
    obtain ⟨q, rfl⟩ := exists_eq_letterLeaf hS σ
    rcases (VisitationNeumann.visitCount_node_pos_iff (G := yieldGraph) r q _).1 h with h | ⟨x, -⟩
    · exact h
    · exact ((isEmpty_ref hS q).false x).elim
  cases τ with
  | node p ch =>
    obtain ⟨x₀, hx₀⟩ := exists_ref_zero p
    have key : ∀ r ∈ ({1, 2} : Finset (Fin 3)), x₀.1 = r := by
      intro r hr
      rcases (VisitationNeumann.visitCount_node_pos_iff (G := yieldGraph) r p ch).1 (hτ r hr)
        with h | ⟨x, hx⟩
      · subst h; exact absurd hr (by decide)
      · obtain rfl := hx₀ x
        exact hleaf (ne_zero_of_ref x.2) _ r hx
    exact absurd ((key 1 (by simp)).symm.trans (key 2 (by simp))) (by decide)

end YieldAutomatonWitness

end PricedGrammars
