/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableUnboundedRefsWitness
import PricedGrammars.Witness.CountableBlockClimbRatesWitness
import PricedGrammars.Witness.CountableCoreRuleCombinationsWitness
import PricedGrammars.Witness.CountableTwoFatesClimbRatesWitness
import PricedGrammars.Witness.CountableWalkFamilyRatesWitness

/-!
# Cells 1 to 6 are occupied under the standing hypotheses of the phase cells

Each of the cells 1–6 holds at a strictly positive law with irreducible mean matrix on a
productive skeleton with finitely many productions at every rule: cell 1 at the walk family of
`PricedGrammars.CountableSkeleton.SurvivingOutputWitness` at `(4/5, 1/2)`, cell 2 at the boundary
walk of `PricedGrammars.CountableSkeleton.FiniteSizeRateOneWitness`, cells 3 and 4 at the two laws
of the climb with returns of `PricedGrammars.CountableSkeleton.TwoFatesClimbWitness`, cell 5 at the
block climb of `PricedGrammars.CountableSkeleton.BlockClimbWitness`, cell 6 at the walk family at
`(3/2, 9/10)`. The module also records that the climb with returns of
`PricedGrammars.CountableSkeleton.UnboundedRefsWitness` has finitely many productions at every rule.

## Main results

* `CountableSkeleton.UnboundedRefsWitness.hasFiniteProductions_returnClimb` — four productions at
  every rule.
* `CountableSkeleton.PhaseCellOccupancyWitness.exists_isCell1`, …, `exists_isCell6` — for each
  cell, a strictly positive law with irreducible mean matrix on a productive skeleton with finitely
  many productions at every rule in that cell.

## Modeling decisions

* Each cell statement is an existential over a rule type in `Type`, a skeleton, and a law; the proof
  names the witness.

## Scope

* Cells 7s and 7n are not treated here.

## Tags

witness, countable skeleton, phase cells
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnboundedRefsWitness

/-- **The climb with returns of unboundedly many references per production has finitely many
productions at every rule**: four productions at every rule. -/
theorem hasFiniteProductions_returnClimb : returnClimb.HasFiniteProductions := fun _ =>
  inferInstanceAs (Finite (Fin 4))

end UnboundedRefsWitness

namespace PhaseCellOccupancyWitness

open CoreRuleCombinationsWitness

/-- **Cell 1 is occupied**: the walk family at `(4/5, 1/2)`. -/
theorem exists_isCell1 :
    ∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      G.IsCell1 Q.rows :=
  ⟨ℤ, _, _, productive_binaryWalk, hasFiniteProductions_binaryWalk,
    SurvivingOutputWitness.isPositiveLaw_familyLaw (by norm_num)
      (by rw [← NNReal.coe_lt_coe]; norm_num) (by norm_num)
      (by rw [← NNReal.coe_lt_coe]; norm_num),
    WalkFamilyRatesWitness.isIrreducible_meanMatrix_familyLaw _ _ (by norm_num) (by norm_num)
      (by rw [← NNReal.coe_lt_coe]; norm_num),
    WalkFamilyRatesWitness.isCell1_familyLaw⟩

/-- **Cell 2 is occupied**: the boundary walk at its law. -/
theorem exists_isCell2 :
    ∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      G.IsCell2 Q.rows :=
  ⟨ℕ, _, _, FiniteSizeRateOneWitness.productive_binaryBoundaryWalk,
    FiniteSizeRateOneWitness.hasFiniteProductions_binaryBoundaryWalk, isPositiveLaw_boundaryWalkLaw,
    FiniteSizeRateOneWitness.isIrreducible_meanMatrix_law, FiniteSizeRateOneWitness.isCell2_law⟩

/-- **Cell 3 is occupied**: some strictly positive law with irreducible mean matrix, on a productive
skeleton with finitely many productions at every rule, is in cell 3. -/
theorem exists_isCell3 :
    ∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      G.IsCell3 Q.rows :=
  ⟨ℕ, _, _, TwoFatesClimbWitness.productive, hasFiniteProductions_climbSkeleton,
    TwoFatesClimbWitness.isPositiveLaw_rowLaw, TwoFatesClimbWitness.isIrreducible_meanMatrix,
    TwoFatesClimbWitness.isCell3_finishingLaw⟩

/-- **Cell 4 is occupied**: some strictly positive law with irreducible mean matrix, on a productive
skeleton with finitely many productions at every rule, is in cell 4. -/
theorem exists_isCell4 :
    ∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      G.IsCell4 Q.rows :=
  ⟨ℕ, _, _, TwoFatesClimbWitness.productive, hasFiniteProductions_climbSkeleton,
    TwoFatesClimbWitness.isPositiveLaw_rowLaw, isIrreducible_survivingLaw,
    TwoFatesClimbWitness.isCell4_survivingLaw⟩

/-- **Cell 5 is occupied**: the block climb. -/
theorem exists_isCell5 :
    ∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      G.IsCell5 Q.rows :=
  ⟨_, _, _, productive_blockSkeleton, BlockClimbWitness.hasFiniteProductions,
    BlockClimbWitness.isPositiveLaw_blockLaw, BlockClimbWitness.isIrreducible_meanMatrix,
    BlockClimbWitness.isCell5⟩

/-- **Cell 6 is occupied**: the walk family at `(3/2, 9/10)`. -/
theorem exists_isCell6 :
    ∃ (V : Type) (G : CountableSkeleton.{0, 0} V) (Q : G.ProperLaw), G.Productive ∧
      G.HasFiniteProductions ∧ IsPositiveLaw Q ∧ (G.meanMatrix Q.rows).IsIrreducible ∧
      G.IsCell6 Q.rows :=
  ⟨ℤ, _, _, productive_binaryWalk, hasFiniteProductions_binaryWalk, isPositiveLaw_walkSurvivingLaw,
    isIrreducible_walkSurvivingLaw, WalkFamilyRatesWitness.isCell6_survivingLaw⟩

end PhaseCellOccupancyWitness

end CountableSkeleton

end PricedGrammars

end
