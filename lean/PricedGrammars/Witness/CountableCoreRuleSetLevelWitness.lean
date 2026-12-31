/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSetMeans
public import PricedGrammars.Witness.CountableEventChainPresentationWitness
public import PricedGrammars.Witness.CountableSizeLevelWitness
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.ExpectedSizeCoreRuleSet
import PricedGrammars.Witness.CountableQuestionLevelWitness

/-!
# Finishing and finite expected size read at one core rule: the levels are attained

Read on the one core rule `R_0`, "the rows have total mass one and the rate is at most one" is
`Π⁰₂`-complete on the chain with returns, and "the reduced expected size is finite" is
`Σ⁰₂`-complete on the spine with loops: inlining does not make either question easier.

## Main results

* `EventChainWitness.exists_isPiComplete_rowMass_and_convergenceNorm_le_one` — finishing, read at
  the core rule `R_0` of the chain with returns, at irreducible mean matrices.
* `SpineLoopWitness.exists_isSigmaComplete_potential_firstEntranceKernel_ne_top` — finite expected
  size, read at the rule `R_0` of the spine with loops.

## Modeling decisions

* The core rule set is the one rule `R_0` at every program.

## Scope

* The levels attained; that neither question rises above them is proved in
  `PricedGrammars.Countable.CoreRuleSetLevels`.

## Tags

witness, countable skeleton, core rule set, finishing, expected size, arithmetical hierarchy
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- **Finishing read at one core rule is `Π⁰₂`-complete**, on the productive chain with returns, at
strictly positive proper laws with computable rows and irreducible mean matrices. -/
theorem EventChainWitness.exists_isPiComplete_rowMass_and_convergenceNorm_le_one :
    ∃ Q : Code → returnChain.ProperLaw, returnChain.Productive ∧ (∀ c, IsPositiveLaw (Q c)) ∧
      (∀ c, (returnChain.meanMatrix (Q c).rows).IsIrreducible) ∧
      (returnPresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
      IsPiComplete 2 fun c ↦ (∀ R ∈ ({0} : Set ℕ), returnChain.rowMass (Q c).rows {0} R = 1) ∧
        ∀ R : ({0} : Set ℕ),
          ((returnChain.meanMatrix (Q c).rows).firstEntranceKernel {0}).convergenceNorm R ≤ 1 := by
  obtain ⟨Q, ⟨-, hG, -⟩, hpos, hirr, hQ, -, h0⟩ := exists_isPiComplete_isFinishing_isIrreducible
  refine ⟨Q, hG, hpos, hirr, hQ, h0.of_eq fun c ↦ ?_⟩
  rw [← extinctionVector_eq_one_on_iff hG (hpos c) {0}]
  simp

/-- **Finite expected size read at one rule is `Σ⁰₂`-complete**, on the productive spine with
loops, whose rule `R_0` reaches every rule, at strictly positive proper laws with computable
rows. -/
theorem SpineLoopWitness.exists_isSigmaComplete_potential_firstEntranceKernel_ne_top :
    ∃ Q : Code → spineLoops.ProperLaw,
      ((∀ R, spineLoops.Reach (Sum.inl 0) R) ∧ spineLoops.Productive) ∧
      (∀ c, IsPositiveLaw (Q c)) ∧
      (spinePresentation Code).IsComputableRow (fun c ↦ (Q c).rows) ∧
      IsSigmaComplete 2 fun c ↦ ∀ R : ({Sum.inl 0} : Set (ℕ ⊕ ℕ)),
        ((spineLoops.meanMatrix (Q c).rows).firstEntranceKernel {Sum.inl 0}).potential
          (spineLoops.pieceExpectedCharge spineLoops.unitCharge (Q c).rows {Sum.inl 0}) R ≠ ⊤ := by
  obtain ⟨Q, ⟨hr, hG, -⟩, hpos, hQ, -, h, -⟩ := exists_isSigmaComplete_hasFiniteExpectedSize
  exact ⟨Q, ⟨hr, hG⟩, hpos, hQ, h.of_eq fun c ↦
    expectedSize_ne_top_iff_potential_firstEntranceKernel_of_reach (hpos c) {Sum.inl 0}
      fun T ↦ ⟨Sum.inl 0, rfl, hr T⟩⟩

end CountableSkeleton

end PricedGrammars
