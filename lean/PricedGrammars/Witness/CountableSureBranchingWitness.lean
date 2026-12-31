/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableBranchOrHaltDeficitWitness

/-!
# A lumpable supercritical law whose conditioned rows are not a law

The one-rule skeleton `S → ⟨S⟩⟨S⟩ | ε` (`BranchOrHaltDeficitWitness.branchOrHalt`) at the law
`(1, 0)`: every node branches. The skeleton is productive, the law is lumpable (one class), its
mean matrix is irreducible with the bounded Perron vector `𝟙` at eigenvalue `2`, and no derivation
finishes: `q = 0`. The conditioned rows `Q(p|S) Π q ^ c_p / q(S)` are then `0/0 = 0` at both
productions, so their row sum is `0`: the conditioned rows are not a law. Strict positivity of the
law (with productivity) or `q > 0` is needed for the conditioned law of a lumpable law to be
proper.

## Main definitions

* `CountableSkeleton.SureBranchingWitness.sureBranchLaw` — the law `(1, 0)`.
* `CountableSkeleton.SureBranchingWitness.boundedPerronVector` — `𝟙` at eigenvalue `2`.

## Main results

* `CountableSkeleton.SureBranchingWitness.productive` — the skeleton is productive.
* `CountableSkeleton.SureBranchingWitness.isLumpable` — the law is lumpable onto one class.
* `CountableSkeleton.SureBranchingWitness.meanMatrix_apply` — `M(S, S) = 2`;
  `CountableSkeleton.SureBranchingWitness.isIrreducible_meanMatrix` — irreducible.
* `CountableSkeleton.SureBranchingWitness.extinctionVector_eq_zero` — `q = 0`.
* `CountableSkeleton.SureBranchingWitness.tsum_extinctionDualRows` — the conditioned rows sum to
  `0` at `S`.
* `CountableSkeleton.SureBranchingWitness.conditionedRows_not_law` — the conjunction.

## Modeling decisions

* The law is a `ProperLaw` with the point mass at the branching production; the skeleton is the
  existing one-rule skeleton, not a copy.

## Scope

A witness: one rule, one law. It is not strictly positive; with a strictly positive law on a
productive skeleton the finishing probabilities are positive
(`CountableSkeleton.extinctionVector_pos`) and the conditioned rows are a law
(`CountableSkeleton.ProperLaw.conditionedLaw`).

## Tags

witness, conditioned law, lumpable, supercritical, finishing probabilities
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SureBranchingWitness

open BranchOrHaltDeficitWitness

/-- **The law that always branches**: `⟨S⟩⟨S⟩` with probability one, `ε` with probability zero. -/
def sureBranchLaw : branchOrHalt.ProperLaw where
  productionLaw _ := PMF.pure 0

theorem sureBranchLaw_rows (p : Fin 2) : sureBranchLaw.rows () p = if p = 0 then 1 else 0 := by
  simp [sureBranchLaw, ProperLaw.rows, PMF.pure_apply]

/-- **The skeleton `S → ⟨S⟩⟨S⟩ | ε` is productive**: `ε` derives the empty word. -/
theorem productive : branchOrHalt.Productive := fun _ =>
  IsProductive.step (1 : Fin 2) fun S h => by simp at h

/-- **The law `(1, 0)` on `S → ⟨S⟩⟨S⟩ | ε` is lumpable onto one class.** -/
theorem isLumpable : branchOrHalt.IsLumpable sureBranchLaw.rows (fun _ : Unit => ()) :=
  fun R R' _ _ => by cases R; cases R'; rfl

/-- **The mean number of children is two** under the law `(1, 0)` on `S → ⟨S⟩⟨S⟩ | ε`. -/
theorem meanMatrix_apply : branchOrHalt.meanMatrix sureBranchLaw.rows () () = 2 := by
  rw [CountableSkeleton.meanMatrix_apply, tsum_fintype, Fin.sum_univ_two]
  simp [sureBranchLaw, PMF.pure_apply]

/-- **The mean matrix of the law `(1, 0)` on `S → ⟨S⟩⟨S⟩ | ε` is irreducible.** -/
theorem isIrreducible_meanMatrix : (branchOrHalt.meanMatrix sureBranchLaw.rows).IsIrreducible :=
  fun R S => by
    cases R; cases S
    exact Relation.TransGen.single (by rw [meanMatrix_apply]; norm_num)

/-- **`𝟙` is a bounded Perron vector at eigenvalue `2`** of the mean matrix of the law `(1, 0)` on
`S → ⟨S⟩⟨S⟩ | ε`. -/
def boundedPerronVector : (branchOrHalt.meanMatrix sureBranchLaw.rows).BoundedPerronVector where
  radius := 2
  vec := 1
  eq := by
    funext R
    cases R
    rw [NonnegKernel.smul_apply, tsum_fintype, Fintype.sum_unique]
    simp [meanMatrix_apply]
  lower := ⟨1, one_pos, fun _ => by simp⟩
  upper := ⟨1, fun _ => by simp⟩

/-- **No derivation finishes** under the law `(1, 0)` on `S → ⟨S⟩⟨S⟩ | ε`: `q = 0`. -/
theorem extinctionVector_eq_zero : branchOrHalt.extinctionVector sureBranchLaw.rows = 0 :=
  le_antisymm (extinctionVector_le_of_generatingMap_le fun R => by
    cases R
    rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_two]
    simp [sureBranchLaw, PMF.pure_apply]) bot_le

/-- **The conditioned rows of the law `(1, 0)` on `S → ⟨S⟩⟨S⟩ | ε` sum to zero**: they are not a
law. -/
theorem tsum_extinctionDualRows :
    ∑' p, branchOrHalt.extinctionDualRows sureBranchLaw.rows () p = 0 := by
  rw [tsum_fintype, Fin.sum_univ_two]
  simp only [extinctionDualRows_apply, extinctionVector_eq_zero, Pi.zero_apply]
  simp [sureBranchLaw, PMF.pure_apply]

/-- **A lumpable, irreducible, supercritical law on a productive skeleton whose conditioned rows are
not a law.** Here the law is `(1, 0)` on `S → ⟨S⟩⟨S⟩ | ε`. -/
theorem conditionedRows_not_law :
    branchOrHalt.Productive ∧ branchOrHalt.IsLumpable sureBranchLaw.rows (fun _ : Unit => ()) ∧
      (branchOrHalt.meanMatrix sureBranchLaw.rows).IsIrreducible ∧
      boundedPerronVector.radius = 2 ∧
      branchOrHalt.extinctionVector sureBranchLaw.rows = 0 ∧
      ∑' p, branchOrHalt.extinctionDualRows sureBranchLaw.rows () p ≠ 1 :=
  ⟨productive, isLumpable, isIrreducible_meanMatrix, rfl, extinctionVector_eq_zero, by
    rw [tsum_extinctionDualRows]; exact zero_ne_one⟩

end SureBranchingWitness

end CountableSkeleton

end PricedGrammars
