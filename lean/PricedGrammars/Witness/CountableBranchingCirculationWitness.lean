/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation

/-!
# A circulation of finite total that no visit makes

Two rules, `false → a | b` and `true → ⟨true⟩⟨true⟩ | c`, every production of probability `1/2`. The
counts `1/2` on every production conserve flow from `false`, have the rows of the law and a finite
total, but the law never visits `true` from `false`. The mean matrix of the law has the entry one
from `true` to itself, so a constant circulation there is possible; on a productive skeleton with at
most one reference per production, at a strictly positive law, a finite total excludes it
(`CountableSkeleton.ruleMass_eq_treeLawVisitation_of_tsum_ruleMass_ne_top`).

## Main results

* `CountableSkeleton.UnreachedCirculationWitness.branch_counterexample` — the facts together.

## Modeling decisions

* The rules are the two truth values, the productions of each the two truth values; the production
  `true` of the rule `true` has two references to it.

## Scope

* One skeleton with two references in one production.

## Tags

witness, flow conservation, circulation, visitation, branching
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnreachedCirculationWitness

/-- **The skeleton**: `false → a | b` and `true → ⟨true⟩⟨true⟩ | c`. -/
abbrev branchSkeleton : CountableSkeleton Bool where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R p := if R ∧ p then Finsupp.single true 2 else 0

/-- **The law**: every production has probability `1/2`. -/
def branchLaw : branchSkeleton.ProperLaw where
  productionLaw _ := PMF.uniformOfFintype Bool

/-- **The counts** `1/2` on every production. -/
def branchFlow : ∀ R, branchSkeleton.Production R → ℝ≥0∞ := fun _ _ => 2⁻¹

/-- The rows of the law are `1/2`. -/
theorem branchLaw_rows (R p : Bool) : branchLaw.rows R p = 2⁻¹ := by
  change PMF.uniformOfFintype Bool p = _
  rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

/-- The rule masses of the counts are one. Here, on the skeleton `branchSkeleton`, every count is
`1/2`. -/
theorem branch_ruleMass (R : Bool) : branchSkeleton.ruleMass branchFlow R = 1 := by
  rw [ruleMass_apply, tsum_bool]
  exact ENNReal.inv_two_add_inv_two

/-- The mean matrix is one from `true` to itself and zero elsewhere. Here, on the skeleton
`branchSkeleton`, every production has probability `1/2`. -/
theorem branch_meanMatrix (T S : Bool) :
    branchSkeleton.meanMatrix branchLaw.rows T S = if T ∧ S then 1 else 0 := by
  rw [meanMatrix_apply, tsum_bool, branchLaw_rows, branchLaw_rows]
  cases T <;> cases S <;> simp [ENNReal.inv_mul_cancel]

/-- The law never visits `true` from `false`. Here, on the skeleton `branchSkeleton`, every
production has probability `1/2`. -/
theorem branch_treeLawVisitation :
    branchSkeleton.treeLawVisitation branchLaw.rows false true = 0 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply]
  refine ENNReal.tsum_eq_zero.2 fun n => ?_
  cases n with
  | zero => exact NonnegKernel.one_apply_of_ne (by decide)
  | succ n =>
    rw [pow_succ', NonnegKernel.mul_apply]
    exact ENNReal.tsum_eq_zero.2 fun j => by rw [branch_meanMatrix]; simp

/-- **A finite total does not give the visitation when a production has two references**: the counts
have the rows of a strictly positive law on a productive skeleton, conserve flow with root mass at
`false` and have the total `2`; the rule mass of `true` is one and its visitation zero. -/
theorem branch_counterexample :
    branchSkeleton.RefsBoundedBy 2 ∧ ¬ branchSkeleton.RefsBoundedBy 1 ∧
      branchSkeleton.Productive ∧ IsPositiveLaw branchLaw ∧
      (∀ R p, branchFlow R p = branchSkeleton.ruleMass branchFlow R * branchLaw.rows R p) ∧
      branchSkeleton.ConservesFlow branchFlow (Pi.single false 1) ∧
      ∑' R, branchSkeleton.ruleMass branchFlow R = 2 ∧
      (∀ R, branchSkeleton.ruleMass branchFlow R = 1) ∧
      branchSkeleton.treeLawVisitation branchLaw.rows false true = 0 := by
  refine ⟨fun R p => ?_, fun h => ?_, fun R => ?_, fun R p => ?_,
    fun R p => by rw [branch_ruleMass, branchLaw_rows, one_mul]; rfl, fun R => ?_, ?_,
    branch_ruleMass, branch_treeLawVisitation⟩
  · cases R <;> cases p <;> simp [refCount]
  · have := h (R := true) true
    simp [refCount] at this
  · refine .step (R := R) false fun S hS => absurd ?_ hS
    simp
  · have := branchLaw_rows R p
    rw [ProperLaw.rows_apply] at this
    rw [this]; simp
  · rw [branch_ruleMass, countInflow, tsum_bool]
    cases R <;> simp [meanMatrix_apply, branchFlow, ENNReal.inv_mul_cancel]
  · simp only [branch_ruleMass, tsum_bool]; exact one_add_one_eq_two

end UnreachedCirculationWitness

end CountableSkeleton

end PricedGrammars
