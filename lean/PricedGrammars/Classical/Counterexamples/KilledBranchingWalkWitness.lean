/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.KilledBranchingWalk

/-!
# Killed branching walks with least mean one that survive

Two witnesses for the hypotheses of the extinction criterion
`KilledBranchingWalk.extinctionVector_eq_one_iff`.

* Every particle has exactly two children, one at its own position and one a step below. The least
  mean `inf_{z ≥ 1} mp(z)`, `mp(z) = 1 + 1/z`, is at most `1`, the total offspring is nondegenerate
  (always two children), and yet no line ever dies: the child at the same position is immortal. So
  the criterion needs its hypothesis that the mean step measure has a step up or no step down.
* Every particle has exactly one child, a step above. Then `mp(1) = 1` and no line ever dies: the
  criterion needs a nondegenerate total offspring.

## Main results

* `Counterexample.KilledBranchingWalk.iInf_le_one_and_extinctionVector_eq_zero` — the first walk
  has offspring probabilities summing to one, a nondegenerate total offspring, least mean at most
  one, and extinction vector `0`.
* `Counterexample.KilledBranchingWalk.stepGenFun_one_and_extinctionVector_stepUp_eq_zero` — the
  second walk has a step up, `mp(1) = 1` and extinction vector `0`.

## Modeling decisions

* One offspring type (`Unit`) of probability one, with children counts
  `Finsupp.single 0 1 + Finsupp.single (-1) 1`, respectively `Finsupp.single 1 1`.

## Scope

* The value `1` of the least mean is shown as an upper bound only; the lower bound `mp(z) > 1` is
  not needed for the witness.

## Tags

branching random walk, killed, extinction, counterexample, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel KilledBranchingWalk

namespace Counterexample.KilledBranchingWalk

/-- The children counts: one child at the same position and one a step below. -/
def stayAndStepDown : Unit → ℤ →₀ ℕ := fun _ => Finsupp.single 0 1 + Finsupp.single (-1) 1

/-- **The walk that stays and steps down survives**: offspring probabilities summing to one, a
nondegenerate total offspring, least mean at most one, and extinction vector `0`. -/
theorem iInf_le_one_and_extinctionVector_eq_zero :
    ∑ p, (fun _ : Unit => (1 : ℝ≥0)) p = 1 ∧
      (∃ p, (fun _ : Unit => (1 : ℝ≥0)) p ≠ 0 ∧ ((stayAndStepDown p).sum fun _ k => k) ≠ 1) ∧
      ⨅ z : Set.Ici (1 : ℝ),
        ENNReal.ofReal (stepGenFun (meanStep (fun _ => 1) stayAndStepDown) z) ≤ 1 ∧
      extinctionVector (fun _ => 1) stayAndStepDown = 0 := by
  have hmean : ∀ j, meanStep (fun _ : Unit => (1 : ℝ≥0)) stayAndStepDown j =
      (if j = 0 then 1 else 0) + if j = -1 then 1 else 0 := fun j => by
    rw [meanStep_apply]
    simp [stayAndStepDown, Finsupp.single_apply, eq_comm]
  refine ⟨by simp, ⟨(), one_ne_zero, ?_⟩, ?_, ?_⟩
  · simp [stayAndStepDown, Finsupp.sum_add_index']
  · refine (iInf_Ici_stepGenFun_le_of_forall_pos fun j hj => ?_).trans ?_
    · rw [hmean]; simp [show j ≠ 0 by omega, show j ≠ -1 by omega]
    · rw [hmean]; simp
  · refine le_antisymm (OrderHom.lfp_le _ fun n => ?_) zero_le
    rw [generatingMap_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, ENNReal.coe_one, one_mul,
      Pi.zero_apply, nonpos_iff_eq_zero]
    refine Finset.prod_eq_zero (i := 0) ?_ ?_
    · simp [stayAndStepDown, Finsupp.mem_support_iff]
    · simp [extendOne, stayAndStepDown]

/-- The children counts of the second walk: one child a step above. -/
def stepUp : Unit → ℤ →₀ ℕ := fun _ => Finsupp.single 1 1

/-- **The walk with one child a step above never dies**: a step up of positive mass,
`mp(1) = 1`, and extinction vector `0` (its total offspring is degenerate). -/
theorem stepGenFun_one_and_extinctionVector_stepUp_eq_zero :
    meanStep (fun _ : Unit => (1 : ℝ≥0)) stepUp 1 ≠ 0 ∧
      stepGenFun (meanStep (fun _ : Unit => (1 : ℝ≥0)) stepUp) 1 = 1 ∧
      extinctionVector (fun _ => 1) stepUp = 0 := by
  have hmean : ∀ j, meanStep (fun _ : Unit => (1 : ℝ≥0)) stepUp j = if j = 1 then 1 else 0 :=
    fun j => by
      rw [meanStep_apply]
      simp [stepUp, Finsupp.single_apply, eq_comm]
  refine ⟨by rw [hmean]; simp, ?_, ?_⟩
  · have hsupp : (meanStep (fun _ : Unit => (1 : ℝ≥0)) stepUp).support = {1} := by
      ext j; simp [Finsupp.mem_support_iff, hmean]
    rw [stepGenFun_apply, hsupp, Finset.sum_singleton, hmean]; simp
  · refine le_antisymm (OrderHom.lfp_le _ fun n => ?_) zero_le
    rw [generatingMap_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, ENNReal.coe_one, one_mul,
      Pi.zero_apply, nonpos_iff_eq_zero]
    refine Finset.prod_eq_zero (i := 1) ?_ ?_
    · simp [stepUp]
    · simp only [extendOne, stepUp, Finsupp.single_eq_same, pow_one]
      rw [if_pos (by positivity)]
      rfl

end Counterexample.KilledBranchingWalk
