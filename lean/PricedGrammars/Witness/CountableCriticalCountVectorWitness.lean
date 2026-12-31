/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Witness.CountableBranchOrHaltDeficitWitness
import Mathlib.Algebra.BigOperators.Fin

/-!
# A count vector whose plug-in estimate is not a closed share profile

On the one-rule skeleton `S → ⟨S⟩⟨S⟩ | ε`
(`CountableSkeleton.BranchOrHaltDeficitWitness.branchOrHalt`), the count vector with one use of
each production has rule total `2`, finite. Its count system reads `2·x = (1 + 2·x) + 1` at the unit
charge, which has no finite solution, so the least solution is `∞` at `S`. The share map at counts
read there has the denominator `∞` and the row `(∞/∞, 1/∞) = (0, 0)`, which sums to `0`: the
plug-in estimate of this count vector is not a closed share profile, at the unit charge (positive)
and at every base profile. So the finiteness of the least solution of the count system cannot be
dropped from `CountableSkeleton.countSystemShares_isClosedShareProfile`.

## Main results

* `CountableSkeleton.CriticalCountVectorWitness.not_isClosedShareProfile_countSystemShares` — the
  unit charge is positive, the rule total of the count vector `(1, 1)` is finite, the least
  solution of its count system is `∞` at `S`, and the plug-in estimate at every base profile is not
  a closed share profile.

## Modeling decisions

* The count vector is written as the constant `1` on the two productions.

## Scope

* A witness: one skeleton, one count vector, the unit charge.

## Tags

witness, countable skeleton, count vector, count system, plug-in estimate, closed share profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CriticalCountVectorWitness

open BranchOrHaltDeficitWitness

/-- **The finiteness of the least solution of the count system cannot be dropped**: on
`S → ⟨S⟩⟨S⟩ | ε` at the unit charge, the count vector `(1, 1)` has a finite rule total, the least
solution of its count system is `∞` at `S`, and its plug-in estimate at every base profile is not a
closed share profile. -/
theorem not_isClosedShareProfile_countSystemShares (m0 : ∀ R, branchOrHalt.Production R → ℝ≥0∞) :
    branchOrHalt.IsPositiveCharge branchOrHalt.unitCharge ∧
      (∀ R, branchOrHalt.ruleMass (fun _ _ => 1) R ≠ ⊤) ∧
      branchOrHalt.countSystemSolution branchOrHalt.unitCharge (fun _ _ => 1) () = ⊤ ∧
      ¬ branchOrHalt.IsClosedShareProfile
        (branchOrHalt.countSystemShares branchOrHalt.unitCharge m0 (fun _ _ => 1)) := by
  have hmass : branchOrHalt.ruleMass (fun _ _ => (1 : ℝ≥0∞)) () = 2 := by
    rw [ruleMass_apply, tsum_fintype, Fin.sum_univ_two]
    norm_num
  have hx : branchOrHalt.countSystemSolution branchOrHalt.unitCharge (fun _ _ => 1) () = ⊤ := by
    have h := isCountSystemSolution_countSystemSolution branchOrHalt.unitCharge
      (fun _ _ => (1 : ℝ≥0∞)) () (by rw [hmass]; norm_num) (by rw [hmass]; norm_num)
    rw [hmass, tsum_fintype, Fin.sum_univ_two, one_mul, one_mul,
      BranchOrHaltDeficitWitness.prodCharge_zero, BranchOrHaltDeficitWitness.prodCharge_one] at h
    by_contra hne
    have h2 := ENNReal.mul_ne_top (a := 2) (by norm_num) hne
    have h3 : 2 * branchOrHalt.countSystemSolution branchOrHalt.unitCharge (fun _ _ => 1) () + 0 =
        2 * branchOrHalt.countSystemSolution branchOrHalt.unitCharge (fun _ _ => 1) () + 2 := by
      rw [add_zero]
      nth_rw 1 [h]
      ring
    have h4 := (ENNReal.add_right_inj h2).mp h3
    norm_num at h4
  refine ⟨isPositiveCharge_unitCharge, fun _ => by rw [hmass]; norm_num, hx, fun h => ?_⟩
  have hrow := h ()
  rw [shareScale_apply, tsum_fintype, Fin.sum_univ_two] at hrow
  simp only [countSystemShares, shareAtCounts, hmass, two_ne_zero, if_false, one_mul,
    tsum_fintype, Fin.sum_univ_two] at hrow
  rw [BranchOrHaltDeficitWitness.prodCharge_zero, BranchOrHaltDeficitWitness.prodCharge_one,
    hx] at hrow
  norm_num at hrow

end CriticalCountVectorWitness

end CountableSkeleton

end PricedGrammars
