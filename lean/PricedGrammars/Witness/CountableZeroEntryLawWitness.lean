/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableMergeWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Witness.CountableSolvedChargeContinuumFloorWitness

/-!
# A law with a zero entry prices nothing, and the floor of the pass/stop chain

*A law with a zero entry.* On `S → ⟨S⟩ | a` at the unit charge the law that always stops has the
expected charge `1`, and at that vector its family has share scale one; but no shares price it: the
pricing output at a solved charge of unnormalised shares is strictly positive.

*The floor of the pass/stop chain.* The charge `1` on the stop and `c^{−n}` on the pass of `R_n`,
`c > 0`, has a charge floor exactly at `c ≤ 1`.

## Main results

* `CountableSkeleton.ZeroEntryLawWitness.stopLaw_point_and_not_priced` — the point of the family,
  and that no solved pair has the law as its output.
* `CountableSkeleton.ZeroEntryLawWitness.hasChargeFloor_passCharge_iff` — the floor.

## Modeling decisions

* The skeleton is `CountableSkeleton.MergeWitness.passRule`, whose production `true` is `⟨S⟩` and
  `false` is `a`. A solved pair is `CountableSkeleton.IsSolvedPair`: unnormalised shares with a
  fixed point finite and positive at every rule.

## Scope

* Two witnesses, with no claim about other laws or chains.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ZeroEntryLawWitness

open MergeWitness SolvedChargeContinuumWitness

/-- **The law that always stops** on `S → ⟨S⟩ | a`. -/
noncomputable def stopLaw : passRule.ProperLaw where
  productionLaw _ := PMF.pure false

private theorem stopLaw_rows (R : Unit) (b : Bool) :
    stopLaw.rows R b = if b = false then 1 else 0 := by
  refine (PMF.pure_apply false b).trans ?_
  congr

/-- The expected charge of the law that always stops on `S → ⟨S⟩ | a` is `1` at the unit charge. -/
theorem expectedCharge_stopLaw :
    passRule.expectedCharge passRule.unitCharge stopLaw.rows = 1 := by
  funext R
  have hM : ∀ y : Unit → ℝ≥0∞, (passRule.meanMatrix stopLaw.rows • y) R = 0 := fun y => by
    rw [meanMatrix_smul_apply]
    change ∑' b : Bool, _ = _
    rw [tsum_bool, stopLaw_rows, stopLaw_rows]
    simp
  rw [expectedCharge_eq, Pi.add_apply, hM, add_zero, chargePerNode_apply]
  change ∑' b : Bool, _ = _
  rw [tsum_bool, stopLaw_rows, stopLaw_rows]
  simp [unitCharge]

/-- **The law that always stops, which has a zero entry, has the point of its family and is priced
by no shares**: on `S → ⟨S⟩ | a` at the unit charge the expected charge of the law that always stops
is `1`, its family has share scale one there, and the law is the pricing output of no solved pair.
-/
theorem stopLaw_point_and_not_priced :
    ¬ IsPositiveLaw stopLaw ∧
      passRule.expectedCharge passRule.unitCharge stopLaw.rows = 1 ∧
      (∀ R, passRule.shareScale (passRule.lawFamily passRule.unitCharge stopLaw
        (passRule.expectedCharge passRule.unitCharge stopLaw.rows)) R = 1) ∧
      ∀ (γ : ∀ R, passRule.Production R → ℝ≥0) (m : ∀ R, passRule.Production R → ℝ≥0∞)
        (y : Unit → ℝ≥0∞), passRule.IsSolvedPair γ m y →
        passRule.pricingOutput γ m y ≠ stopLaw.rows := by
  have hn : ¬ IsPositiveLaw stopLaw := fun h => by
    have h1 := h () true
    change 0 < stopLaw.rows () true at h1
    rw [stopLaw_rows] at h1
    simp at h1
  refine ⟨hn, expectedCharge_stopLaw, fun R => ?_, fun γ m y h hQ =>
    hn (h.isPositiveLaw_of_pricingOutput_eq hQ)⟩
  rw [shareScale_lawFamily, ← expectedCharge_eq, expectedCharge_stopLaw]
  simp

/-- **The pass/stop chain's charge has a floor exactly at `c ≤ 1`**: the charge `1` on the stop and
`c^{−n}` on the pass of `R_n`, with `c ≠ 0`. -/
theorem hasChargeFloor_passCharge_iff {c : ℝ≥0} (hc : c ≠ 0) (bs : ℕ) :
    (passChain bs).HasChargeFloor (passCharge c) ↔ c ≤ 1 := by
  refine ⟨fun h => not_lt.1 fun h1 => not_hasChargeFloor h1 bs h, fun h =>
    ⟨1, one_pos, fun n b => ?_⟩⟩
  cases b
  · exact le_rfl
  · exact one_le_pow₀ ((one_le_inv₀ (pos_iff_ne_zero.2 hc)).2 h)

end ZeroEntryLawWitness

end CountableSkeleton

end PricedGrammars
