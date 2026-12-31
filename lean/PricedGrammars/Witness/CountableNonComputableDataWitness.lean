/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableNonComputableSolvedChargeWitness
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Witness.CountableComputableEntriesWitness

/-!
# A charge and a share that are not computable, on the one-rule grammar

The solved charge at `R_0` of the pass/stop chain charged along the enumeration built from
halting is a point of `[0, ∞]` that is not computable
(`CountableSkeleton.ComputablePresentationWitness.chargedLfp_haltEnum_not_isComputable`).
This module names that value, shows that it lies in `(0, 1]`, and enters it as a datum of the
one-rule skeleton `R → a`: once as the charge at share one, once as the share at the unit charge.
In both cases the solved charge of `R → a` is not computable.

## Main definitions

* `CountableSkeleton.ComputablePresentationWitness.haltValue` — the solved charge at `R_0` of
  the pass/stop chain at the charge `enumCharge haltEnum` and the shares `enumShares`.

## Main results

All in the witness namespace `PricedGrammars.CountableSkeleton.ComputablePresentationWitness`.

* `haltValue_pos`, `haltValue_le_one`, `not_isComputable_haltValue` — the value is positive, at
  most one, and not computable (as a family over `Unit`).
* `chargedLfp_terminalRule_not_isComputable_of_charge` — on `R → a` at share one, with
  the charge equal to that value (a nonzero charge in `ℝ≥0`): the charge is not computable and
  the solved charge is not computable.
* `chargedLfp_terminalRule_not_isComputable_of_share` — on `R → a` at the unit charge,
  with the share equal to that value (a share in `(0, 1]`): the share is not computable and the
  solved charge is not computable.

## Modeling decisions

* **One number is a family over `Unit`**, as in the module of the value: "not computable" is
  `¬ ENNReal.IsComputable` of the constant family.
* **The charge is the value read in `ℝ≥0`** (`ENNReal.toNNReal`); the value is finite, so its
  coercion back to `[0, ∞]` is the value.
* **The share is the value itself**, not its inverse: the share is then at most one, so the
  one production of `R → a` has share scale at most one, and the solved charge is the inverse of
  the value.

## Scope

This module is a witness: one value on the one-rule grammar. It exhibits one charge and one
share that are not computable; it does not characterise the data whose solved charge is
computable (the equivalences are in
`PricedGrammars/Witness/CountableComputableEntriesWitness.lean`), and it states nothing about a
charge and a share that are both not computable.

## Tags

witness, countable skeleton, computable real, solved charge, charge, share
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness


/-- **The value that is not computable**: the solved charge at `R_0` of the pass/stop chain at
the charge along the enumeration built from halting and the shares `enumShares`. -/
def haltValue : ℝ≥0∞ := passStop.chargedLfp (enumCharge haltEnum) enumShares 0

/-- The value is positive. -/
theorem haltValue_pos : 0 < haltValue :=
  (ENNReal.pow_pos (ENNReal.inv_pos.2 (by simp)) (haltEnum 0 + 4)).trans_le
    (le_add_self.trans (iterate_enum_add_le_chargedLfp injective_haltEnum le_rfl))

/-- The value is at most one. -/
theorem haltValue_le_one : haltValue ≤ 1 := by
  rw [haltValue, chargedLfp_eq_iSup_iterate (hasPositiveRuleFloor_enum haltEnum),
    iSup_apply]
  refine iSup_le fun s ↦ ?_
  rw [iterate_enum]
  exact ENNReal.ofReal_le_one.2 ((enumIter_le_half injective_haltEnum s 0).trans (by norm_num))

/-- The value is not computable. -/
theorem not_isComputable_haltValue : ¬ ENNReal.IsComputable fun _ : Unit ↦ haltValue :=
  fun h ↦ not_isUpperSemicomputable_chargedLfp_haltEnum h.2

/-- **The charge `haltValue` is not computable, and neither is the solved charge it gives**: on the
one-rule skeleton `R → a` at share one, with the charge equal to `haltValue` read in `ℝ≥0`, the
charge is nonzero and not computable, and the solved charge is not computable. -/
theorem chargedLfp_terminalRule_not_isComputable_of_charge :
    haltValue.toNNReal ≠ 0 ∧
      (¬ ENNReal.IsComputable fun _ : Unit ↦ (haltValue.toNNReal : ℝ≥0∞)) ∧
      ¬ ENNReal.IsComputable fun _ : Unit ↦
        terminalRule.chargedLfp (fun _ _ ↦ haltValue.toNNReal) (fun _ _ ↦ 1) () := by
  have hcoe : (haltValue.toNNReal : ℝ≥0∞) = haltValue :=
    ENNReal.coe_toNNReal (chargedLfp_enum_ne_top injective_haltEnum)
  refine ⟨fun h ↦ haltValue_pos.ne' (by rw [← hcoe, h, ENNReal.coe_zero]), ?_, ?_⟩
  · rw [hcoe]
    exact not_isComputable_haltValue
  · rw [chargedLfp_terminalRule, hcoe]
    exact not_isComputable_haltValue

/-- **The share `haltValue` is not computable, and neither is the solved charge it gives**: on the
one-rule skeleton `R → a` at the unit charge, with the share equal to `haltValue`, the share is
positive, at most one and not computable, and the solved charge is not computable. -/
theorem chargedLfp_terminalRule_not_isComputable_of_share :
    0 < haltValue ∧ haltValue ≤ 1 ∧ (¬ ENNReal.IsComputable fun _ : Unit ↦ haltValue) ∧
      ¬ ENNReal.IsComputable fun _ : Unit ↦
        terminalRule.chargedLfp (fun _ _ ↦ 1) (fun _ _ ↦ haltValue) () := by
  refine ⟨haltValue_pos, haltValue_le_one, not_isComputable_haltValue, fun h ↦ ?_⟩
  rw [chargedLfp_terminalRule_share one_ne_zero, ENNReal.coe_one, one_div] at h
  have h' := h.inv
  simp only [inv_inv] at h'
  exact not_isComputable_haltValue h'

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
