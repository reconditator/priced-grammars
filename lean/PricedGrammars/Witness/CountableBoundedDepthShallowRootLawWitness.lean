/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableBoundedDepthRootLawWitness

/-!
# The bounded-depth witness: its charge-biased root laws at depths zero and one

On `R → ⟨S⟩ | a`, `S → b` at the law `(1/2, 1/2)` at `R` and the unit charge
(`CountableSkeleton.BoundedDepthRootLawWitness.stopAfterOne`,
`CountableSkeleton.BoundedDepthRootLawWitness.stopLaw`), the depth-`0` charge-biased root law at
`R` is `(1/2, 1/2)` and the depth-`1` one is `(1, 0)`; from depth `2` on it is `0`
(`CountableSkeleton.BoundedDepthRootLawWitness.chargeBiasedRootLaw_stopLaw_add_two`).

## Main results

All in `PricedGrammars.CountableSkeleton.BoundedDepthRootLawWitness`.
* `chargeBiasedRootLaw_stopLaw_zero` — the depth-`0` root law at `R` is `1/2` at both productions.
* `chargeBiasedRootLaw_stopLaw_one_stop`, `chargeBiasedRootLaw_stopLaw_one_halt` — the depth-`1`
  root law at `R` is `1` at `⟨S⟩` and `0` at `a`.

## Modeling decisions

* The production `⟨S⟩` of `R` is `0 : Fin 2` and `a` is `1 : Fin 2`, as in the witness module.

## Scope

A witness: one law at the unit charge.

## Tags

witness, countable skeleton, charge-biased root law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundedDepthRootLawWitness

/-- **The depth-`0` root law at `R` is `(1/2, 1/2)`.** Here `R → ⟨S⟩` has probability `1/2` and the
charge is the unit charge. -/
theorem chargeBiasedRootLaw_stopLaw_zero (p : Fin 2) :
    stopLaw.chargeBiasedRootLaw stopAfterOne.unitCharge 0 false p = 2⁻¹ := by
  rw [ProperLaw.chargeBiasedRootLaw_apply, generationChargeThrough_zero, pow_zero, one_smul,
    chargePerNode_stopLaw, stopLaw_rows_false]
  simp [unitCharge]

/-- The depth-`1` denominator at `R`: `(M_Q d^γ_Q)(R) = 1/2`. Here `R → ⟨S⟩` has probability `1/2`
and the charge is the unit charge. -/
theorem meanMatrix_smul_chargePerNode_stopLaw :
    (stopAfterOne.meanMatrix stopLaw.rows ^ 1 •
      stopAfterOne.chargePerNode stopAfterOne.unitCharge stopLaw.rows) false = 2⁻¹ := by
  rw [pow_one, chargePerNode_stopLaw, meanMatrix_smul]
  simp

/-- **The depth-`1` root law at `R` is `1` at `⟨S⟩`.** Here `R → ⟨S⟩` has probability `1/2` and the
charge is the unit charge. -/
theorem chargeBiasedRootLaw_stopLaw_one_stop :
    stopLaw.chargeBiasedRootLaw stopAfterOne.unitCharge 1 false (0 : Fin 2) = 1 := by
  rw [ProperLaw.chargeBiasedRootLaw_apply, meanMatrix_smul_chargePerNode_stopLaw,
    generationChargeThrough_succ, pow_zero, one_smul, chargePerNode_stopLaw, stopLaw_rows_false]
  have hsupp : (stopAfterOne.mult false (0 : Fin 2)).support = {true} := by
    ext b; cases b <;> simp [stopAfterOneMult]
  rw [hsupp, Finset.sum_singleton]
  simp only [stopAfterOneMult, Matrix.cons_val_zero, Finsupp.single_eq_same, Nat.cast_one,
    mul_one]
  exact ENNReal.div_self (by simp) (by simp)

/-- **The depth-`1` root law at `R` is `0` at `a`.** Here `R → ⟨S⟩` has probability `1/2` and the
charge is the unit charge. -/
theorem chargeBiasedRootLaw_stopLaw_one_halt :
    stopLaw.chargeBiasedRootLaw stopAfterOne.unitCharge 1 false (1 : Fin 2) = 0 := by
  rw [ProperLaw.chargeBiasedRootLaw_apply, generationChargeThrough_succ]
  have hsupp : (stopAfterOne.mult false (1 : Fin 2)).support = ∅ := by
    ext b; simp [stopAfterOneMult]
  rw [hsupp, Finset.sum_empty, mul_zero, ENNReal.zero_div]

end BoundedDepthRootLawWitness

end CountableSkeleton

end PricedGrammars
