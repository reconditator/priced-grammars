/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Countable.FiniteRuleDeficitPotential
import PricedGrammars.Countable.FiniteRuleUniqueness
import PricedGrammars.Countable.WalkSkeleton

/-!
# The deficit of a share scale below one: branch or halt

The one-rule grammar `S → ⟨S⟩⟨S⟩ | ε` (the grammar of `CriticalPair.branchOrHalt`, here as a
countable skeleton on `Unit`) at the unit charge and the unnormalised shares `(33/50, 7/50)`, of
share scale `4/5`. The solved charge is `x = 5` (`(33/50)/11 + (7/50)/1 = 1/5`), and the pricing
output is the law `(3/10, 7/10)`, of mean `3/5` and expected charge `5/2`. The excess of the solved
charge over the law's expected charge is the potential of the deficit times `x`:
`5 − 5/2 = Σ_n (3/5)^n·(1/5)·5`. At `x` the killing of the spine at a node is `1/5`; the share
`Γ̄_P/x` of the solved charge carried by the law's own expected charge is `1/2`.

## Main definitions

* `CountableSkeleton.BranchOrHaltDeficitWitness.branchOrHalt` — the skeleton (productions
  `Fin 2`: `0` is `⟨S⟩⟨S⟩`, `1` is `ε`).
* `CountableSkeleton.BranchOrHaltDeficitWitness.deficitShares` — the shares `(33/50, 7/50)`.

## Main results

* `CountableSkeleton.BranchOrHaltDeficitWitness.shareScale_deficitShares` — share scale `4/5`.
* `CountableSkeleton.BranchOrHaltDeficitWitness.isSolvedCharge_five` — `x = 5` is a solved
  charge; `CountableSkeleton.BranchOrHaltDeficitWitness.eq_five` — the only one.
* `CountableSkeleton.BranchOrHaltDeficitWitness.pricingOutput_five` — the pricing output is the
  law `(3/10, 7/10)`.
* `CountableSkeleton.BranchOrHaltDeficitWitness.expectedCharge_five` — the law's expected
  charge is `5/2`; `CountableSkeleton.BranchOrHaltDeficitWitness.expectedCharge_div_five` —
  half of `x`.
* `CountableSkeleton.BranchOrHaltDeficitWitness.spineKilling_five` — the killing at `x`
  is `1/5`.
* `CountableSkeleton.BranchOrHaltDeficitWitness.potential_deficit_five` — the potential of the
  share scale's deficit times `x`, `(1 − 4/5)·5`, is `5/2`, so the identity
  `CountableSkeleton.expectedCharge_add_potential_eq_of_finite` reads `5/2 + 5/2 = 5`.

## Modeling decisions

* The pair `(0.3, 0.7)` is the LAW, the pricing output at `x = 5`; the shares that produce it
  are `(0.66, 0.14)`. Values are written as `ENNReal.ofReal` of rationals.

## Scope

A witness: one rule, one charge, one share vector. The probability that the spine eventually stops
is not a declared object here; only its value `Γ̄_P/x` is computed.

## Tags

witness, killing, share scale, solved charge, potential, finite grammar
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BranchOrHaltDeficitWitness

/-- **Branch or halt**: one rule `S`, the productions `⟨S⟩⟨S⟩` and `ε`. -/
abbrev branchOrHalt : CountableSkeleton Unit where
  Production _ := Fin 2
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ := ![Finsupp.single () 2, 0]

/-- The unnormalised shares `(33/50, 7/50)`. -/
def deficitShares : ∀ _ : Unit, Fin 2 → ℝ≥0∞ :=
  fun _ => ![ENNReal.ofReal (33 / 50), ENNReal.ofReal (7 / 50)]

theorem prodCharge_zero (x : Unit → ℝ≥0∞) :
    branchOrHalt.prodCharge branchOrHalt.unitCharge x (R := ()) 0 = 1 + 2 * x () := by
  simp [prodCharge, unitCharge]

theorem prodCharge_one (x : Unit → ℝ≥0∞) :
    branchOrHalt.prodCharge branchOrHalt.unitCharge x (R := ()) 1 = 1 := by
  simp [prodCharge, unitCharge]

/-- **The share scale of the shares `(33/50, 7/50)` is `4/5`.** -/
theorem shareScale_deficitShares :
    branchOrHalt.shareScale deficitShares () = ENNReal.ofReal (4 / 5) := by
  rw [shareScale, tsum_fintype, Fin.sum_univ_two]
  simp only [deficitShares, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **`x = 5` is a solved charge.** Here the charge is the unit charge and the shares are
`(33/50, 7/50)`. -/
theorem isSolvedCharge_five :
    branchOrHalt.IsSolvedCharge branchOrHalt.unitCharge deficitShares (fun _ => 5) where
  pos _ := by norm_num
  ne_top _ := by norm_num
  fixed := by
    funext u
    rw [chargedPhiAtShares_apply, tsum_fintype, Fin.sum_univ_two, prodCharge_zero, prodCharge_one]
    simp only [deficitShares, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      div_one]
    rw [show (1 : ℝ≥0∞) + 2 * 5 = ENNReal.ofReal 11 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num

/-- **The solved charge is unique.** Here the charge is the unit charge and the shares are
`(33/50, 7/50)`. -/
theorem eq_five {y : Unit → ℝ≥0∞}
    (hy : branchOrHalt.IsSolvedCharge branchOrHalt.unitCharge deficitShares y) :
    y = fun _ => 5 :=
  hy.eq_of_finite isSolvedCharge_five isPositiveCharge_unitCharge fun _ => by
    rw [shareScale_deficitShares]
    exact ENNReal.ofReal_le_one.2 (by norm_num)

/-- **The pricing output is the law `(3/10, 7/10)`.** Here the charge is the unit charge and the
shares are `(33/50, 7/50)`. -/
theorem pricingOutput_five :
    branchOrHalt.pricingOutput branchOrHalt.unitCharge deficitShares (fun _ => 5) () 0 =
        ENNReal.ofReal (3 / 10) ∧
      branchOrHalt.pricingOutput branchOrHalt.unitCharge deficitShares (fun _ => 5) () 1 =
        ENNReal.ofReal (7 / 10) := by
  simp only [pricingOutput, prodCharge_zero, prodCharge_one, deficitShares, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one]
  rw [show (1 : ℝ≥0∞) + 2 * 5 = ENNReal.ofReal 11 by norm_num,
    show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num)]
  constructor <;> norm_num

theorem pricingOutput_five_apply (p : Fin 2) :
    branchOrHalt.pricingOutput branchOrHalt.unitCharge deficitShares (fun _ => 5) () p =
      ![ENNReal.ofReal (3 / 10), ENNReal.ofReal (7 / 10)] p := by
  fin_cases p
  · exact pricingOutput_five.1
  · exact pricingOutput_five.2

/-- **The law's expected charge is `5/2`.** Here the charge is the unit charge and the shares are
`(33/50, 7/50)`. -/
theorem expectedCharge_five :
    branchOrHalt.expectedCharge branchOrHalt.unitCharge
      (branchOrHalt.pricingOutput branchOrHalt.unitCharge deficitShares (fun _ => 5)) () =
        ENNReal.ofReal (5 / 2) := by
  rw [expectedCharge_eq_of_tsum_mul_refCount_eq (r := ENNReal.ofReal (3 / 5)) (d := 1)]
  · rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · intro u
    rw [tsum_fintype, Fin.sum_univ_two, pricingOutput_five_apply, pricingOutput_five_apply]
    simp only [refCount, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp only [Finsupp.degree_single, Nat.cast_ofNat, map_zero, Nat.cast_zero, mul_zero,
      add_zero]
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · intro u
    rw [chargePerNode_apply, tsum_fintype, Fin.sum_univ_two, pricingOutput_five_apply,
      pricingOutput_five_apply]
    simp only [unitCharge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ENNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- **Half of the solved charge is the law's own expected charge**: `Γ̄_P/x = 1/2`. Here the charge
is the unit charge and the shares are `(33/50, 7/50)`. -/
theorem expectedCharge_div_five :
    branchOrHalt.expectedCharge branchOrHalt.unitCharge
      (branchOrHalt.pricingOutput branchOrHalt.unitCharge deficitShares (fun _ => 5)) () / 5 =
        ENNReal.ofReal (1 / 2) := by
  rw [expectedCharge_five, show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **The killing at `x = 5` is `1/5`**: the charge per node `1` over the solved charge. Here the
charge is the unit charge and the shares are `(33/50, 7/50)`. -/
theorem spineKilling_five :
    branchOrHalt.spineKilling branchOrHalt.unitCharge deficitShares (fun _ => 5) () =
      ENNReal.ofReal (1 / 5) := by
  rw [spineKilling_apply, chargePerNode_apply, tsum_fintype, Fin.sum_univ_two,
    pricingOutput_five_apply, pricingOutput_five_apply]
  simp only [unitCharge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ENNReal.coe_one, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by
    norm_num, ← ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- **The potential of the share scale's deficit is `5/2`**: `Σ_n M_P^n ((1 − 4/5)·5) = 5/2`, the
excess `x − Γ̄_P` of the identity. Here the charge is the unit charge and the shares are
`(33/50, 7/50)`. -/
theorem potential_deficit_five :
    (branchOrHalt.meanMatrix
        (branchOrHalt.pricingOutput branchOrHalt.unitCharge deficitShares (fun _ => 5))).potential
      (fun R => (1 - branchOrHalt.shareScale deficitShares R) * 5) () = ENNReal.ofReal (5 / 2) := by
  have h := expectedCharge_add_potential_eq_of_finite isPositiveCharge_unitCharge
    isSolvedCharge_five (fun _ => by
      rw [shareScale_deficitShares]; exact ENNReal.ofReal_le_one.2 (by norm_num))
  have h' := congrFun h ()
  rw [Pi.add_apply, expectedCharge_five] at h'
  have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal (5 / 2) + ENNReal.ofReal (5 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h'.trans h5)

end BranchOrHaltDeficitWitness

end CountableSkeleton

end PricedGrammars
