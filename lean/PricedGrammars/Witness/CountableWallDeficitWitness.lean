/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Witness.CountableExactnessTestWitness
import PricedGrammars.Countable.WallDeficit

/-!
# A witness: the wall deficit at a law that does not condense

On the one-rule skeleton `S → ε | ⟨S⟩⟨S⟩` of `CountableSkeleton.ExactnessTestWitness.binarySkeleton`
(production `false` is `ε`, production `true` is `⟨S⟩⟨S⟩`) take the law `(0.7, 0.3)`: probability
`3/10` on `⟨S⟩⟨S⟩` and `7/10` on `ε`. Its mean is `3/5`. At the unit charge, as the share scale
falls to `3/5`, the unnormalised read-off `𝔰·sp^𝔰` tends to the wall shares `3/5` on `⟨S⟩⟨S⟩` and
`0` on `ε`, of share scale `3/5`: short of share scale one by `2/5`.

## Main definitions

* `CountableSkeleton.ExactnessTestWitness.deficitLaw` — the law `3/10` on `⟨S⟩⟨S⟩`, `7/10` on `ε`.

## Main results

* `CountableSkeleton.ExactnessTestWitness.tsum_mul_refCount_deficitLaw` — the mean number of
  references is `3/5`.
* `CountableSkeleton.ExactnessTestWitness.tendsto_smul_shareScaleReadOff_deficitLaw` — at the unit
  charge `𝔰·sp^𝔰` tends to `3/5` on `⟨S⟩⟨S⟩` and to `0` on `ε` as `𝔰 ↓ 3/5`.
* `CountableSkeleton.ExactnessTestWitness.shareScale_wallShares_deficitLaw` — the wall shares have
  share scale `3/5`, and `3/5 + 2/5 = 1`: the deficit is `2/5`.

## Modeling decisions

* The law is a `CountableSkeleton.ProperLaw` with rows written as exact fractions; the read-off is
  `CountableSkeleton.shareScaleReadOff` at `CountableSkeleton.unitCharge`.

## Scope

A witness on one rule at one law; the general statement is
`CountableSkeleton.tendsto_smul_shareScaleReadOff_of_tsum_mul_refCount_eq`.

## Tags

witness, countable skeleton, one rule, wall, wall deficit
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ExactnessTestWitness

/-- **The law `(0.7, 0.3)`** on `S → ε | ⟨S⟩⟨S⟩`: probability `3/10` on `⟨S⟩⟨S⟩` (production
`true`) and `7/10` on `ε` (production `false`). -/
def deficitLaw : binarySkeleton.ProperLaw where
  productionLaw _ := PMF.ofFintype (fun b => if b then 3 / 10 else 7 / 10) (by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 7 = 10 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num))

theorem deficitLaw_rows (b : Bool) :
    deficitLaw.rows () b = if b then 3 / 10 else 7 / 10 :=
  rfl

/-- The wall share of each production of the law `(0.7, 0.3)` on `S → ε | ⟨S⟩⟨S⟩`: `3/10·2 = 3/5` on
`⟨S⟩⟨S⟩` and `7/10·0 = 0` on `ε`. -/
theorem rows_mul_refCount_deficitLaw (b : Bool) :
    deficitLaw.rows () b * binarySkeleton.refCount (R := ()) b = if b then 3 / 5 else 0 := by
  cases b
  · simp [refCount, Finsupp.degree]
  · rw [deficitLaw_rows]
    simp only [if_true, refCount, Finsupp.degree_single, Nat.cast_ofNat]
    rw [mul_comm, ← mul_div_assoc,
      ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- **The mean number of references of the law `(0.7, 0.3)` on `S → ε | ⟨S⟩⟨S⟩` is `3/5`.** -/
theorem tsum_mul_refCount_deficitLaw :
    ∀ R, ∑' p, deficitLaw.rows R p * binarySkeleton.refCount p = 3 / 5 := by
  rintro ⟨⟩
  rw [tsum_bool, rows_mul_refCount_deficitLaw, rows_mul_refCount_deficitLaw]
  simp

/-- **The wall shares of the law `(0.7, 0.3)`** on `S → ε | ⟨S⟩⟨S⟩`: at the unit charge, as the
share scale falls to the mean `3/5`, the unnormalised read-off `𝔰·sp^𝔰` tends to `3/5` on `⟨S⟩⟨S⟩`
and to `0` on `ε`. -/
theorem tendsto_smul_shareScaleReadOff_deficitLaw (b : Bool) :
    Tendsto (fun s => s * binarySkeleton.shareScaleReadOff binarySkeleton.unitCharge s deficitLaw ()
        b)
      (𝓝[>] (3 / 5)) (𝓝 (if b then 3 / 5 else 0)) := by
  rw [← rows_mul_refCount_deficitLaw]
  exact tendsto_smul_shareScaleReadOff_of_tsum_mul_refCount_eq deficitLaw
    tsum_mul_refCount_deficitLaw (ENNReal.div_ne_top (by norm_num) (by norm_num)) one_ne_zero
    () b

/-- **The wall deficit of the law `(0.7, 0.3)`** on `S → ε | ⟨S⟩⟨S⟩`: its wall shares have share
scale `3/5`, short of share scale one by `2/5`. -/
theorem shareScale_wallShares_deficitLaw :
    binarySkeleton.shareScale (fun R p => deficitLaw.rows R p * binarySkeleton.refCount p) () = 3
        / 5 ∧
      (1 : ℝ≥0∞) - 3 / 5 = 2 / 5 := by
  refine ⟨tsum_mul_refCount_deficitLaw (), ?_⟩
  refine ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by norm_num) (by norm_num)) ?_
  rw [← ENNReal.add_div]
  norm_num
  exact (ENNReal.div_self (by norm_num) (by norm_num)).symm

end ExactnessTestWitness

end CountableSkeleton

end PricedGrammars
