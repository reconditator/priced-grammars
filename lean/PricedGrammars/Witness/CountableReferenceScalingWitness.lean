/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Witness.CountableLocalSurvivalByClassWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.ScalingSymmetry

/-!
# Witness: scaling the references keeps the pricing and loses the finishing

The skeleton is `S → ⟨S⟩ | a` (`stayStop`) at the unit charge and the shares `(15/16, 1/16)`. Its
solved charge is `4` and its output row is `(3/4, 1/4)`, at which every derivation finishes. Scaling
the references, the charge and the share of the first production by `2` gives `S → ⟨S⟩⟨S⟩ | a` at
the charges `(2, 1)` and the shares `(15/8, 1/16)`. The solved charges, the least fixed point and
the output row are the same, and a derivation now finishes with probability `1/3`.

## Main definitions

* `CountableSkeleton.ReferenceScalingWitness.shares`: the shares `(15/16, 1/16)`.
* `CountableSkeleton.ReferenceScalingWitness.scale`: the scale `(2, 1)`.
* `CountableSkeleton.ReferenceScalingWitness.doubled`: the skeleton with the scaled references.
* `CountableSkeleton.ReferenceScalingWitness.scaledCharge`,
  `CountableSkeleton.ReferenceScalingWitness.scaledShares`: the scaled charge and shares.

## Main results

* `CountableSkeleton.ReferenceScalingWitness.scale_keeps_pricing_not_isFinishing`: the pricing
  agrees on the two skeletons, and only one of the two outputs finishes.

## Modeling decisions

* **The scaled skeleton** is written in the form of `CountableSkeleton.pricingOutput_scale`: the
  same productions with new reference counts.

## Scope

One skeleton and one scale. That the pricing is kept at every positive scale is proved by
`CountableSkeleton.isSolvedCharge_scale_iff`, `CountableSkeleton.chargedLfp_scale` and
`CountableSkeleton.pricingOutput_scale`; this module shows what is not kept.

## Tags

scaling, reference count, solved charge, output row, extinction, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ReferenceScalingWitness

open LocalSurvivalByClassWitness

/-- **The shares** `(15/16, 1/16)`. -/
def shares : ∀ R, stayStop.Production R → ℝ≥0∞ :=
  fun _ p => if p then ENNReal.ofReal (15 / 16) else ENNReal.ofReal (1 / 16)

/-- **The scale**: `2` at the production with the reference, `1` at the other. -/
def scale : ∀ R, stayStop.Production R → ℝ≥0 := fun _ p => if p then 2 else 1

/-- **The skeleton `S → ⟨S⟩⟨S⟩ | a`**: the references scaled. -/
abbrev doubled : CountableSkeleton Unit :=
  { stayStop with mult := fun _ p => if p then Finsupp.single () 2 else 0 }

/-- The scaled charge `(2, 1)`. -/
def scaledCharge : ∀ R, stayStop.Production R → ℝ≥0 :=
  fun R p => scale R p * stayStop.unitCharge R p

/-- The scaled shares `(15/8, 1/16)`. -/
def scaledShares : ∀ R, stayStop.Production R → ℝ≥0∞ := fun R p => scale R p * shares R p

/-- The scale `(2, 1)` on the productions of `S → ⟨S⟩ | a` is positive. -/
theorem scale_pos (R : Unit) (p : stayStop.Production R) : 0 < scale R p := by
  cases p <;> simp [scale]

/-- The reference counts of `S → ⟨S⟩⟨S⟩ | a` are those of `S → ⟨S⟩ | a` times the scale `(2, 1)`. -/
theorem doubled_mult (R : Unit) (p : stayStop.Production R) (S : Unit) :
    (doubled.mult R p S : ℝ≥0) = scale R p * stayStop.mult R p S := by
  cases p <;> simp [scale]

/-- The charged operator on constants, in real numbers. Here the grammar is `S → ⟨S⟩ | a` at the
unit charge and the shares `(15/16, 1/16)`, and `x ≥ 0`. -/
theorem chargedPhiAtShares_ofReal {x : ℝ} (hx : 0 ≤ x) :
    stayStop.chargedPhiAtShares stayStop.unitCharge shares (fun _ => ENNReal.ofReal x) () =
      ENNReal.ofReal ((15 / 16 / (1 + x) + 1 / 16)⁻¹) := by
  change (∑' p : Bool, shares () p /
    stayStop.prodCharge stayStop.unitCharge (fun _ => ENNReal.ofReal x) (R := ()) p)⁻¹ = _
  have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal x = ENNReal.ofReal (1 + x) := by
    rw [ENNReal.ofReal_add zero_le_one hx, ENNReal.ofReal_one]
  rw [tsum_fintype, Fintype.sum_bool, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
  simp [shares, prodCharge, unitCharge, h1]

/-- **The solved charge is `4`.** Here the grammar is `S → ⟨S⟩ | a` at the unit charge and the
shares `(15/16, 1/16)`. -/
theorem isSolvedCharge_four :
    stayStop.IsSolvedCharge stayStop.unitCharge shares (fun _ => ENNReal.ofReal 4) where
  pos _ := by simp
  ne_top _ := ENNReal.ofReal_ne_top
  fixed := by
    funext R
    refine (chargedPhiAtShares_ofReal (by norm_num)).trans ?_
    norm_num

/-- **The least fixed point is `4`.** Here the grammar is `S → ⟨S⟩ | a` at the unit charge and the
shares `(15/16, 1/16)`. -/
theorem chargedLfp_eq_four :
    stayStop.chargedLfp stayStop.unitCharge shares = fun _ => ENNReal.ofReal 4 := by
  have hle := chargedLfp_le_of_isSupersolution (G := stayStop) (γ := stayStop.unitCharge)
    (m := shares) (y := fun _ => ENNReal.ofReal 4) isSolvedCharge_four.fixed.le
  have hfix : stayStop.chargedPhiAtShares stayStop.unitCharge shares
      (stayStop.chargedLfp stayStop.unitCharge shares) =
        stayStop.chargedLfp stayStop.unitCharge shares := OrderHom.map_lfp _
  set y := stayStop.chargedLfp stayStop.unitCharge shares with hy
  have hne : y () ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle ())
  have hr : y = fun _ => ENNReal.ofReal (y ()).toReal :=
    funext fun _ => (ENNReal.ofReal_toReal hne).symm
  have h0 : 0 ≤ (y ()).toReal := ENNReal.toReal_nonneg
  have h := congrFun hfix ()
  rw [hr, chargedPhiAtShares_ofReal h0] at h
  have h1 : (15 / 16 / (1 + (y ()).toReal) + 1 / 16)⁻¹ = (y ()).toReal := by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal h0] at this
  have h2 : (y ()).toReal = 4 := by
    have hp : (0 : ℝ) < 1 + (y ()).toReal := by linarith
    have h3 : (15 / 16 / (1 + (y ()).toReal) + 1 / 16) * (y ()).toReal = 1 := by
      nth_rewrite 2 [← h1]
      exact mul_inv_cancel₀ (by positivity)
    field_simp at h3
    nlinarith
  rw [hr, h2]

/-- The output row of `S → ⟨S⟩ | a` at the unit charge and the shares `(15/16, 1/16)` is
`(3/4, 1/4)`. -/
theorem chart_apply (p : Bool) :
    stayStop.chart stayStop.unitCharge shares () p =
      if p then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4) := by
  have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal 4 = ENNReal.ofReal 5 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by norm_num)]
    norm_num
  rw [chart, chargedLfp_eq_four]
  change shares () p * ENNReal.ofReal 4 /
    stayStop.prodCharge stayStop.unitCharge (fun _ => ENNReal.ofReal 4) (R := ()) p = _
  cases p
  · have h2 : stayStop.prodCharge stayStop.unitCharge (fun _ => ENNReal.ofReal 4) (R := ()) false =
        1 := by simp [prodCharge, unitCharge]
    rw [h2, div_one]
    simp only [shares, Bool.false_eq_true, if_false]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · have h2 : stayStop.prodCharge stayStop.unitCharge (fun _ => ENNReal.ofReal 4) (R := ()) true =
        ENNReal.ofReal 5 := by
      rw [← h1]
      simp [prodCharge, unitCharge]
    rw [h2]
    simp only [shares, if_true]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

/-- At the output row of `S → ⟨S⟩ | a` at the unit charge and the shares `(15/16, 1/16)`, that
grammar finishes with probability one. -/
theorem extinctionVector_stayStop :
    stayStop.extinctionVector (stayStop.chart stayStop.unitCharge shares) () = 1 := by
  set q := stayStop.extinctionVector (stayStop.chart stayStop.unitCharge shares) with hq
  have hfix := congrFun (generatingMap_extinctionVector
    (stayStop.chart stayStop.unitCharge shares)) ()
  have hle : q () ≤ 1 := by
    refine extinctionVector_le_of_generatingMap_le (s := 1) (fun R => ?_) ()
    rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool, chart_apply, chart_apply]
    simp only [if_true, Bool.false_eq_true, if_false, Pi.one_apply, one_pow, Finsupp.prod,
      Finset.prod_const_one, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hne : q () ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [← hq, generatingMap_apply, tsum_fintype, Fintype.sum_bool, chart_apply, chart_apply] at hfix
  have h : ENNReal.ofReal (3 / 4) * q () + ENNReal.ofReal (1 / 4) = q () := by
    simpa using hfix
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h2
  rw [← ENNReal.ofReal_toReal hne, show (q ()).toReal = 1 by linarith, ENNReal.ofReal_one]

/-- At the output row of `S → ⟨S⟩ | a` at the unit charge and the shares `(15/16, 1/16)`,
`S → ⟨S⟩⟨S⟩ | a` finishes with probability `1/3`. -/
theorem extinctionVector_doubled :
    doubled.extinctionVector (stayStop.chart stayStop.unitCharge shares) () =
      ENNReal.ofReal (1 / 3) := by
  set q := doubled.extinctionVector (stayStop.chart stayStop.unitCharge shares) with hq
  have hmap : ∀ s : Unit → ℝ≥0∞, doubled.generatingMap
      (stayStop.chart stayStop.unitCharge shares) s () =
        ENNReal.ofReal (3 / 4) * s () ^ 2 + ENNReal.ofReal (1 / 4) := fun s => by
    rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool, chart_apply, chart_apply]
    simp
  have hle : q () ≤ ENNReal.ofReal (1 / 3) := by
    refine extinctionVector_le_of_generatingMap_le (s := fun _ => ENNReal.ofReal (1 / 3))
      (fun R => ?_) ()
    refine (hmap _).trans_le ?_
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hne : q () ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have h := (hmap q).symm.trans (congrFun (generatingMap_extinctionVector
    (G := doubled) (stayStop.chart stayStop.unitCharge shares)) ())
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), ← hq] at h2
  have h3 : (q ()).toReal ≤ 1 / 3 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  rw [← ENNReal.ofReal_toReal hne, show (q ()).toReal = 1 / 3 by nlinarith]

/-- **Scaling the references keeps the pricing and loses the finishing.** On `S → ⟨S⟩ | a` at the
unit charge and the shares `(15/16, 1/16)`, scale the references, the charge and the share of the
first production by `2`. The solved charges are the same, the least fixed point `4` and the output
row `(3/4, 1/4)` are the same, the mean number of references goes from `3/4` to `3/2`, the first
grammar finishes with probability one and the second with probability `1/3`. -/
theorem scale_keeps_pricing_not_isFinishing :
    (∀ y, doubled.IsSolvedCharge scaledCharge scaledShares y ↔
        stayStop.IsSolvedCharge stayStop.unitCharge shares y) ∧
      doubled.chargedLfp scaledCharge scaledShares =
        stayStop.chargedLfp stayStop.unitCharge shares ∧
      stayStop.chargedLfp stayStop.unitCharge shares () = 4 ∧
      doubled.chart scaledCharge scaledShares = stayStop.chart stayStop.unitCharge shares ∧
      stayStop.chart stayStop.unitCharge shares () true = ENNReal.ofReal (3 / 4) ∧
      stayStop.meanMatrix (stayStop.chart stayStop.unitCharge shares) () () =
        ENNReal.ofReal (3 / 4) ∧
      doubled.meanMatrix (doubled.chart scaledCharge scaledShares) () () =
        ENNReal.ofReal (3 / 2) ∧
      stayStop.IsFinishing (stayStop.chart stayStop.unitCharge shares) ∧
      doubled.extinctionVector (doubled.chart scaledCharge scaledShares) () =
        ENNReal.ofReal (1 / 3) ∧
      ¬ doubled.IsFinishing (doubled.chart scaledCharge scaledShares) := by
  have hlfp : doubled.chargedLfp scaledCharge scaledShares =
      stayStop.chargedLfp stayStop.unitCharge shares :=
    chargedLfp_scale scale_pos (fun _ _ => rfl) (fun _ _ => rfl) doubled_mult
  have hchart : doubled.chart scaledCharge scaledShares =
      stayStop.chart stayStop.unitCharge shares := by
    rw [chart, chart, hlfp]
    exact congrFun (pricingOutput_scale scale_pos (fun _ _ => rfl) (fun _ _ => rfl)
      doubled_mult) _
  refine ⟨fun y => isSolvedCharge_scale_iff scale_pos (fun _ _ => rfl) (fun _ _ => rfl)
    doubled_mult, hlfp, ?_, hchart, chart_apply true, ?_, ?_,
    funext fun _ => extinctionVector_stayStop, ?_, fun h => ?_⟩
  · rw [chargedLfp_eq_four]
    simp
  · rw [meanMatrix_apply, tsum_fintype, Fintype.sum_bool, chart_apply, chart_apply]
    simp
  · rw [hchart, meanMatrix_apply, tsum_fintype, Fintype.sum_bool, chart_apply, chart_apply]
    simp only [if_true, Finsupp.single_eq_same, Bool.false_eq_true, if_false, Finsupp.coe_zero,
      Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero]
    rw [show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [hchart]
    exact extinctionVector_doubled
  · have h1 := congrFun h ()
    rw [hchart, extinctionVector_doubled, Pi.one_apply, ENNReal.ofReal_eq_one] at h1
    norm_num at h1

end ReferenceScalingWitness

end CountableSkeleton

end PricedGrammars
