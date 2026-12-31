/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RuleCutLowerEnd
public import PricedGrammars.Countable.SolveRate
public import PricedGrammars.Witness.CountableMergeWitness
import Mathlib.Algebra.Order.Star.Real

/-!
# The threshold and the bound of the rule cut are exact

On the one rule `R → a | ⟨R⟩` at the unit charge, with `a` dropped, every pair `ε, υ` in `(0, 1)` is
the tail ratio and the floor modulus at suitable shares. The cut's least fixed point is infinite
where `υ(1 − ε + ε²) ≤ ε`, and otherwise it exceeds the grammar's by the factor
`ε(1 − υε)/(υ(1 − ε + ε²) − ε)`, the bound of
`CountableSkeleton.chargedLfp_keptShares_sub_le_of_lt_mul`.

## Main results

* `CountableSkeleton.CutThresholdWitness.chargedLfp_eq` — the least fixed point of the rule, at
  shares `t, s ≥ 0`, the positive root of a quadratic equation where there is one.
* `CountableSkeleton.CutThresholdWitness.exists_shares_forall` — the threshold and the bound.

## Modeling decisions

* The skeleton is `CountableSkeleton.MergeWitness.passRule`; the terminal's and the loop's shares
  are real parameters `t` and `s`, and the tail stop's charge is one.

## Scope

* One rule at unnormalised shares. In particular (`ε = 1/2`, `υ = 2/3`) no bound holds at `4ε = 3υ`
  (`CountableSkeleton.CutThresholdWitness.exists_shares_forall`).

## Tags

witness, countable skeleton, rule cut, tail ratio, floor modulus, threshold
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CutThresholdWitness

open MergeWitness (passRule)

/-- The shares on `R → a | ⟨R⟩`: `t` on the terminal, `s` on the loop. A negative number is read as
share `0`. -/
def shares (t s : ℝ) : ∀ R, passRule.Production R → ℝ≥0∞ := fun _ b =>
  match b with
  | true => ENNReal.ofReal s
  | false => ENNReal.ofReal t

/-- The charged operator of `R → a | ⟨R⟩` at the unit charge takes a vector `x` to
`1/(t + s/(1 + x))`. Here the shares are `t` on `a` and `s` on `⟨R⟩`, a negative number being read
as share `0`. -/
theorem chargedPhiAtShares_eq (t s : ℝ) (x : Unit → ℝ≥0∞) :
    passRule.chargedPhiAtShares passRule.unitCharge (shares t s) x () =
      (ENNReal.ofReal t + ENNReal.ofReal s / (1 + x ()))⁻¹ := by
  have h0 : passRule.prodCharge passRule.unitCharge x (R := ()) false = 1 := by
    rw [prodCharge_eq_tsum]
    simp [unitCharge]
  have h1 : passRule.prodCharge passRule.unitCharge x (R := ()) true = 1 + x () := by
    rw [prodCharge_eq_tsum]
    simp [unitCharge]
  rw [chargedPhiAtShares_apply]
  refine congrArg _ ((tsum_bool _).trans ?_)
  rw [h0, h1, div_one]
  rfl

/-- The least fixed point of `R → a | ⟨R⟩` is not zero. Here the charge is the unit charge and the
shares are `t` on `a` and `s` on `⟨R⟩`. -/
theorem chargedLfp_ne_zero (t s : ℝ) :
    passRule.chargedLfp passRule.unitCharge (shares t s) () ≠ 0 := by
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_eq]
  refine ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ?_⟩)
  exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simp)

/-- Where the least fixed point of `R → a | ⟨R⟩` is a real `x`, it is positive and
`t x² + (t + s − 1)x = 1`. Here the charge is the unit charge and the shares are `t ≥ 0` on `a` and
`s ≥ 0` on `⟨R⟩`. -/
theorem eq_of_chargedLfp_ne_top {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : passRule.chargedLfp passRule.unitCharge (shares t s) () ≠ ⊤) :
    0 < (passRule.chargedLfp passRule.unitCharge (shares t s) ()).toReal ∧
      t * (passRule.chargedLfp passRule.unitCharge (shares t s) ()).toReal ^ 2 +
        (t + s - 1) * (passRule.chargedLfp passRule.unitCharge (shares t s) ()).toReal = 1 := by
  have hfix : (ENNReal.ofReal t + ENNReal.ofReal s /
      (1 + passRule.chargedLfp passRule.unitCharge (shares t s) ()))⁻¹ =
        passRule.chargedLfp passRule.unitCharge (shares t s) () := by
    rw [← chargedPhiAtShares_eq, chargedPhiAtShares_chargedLfp]
  have h0 := chargedLfp_ne_zero t s
  set X := passRule.chargedLfp passRule.unitCharge (shares t s) () with hX
  have hx : 0 < X.toReal := ENNReal.toReal_pos h0 h
  refine ⟨hx, ?_⟩
  have h1 : ENNReal.ofReal t * (1 + X) * X + ENNReal.ofReal s * X = 1 + X := by
    have h2 : (ENNReal.ofReal t + ENNReal.ofReal s / (1 + X)) * X = 1 := by
      conv_lhs => rw [← inv_inv (ENNReal.ofReal t + ENNReal.ofReal s / (1 + X)), hfix]
      exact ENNReal.inv_mul_cancel h0 h
    calc ENNReal.ofReal t * (1 + X) * X + ENNReal.ofReal s * X
        = (ENNReal.ofReal t * (1 + X) + ENNReal.ofReal s / (1 + X) * (1 + X)) * X := by
          rw [ENNReal.div_mul_cancel (by simp) (by simp [h]), add_mul]
      _ = (ENNReal.ofReal t + ENNReal.ofReal s / (1 + X)) * X * (1 + X) := by ring
      _ = 1 + X := by rw [h2, one_mul]
  have h3 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by simp [h])) h) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top h,
    ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hs, ENNReal.toReal_one] at h3
  linear_combination h3

/-- **The least fixed point of `R → a | ⟨R⟩`** at the unit charge and the shares `t`, `s ≥ 0` is the
positive root of `t x² + (t + s − 1)x = 1`, where there is one. -/
theorem chargedLfp_eq {t s x : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hx : 0 < x)
    (h : t * x ^ 2 + (t + s - 1) * x = 1) :
    passRule.chargedLfp passRule.unitCharge (shares t s) () = ENNReal.ofReal x := by
  have hsup : passRule.IsSupersolution passRule.unitCharge (shares t s)
      fun _ => ENNReal.ofReal x := by
    intro u
    refine le_of_eq ((chargedPhiAtShares_eq t s _).trans ?_)
    have h1 : (1 : ℝ≥0∞) + ENNReal.ofReal x = ENNReal.ofReal (1 + x) := by
      rw [ENNReal.ofReal_add zero_le_one hx.le, ENNReal.ofReal_one]
    have h1x : 0 < 1 + x := by positivity
    have h2 : t + s / (1 + x) = x⁻¹ := by
      field_simp
      linear_combination h
    rw [h1, ← ENNReal.ofReal_div_of_pos h1x, ← ENNReal.ofReal_add ht (by positivity), h2,
      ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hx), inv_inv]
  have hle : passRule.chargedLfp passRule.unitCharge (shares t s) () ≤ ENNReal.ofReal x :=
    chargedLfp_le_of_isSupersolution hsup ()
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨hy, hyeq⟩ := eq_of_chargedLfp_ne_top ht hs hfin
  set y := (passRule.chargedLfp passRule.unitCharge (shares t s) ()).toReal with hyd
  have h3 : (x - y) * (t * x * y + 1) = 0 := by linear_combination y * h - x * hyeq
  have h4 : x = y := by
    rcases mul_eq_zero.mp h3 with h5 | h5
    · linarith
    · exact absurd h5 (by positivity)
  rw [h4, hyd, ENNReal.ofReal_toReal hfin]

/-- Without the terminal and with a loop of share at most one, the least fixed point is infinite.
Here the grammar is `R → a | ⟨R⟩`, the charge is the unit charge and the shares are `0` on `a` and
`s` on `⟨R⟩`, with `0 ≤ s ≤ 1`. -/
theorem chargedLfp_eq_top {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    passRule.chargedLfp passRule.unitCharge (shares 0 s) () = ⊤ := by
  by_contra h
  obtain ⟨hy, hyeq⟩ := eq_of_chargedLfp_ne_top le_rfl hs0 h
  nlinarith

/-- **The threshold and the bound are exact.** For every pair `ε, υ` in `(0, 1)` the one rule
`R → a | ⟨R⟩` has, at the unit charge, unnormalised shares under a positive rule floor such that,
the terminal `a` being dropped and the tail stop's charge being one, the tail ratio is `ε` and the
floor modulus at the least fixed point is `υ`. If `υ(1 − ε + ε²) ≤ ε`, the least fixed point at the
kept shares is infinite; if `ε < υ(1 − ε + ε²)`, it is `1 + ε(1 − υε)/(υ(1 − ε + ε²) − ε)` times
the grammar's. In particular (`ε = 1/2`, `υ = 2/3`) no bound holds at `4ε = 3υ`. -/
theorem exists_shares_forall {ε υ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hυ0 : 0 < υ) (hυ1 : υ < 1) :
    ∃ m : ∀ R, passRule.Production R → ℝ≥0∞, passRule.IsUnnormalizedShares m ∧
      passRule.HasPositiveRuleFloor passRule.unitCharge m ∧
      (⨆ S, passRule.tailShare m (fun _ => {(true : Bool)}) S *
        passRule.chargedLfp passRule.unitCharge m S / ((1 : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal ε ∧
      passRule.chargedFloorModulus passRule.unitCharge m
        (passRule.chargedLfp passRule.unitCharge m) = ENNReal.ofReal υ ∧
      (υ * (1 - ε + ε ^ 2) ≤ ε → passRule.chargedLfp passRule.unitCharge
        (passRule.keptShares m fun _ => {(true : Bool)}) () = ⊤) ∧
      (ε < υ * (1 - ε + ε ^ 2) → passRule.chargedLfp passRule.unitCharge
        (passRule.keptShares m fun _ => {(true : Bool)}) () =
          ENNReal.ofReal (1 + ε * (1 - υ * ε) / (υ * (1 - ε + ε ^ 2) - ε)) *
            passRule.chargedLfp passRule.unitCharge m ()) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have h1υ : 0 < 1 - υ := sub_pos.mpr hυ1
  set x : ℝ := (1 - υ) / (υ * (1 - ε)) with hx
  have hx0 : 0 < x := by positivity
  set t : ℝ := ε / x with ht
  set s : ℝ := (1 - ε) * (1 + x) / x with hs
  have ht0 : 0 < t := by positivity
  have hs0 : 0 < s := by positivity
  have htx : t * x = ε := by rw [ht]; field_simp
  have hsx : s * x = (1 - ε) * (1 + x) := by rw [hs]; field_simp
  have hυx : υ * ((1 - ε) * x) = 1 - υ := by rw [hx]; field_simp
  have hlfp : passRule.chargedLfp passRule.unitCharge (shares t s) () = ENNReal.ofReal x :=
    chargedLfp_eq ht0.le hs0.le hx0 (by linear_combination (x + 1) * htx + hsx)
  have hcut : passRule.keptShares (shares t s) (fun _ => {(true : Bool)}) = shares 0 s := by
    funext u b
    cases b with
    | true => exact Set.indicator_of_mem (Set.mem_singleton _) _
    | false =>
      refine (Set.indicator_of_notMem (s := ({true} : Set Bool))
        (fun h => Bool.false_ne_true h) _).trans ?_
      exact ENNReal.ofReal_zero.symm
  refine ⟨shares t s, fun _ b => ?_, fun _ => ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · cases b with
    | true => exact ⟨ENNReal.ofReal_pos.mpr hs0, ENNReal.ofReal_ne_top⟩
    | false => exact ⟨ENNReal.ofReal_pos.mpr ht0, ENNReal.ofReal_ne_top⟩
  · refine ne_of_eq_of_ne (tsum_bool _) ?_
    refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩ <;>
      exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by simp [unitCharge])
  · have htail : passRule.tailShare (shares t s) (fun _ => {(true : Bool)}) () =
        ENNReal.ofReal t := by
      refine (tsum_bool _).trans ?_
      rw [Set.indicator_of_mem (by simp), Set.indicator_of_notMem (by simp), add_zero]
      rfl
    refine (ciSup_unique (ι := Unit)).trans ?_
    change passRule.tailShare (shares t s) (fun _ => {(true : Bool)}) () * _ / _ = _
    rw [htail]
    change ENNReal.ofReal t * passRule.chargedLfp passRule.unitCharge (shares t s) () / _ = _
    rw [hlfp, ← ENNReal.ofReal_mul ht0.le, htx, ENNReal.coe_one, div_one]
  · refine (ciInf_unique (ι := Unit)).trans ?_
    change passRule.chargedPhiAtShares passRule.unitCharge (shares t s) 0 () /
      passRule.chargedLfp passRule.unitCharge (shares t s) () = _
    have hts : 0 < t + s := by positivity
    rw [chargedPhiAtShares_eq, hlfp, Pi.zero_apply, add_zero, div_one,
      ← ENNReal.ofReal_add ht0.le hs0.le, ← ENNReal.ofReal_inv_of_pos hts,
      ← ENNReal.ofReal_div_of_pos hx0]
    congr 1
    have h2 : υ * ((t + s) * x) = 1 := by linear_combination υ * htx + υ * hsx + hυx
    field_simp
    linear_combination -h2
  · rw [hcut]
    refine chargedLfp_eq_top hs0.le ?_
    rw [hs, div_le_one hx0]
    have h2 : υ * ((1 - ε) * ((1 - ε) - ε * x)) ≤ 0 := by nlinarith
    have h3 : (1 - ε) - ε * x ≤ 0 := by
      by_contra h4
      exact absurd h2 (not_le.mpr (by
        have := not_le.mp h4
        positivity))
    linarith
  · rw [hcut, hlfp, ← ENNReal.ofReal_mul (by
      have : 0 < υ * (1 - ε + ε ^ 2) - ε := sub_pos.mpr h
      have h2 : 0 < 1 - υ * ε := by nlinarith
      positivity)]
    have hd : 0 < υ * (1 - ε + ε ^ 2) - ε := sub_pos.mpr h
    have h5 : 1 + ε * (1 - υ * ε) / (υ * (1 - ε + ε ^ 2) - ε) =
        υ * (1 - ε) / (υ * (1 - ε + ε ^ 2) - ε) := by
      field_simp
      ring
    rw [h5]
    refine chargedLfp_eq le_rfl hs0.le (by positivity) ?_
    have h6 : (s - 1) * x * (υ * (1 - ε)) = υ * (1 - ε + ε ^ 2) - ε := by
      linear_combination υ * (1 - ε) * hsx - ε * hυx
    have h7 : (0 + s - 1) * (υ * (1 - ε) / (υ * (1 - ε + ε ^ 2) - ε) * x) =
        (s - 1) * x * (υ * (1 - ε)) / (υ * (1 - ε + ε ^ 2) - ε) := by ring
    rw [zero_mul, zero_add, h7, h6, div_self hd.ne']

end CutThresholdWitness

end CountableSkeleton

end PricedGrammars

end

end
