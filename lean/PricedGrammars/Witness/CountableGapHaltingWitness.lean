/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Witness.CountableComputablePresentationWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FixedPointZeroShares
import PricedGrammars.Countable.PassStopHarmonicRay
import PricedGrammars.Witness.CountableShareScaleAboveOneHaltingWitness

/-!
# The gap to the expected charge read from a computation

On the pass/stop chain `R_n → a | ⟨R_{n+1}⟩`, one table of shares and a family of charges over the
codes of a computation. The pass of `R_n` is cheap, `(3/4)^{n+1}`, until the computation has halted
within `n` steps and costs `1` from then on; the stop's charge is chosen so that `Y_n = 2 + 14·2^n`
solves the pricing equation in both cases. Where the computation never halts the passes cost `3` in
all and the least fixed point at `R_0` is at most `4`; where it halts, however late, the least fixed
point is `Y`, `16` at `R_0`, of which the output's expected charge is at most `5`. So the least
fixed point minus the expected charge, and the harmonic part, have no upper approximation uniform in
the code. The same chain with the solved charges multiplied by `r^n` is read at `r = 1`, a share
profile and a positive charge with no floor at a code that never halts, and at `r = 4/3`, a charge
floor at every code and share scale between `1` and `4/3`.

## Main definitions

* `CountableSkeleton.GapHaltingWitness.charge`, `CountableSkeleton.GapHaltingWitness.shares` — the
  charges over the codes and the shares, at the scale `r`.

## Main results

* `CountableSkeleton.GapHaltingWitness.gap_not_isUpperSemicomputable_without_floor` — at a share
  profile and a positive charge, neither the harmonic part at the least fixed point nor the least
  fixed point minus the output's expected charge is upper semicomputable, over the code and the
  rule.
* `CountableSkeleton.GapHaltingWitness.gap_not_isUpperSemicomputable_above_shareScale_one` — the
  same under a charge floor at every code, at one table of unnormalised shares of share scale
  between `1` and `4/3` at every rule.

## Modeling decisions

* **The scale** `r > 0` multiplies the least fixed point at `R_n` by `r^n` (`chargedLfp_eq_pow_mul`)
  and, where the code halts, leaves the priced law unchanged (`pricingOutput_true_of_dom`).
* **The difference** of the least fixed point and the expected charge is the truncated one of
  `[0, ∞]`.

## Scope

* The bounds `4`, `5` and `14` are what the comparison needs, not the exact values.

## Tags

countable skeleton, computable presentation, harmonic part, expected charge, semicomputable
-/

@[expose] public section

noncomputable section

open Finset

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace GapHaltingWitness

open HaltingChainWitness (halted halted_mono exists_halted_iff)


open ComputablePresentationWitness (passStopComputablePresentation)

/-- The value `Y_n = 2 + 14·2^n`. -/
def value (n : ℕ) : ℝ≥0 := 2 + 14 * 2 ^ n

/-- **The pass's charge before the scale**: `(3/4)^{n+1}` until the code has halted on input `0`
within `n` steps, `1` from then on. -/
def passBase (e : Code) (n : ℕ) : ℝ≥0 := if halted e 0 n then 1 else (3 / 4) ^ (n + 1)

/-- The stop's charge at the pass charge `u` before the scale: with it `Y` solves the pricing
equation at `R_n`. -/
def stopCharge (u : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (u + 2 + 14 * 2 ^ (n + 1)) / (2 * u + 1 + 14 * 2 ^ (n + 1))

/-- **The charge at the code `e`** and the scale `r`: the stop of `R_n` at `stopCharge`, the pass at
`r^{n+1}` times `passBase`. -/
def charge (r : ℝ≥0) (e : Code) : ∀ n, passStop.Production n → ℝ≥0 := fun n b =>
  if b then r ^ (n + 1) * passBase e n else stopCharge (passBase e n) n

/-- **The shares at the scale `r`**, in `ℝ≥0`: `1/(2·Y_n·r^n)` on the stop of `R_n` and
`r·(1 + Y_{n+1})/(2·Y_n)` on its pass. At `r = 0` the share of the stop of `R_n`, `n ≥ 1`, is `0`.
-/
def shareValue (r : ℝ≥0) (n : ℕ) (b : Bool) : ℝ≥0 :=
  if b then r * (3 + 14 * 2 ^ (n + 1)) / (4 + 14 * 2 ^ (n + 1))
  else 1 / ((4 + 14 * 2 ^ (n + 1)) * r ^ n)

/-- The shares at the scale `r`, the same at every code. -/
def shares (r : ℝ≥0) : ∀ n, passStop.Production n → ℝ≥0∞ := fun n b => (shareValue r n b : ℝ≥0∞)

variable {r : ℝ≥0} {e : Code}

/-- The base of the pass charge is positive. -/
theorem passBase_pos (e : Code) (n : ℕ) : 0 < passBase e n := by
  unfold passBase
  split_ifs <;> positivity

/-- The base of the pass charge is at most one. -/
theorem passBase_le_one (e : Code) (n : ℕ) : passBase e n ≤ 1 := by
  unfold passBase
  split_ifs
  · exact le_rfl
  · exact pow_le_one₀ (by positivity) (by rw [← NNReal.coe_le_coe]; norm_num)

/-- The stop charge is at least one at every pass charge
`u ≤ 1`. -/
theorem one_le_stopCharge {u : ℝ≥0} (hu : u ≤ 1) (n : ℕ) : 1 ≤ stopCharge u n := by
  rw [stopCharge, one_le_div (by positivity)]
  rw [← NNReal.coe_le_coe] at hu ⊢
  push_cast at hu ⊢
  linarith

/-- The charge is positive at a positive scale. Here, on the pass/stop chain, the charge is
`charge r e`, `r` the scale and `e` the code. -/
theorem isPositiveCharge_charge (hr : 0 < r) (e : Code) :
    passStop.IsPositiveCharge (charge r e) := by
  intro n b
  cases b
  · exact zero_lt_one.trans_le (one_le_stopCharge (passBase_le_one e n) n)
  · exact mul_pos (pow_pos hr _) (passBase_pos e n)

/-- The shares are positive at a positive scale. -/
theorem shareValue_pos (hr : 0 < r) (n : ℕ) (b : Bool) : 0 < shareValue r n b := by
  unfold shareValue
  split_ifs <;> positivity

/-- The shares are unnormalised at a positive scale. -/
theorem isUnnormalizedShares_shares (hr : 0 < r) : passStop.IsUnnormalizedShares (shares r) :=
  fun n b => ⟨ENNReal.coe_pos.mpr (shareValue_pos hr n b), ENNReal.coe_ne_top⟩

/-- The share scale at `R_n` is the sum of the two shares. -/
theorem shareScale_shares (r : ℝ≥0) (n : ℕ) :
    passStop.shareScale (shares r) n =
      ((shareValue r n true + shareValue r n false : ℝ≥0) : ℝ≥0∞) := by
  rw [shareScale_apply]
  refine (tsum_bool _).trans ?_
  rw [add_comm]
  exact (ENNReal.coe_add _ _).symm

/-- **At the scale one the shares are a share profile.** -/
theorem isShareProfile_shares_one : passStop.IsShareProfile (shares 1) := by
  refine ⟨isUnnormalizedShares_shares one_pos, fun n => ?_⟩
  rw [shareScale_shares, ENNReal.coe_eq_one, ← NNReal.coe_inj]
  have : (0 : ℝ) < 4 + 14 * 2 ^ (n + 1) := by positivity
  simp only [shareValue, if_true, Bool.false_eq_true, if_false]
  push_cast
  field_simp
  ring

/-- The charged operator of the family. Here, on the pass/stop chain, the charge is `charge r e` and
the shares are `shares r`, `r` the scale and `e` the code. -/
theorem chargedPhiAtShares_charge_apply (r : ℝ≥0) (e : Code) (x : ℕ → ℝ≥0∞) (n : ℕ) :
    passStop.chargedPhiAtShares (charge r e) (shares r) x n =
      ((shareValue r n false : ℝ≥0∞) / stopCharge (passBase e n) n +
        (shareValue r n true : ℝ≥0∞) / ((r ^ (n + 1) * passBase e n : ℝ≥0) + x (n + 1)))⁻¹ := by
  rw [chain_chargedPhiAtShares_apply, chainPricingStep]
  refine congrArg _ ?_
  refine (tsum_bool fun b : Bool =>
    shares r n b / ((charge r e n b : ℝ≥0∞) + (b.toNat : ℕ) * x (n + 1))).trans ?_
  simp [shares, charge]

/-- The charged operator at a finite value of the next rule and a positive scale. Here, on the
pass/stop chain, the charge is `charge r e` and the shares are `shares r`, `r` the scale and `e` the
code. -/
theorem chargedPhiAtShares_coe (hr : 0 < r) (e : Code) (x : ℕ → ℝ≥0) (n : ℕ) :
    passStop.chargedPhiAtShares (charge r e) (shares r) (fun k => (x k : ℝ≥0∞)) n =
      ((shareValue r n false / stopCharge (passBase e n) n +
        shareValue r n true / (r ^ (n + 1) * passBase e n + x (n + 1)))⁻¹ : ℝ≥0) := by
  have h1 : stopCharge (passBase e n) n ≠ 0 := (isPositiveCharge_charge hr e n false).ne'
  have h2 : r ^ (n + 1) * passBase e n + x (n + 1) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (mul_pos (pow_pos hr _) (passBase_pos e n)) zero_le).ne'
  have h3 : shareValue r n false / stopCharge (passBase e n) n +
      shareValue r n true / (r ^ (n + 1) * passBase e n + x (n + 1)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (div_pos (shareValue_pos hr n false)
      (pos_iff_ne_zero.mpr h1)) zero_le).ne'
  rw [chargedPhiAtShares_charge_apply, ENNReal.coe_inv h3, ENNReal.coe_add, ENNReal.coe_div h1,
    ENNReal.coe_div h2, ENNReal.coe_add]

/-- **`r^n·Y_n` solves the pricing equation at every code**, with `Y_n = 2 + 14·2^n`, at a positive
scale `r`, whatever the charge of the pass. Here, on the pass/stop chain, the charge is `charge r e`
and the shares are `shares r`, `r` the scale and `e` the code. -/
theorem chargedPhiAtShares_value (hr : 0 < r) (e : Code) :
    passStop.chargedPhiAtShares (charge r e) (shares r) (fun n => ((r ^ n * value n : ℝ≥0) : ℝ≥0∞))
      = fun n => ((r ^ n * value n : ℝ≥0) : ℝ≥0∞) := by
  funext n
  rw [chargedPhiAtShares_coe hr e fun n => r ^ n * value n, ENNReal.coe_inj, inv_eq_iff_eq_inv]
  have hu := passBase_pos e n
  set u := passBase e n
  have hT : (0 : ℝ) < 2 ^ n := by positivity
  rw [← NNReal.coe_inj]
  have hr' : (0 : ℝ) < r := hr
  have hu' : (0 : ℝ) < u := hu
  simp only [shareValue, stopCharge, value, if_true, Bool.false_eq_true, if_false]
  push_cast
  field_simp
  ring

/-- **The scale**: `Φ_r(r^·x) = r^·Φ_1(x)`, for `r > 0`, `Φ_r` the charged operator at the scale
`r`. Here, on the pass/stop chain, the charge is `charge r e` and the shares are `shares r`, `r` the
scale and `e` the code. -/
theorem chargedPhiAtShares_scale (hr : 0 < r) (e : Code) (x : ℕ → ℝ≥0∞) (n : ℕ) :
    passStop.chargedPhiAtShares (charge r e) (shares r) (fun k => (r : ℝ≥0∞) ^ k * x k) n =
      (r : ℝ≥0∞) ^ n * passStop.chargedPhiAtShares (charge 1 e) (shares 1) x n := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hr.ne'
  have hrn : (r : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero _ hr0
  have hrt : (r : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hrn1 : (r : ℝ≥0∞) ^ (n + 1) ≠ 0 := pow_ne_zero _ hr0
  have hrt1 : (r : ℝ≥0∞) ^ (n + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  rw [chargedPhiAtShares_charge_apply, chargedPhiAtShares_charge_apply]
  have h1 : (shareValue r n false : ℝ≥0∞) = ((r : ℝ≥0∞) ^ n)⁻¹ * shareValue 1 n false := by
    rw [← ENNReal.coe_pow, ← ENNReal.coe_inv (pow_ne_zero _ hr.ne'), ← ENNReal.coe_mul,
      ENNReal.coe_inj]
    simp only [shareValue, Bool.false_eq_true, if_false, one_pow, mul_one]
    rw [one_div, one_div, mul_inv, mul_comm]
  have h2 : (shareValue r n true : ℝ≥0∞) = r * shareValue 1 n true := by
    rw [← ENNReal.coe_mul, ENNReal.coe_inj]
    simp only [shareValue, if_true, one_mul]
    rw [mul_div_assoc]
  have h3 : ((r ^ (n + 1) * passBase e n : ℝ≥0) : ℝ≥0∞) + (r : ℝ≥0∞) ^ (n + 1) * x (n + 1) =
      (r : ℝ≥0∞) ^ (n + 1) * (((1 : ℝ≥0) ^ (n + 1) * passBase e n : ℝ≥0) + x (n + 1)) := by
    rw [mul_add]
    push_cast
    rw [one_pow, one_mul]
  have h4 : ∀ z : ℝ≥0∞, (r : ℝ≥0∞) * shareValue 1 n true / ((r : ℝ≥0∞) ^ (n + 1) * z) =
      ((r : ℝ≥0∞) ^ n)⁻¹ * (shareValue 1 n true / z) := fun z => by
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hrn1) (Or.inl hrt1), pow_succ,
      ENNReal.mul_inv (Or.inl hrn) (Or.inl hrt), div_eq_mul_inv]
    calc _ = ((r : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹) * (((r : ℝ≥0∞) ^ n)⁻¹ *
          (shareValue 1 n true * z⁻¹)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hr0 ENNReal.coe_ne_top, one_mul]
  rw [h3, h1, h2, h4, mul_div_assoc, ← mul_add, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr
    hrt)) (Or.inl (ENNReal.inv_ne_top.mpr hrn)), inv_inv]

/-- **The least fixed point at the scale `r`** is `r^n` times the one at the scale one, for `r > 0`.
Here, on the pass/stop chain, the charge is `charge r e` and the shares are `shares r`, `r` the
scale and `e` the code.
-/
theorem chargedLfp_eq_pow_mul (hr : 0 < r) (e : Code) (n : ℕ) :
    passStop.chargedLfp (charge r e) (shares r) n =
      (r : ℝ≥0∞) ^ n * passStop.chargedLfp (charge 1 e) (shares 1) n := by
  have hr0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hr.ne'
  have hrn : ∀ k, (r : ℝ≥0∞) ^ k ≠ 0 := fun k => pow_ne_zero _ hr0
  have hrt : ∀ k, (r : ℝ≥0∞) ^ k ≠ ⊤ := fun k => ENNReal.pow_ne_top ENNReal.coe_ne_top
  set x := passStop.chargedLfp (charge r e) (shares r) with hx
  set x₁ := passStop.chargedLfp (charge 1 e) (shares 1) with hx₁
  refine le_antisymm ?_ ?_
  · refine chargedLfp_le_of_isSupersolution (y := fun k => (r : ℝ≥0∞) ^ k * x₁ k)
      (le_of_eq (funext fun k => ?_)) n
    rw [chargedPhiAtShares_scale hr, hx₁, chargedPhiAtShares_chargedLfp]
  · set u : ℕ → ℝ≥0∞ := fun k => ((r : ℝ≥0∞) ^ k)⁻¹ * x k
    have hux : (fun k => (r : ℝ≥0∞) ^ k * u k) = x := funext fun k => by
      simp only [u]
      rw [← mul_assoc, ENNReal.mul_inv_cancel (hrn k) (hrt k), one_mul]
    have hu : passStop.chargedPhiAtShares (charge 1 e) (shares 1) u = u := funext fun k => by
      have h := chargedPhiAtShares_scale hr e u k
      rw [hux, hx, chargedPhiAtShares_chargedLfp, ← hx, ← congrFun hux k] at h
      exact ((ENNReal.mul_right_inj (hrn k) (hrt k)).mp h).symm
    calc (r : ℝ≥0∞) ^ n * x₁ n ≤ (r : ℝ≥0∞) ^ n * u n :=
          mul_le_mul' le_rfl (chargedLfp_le_of_isSupersolution hu.le n)
      _ = x n := congrFun hux n

/-- **Where the code never halts on input `0` the least fixed point at `R_0` is at most `4`**, at a
positive scale. Here, on the pass/stop chain, the charge is `charge r e` and the shares are
`shares r`, `r` the scale and `e` the code. -/
theorem chargedLfp_zero_le_of_not_dom (hr : 0 < r) (he : ¬ (e.eval 0).Dom) :
    passStop.chargedLfp (charge r e) (shares r) 0 ≤ 4 := by
  rw [chargedLfp_eq_pow_mul hr, pow_zero, one_mul]
  have hh : ∀ n, halted e 0 n = false := fun n => by
    by_contra h
    exact he ((exists_halted_iff e 0).mp ⟨n, by simpa using h⟩)
  refine (chargedLfp_le_of_isSupersolution (y := fun n => ((4 * (3 / 4) ^ n : ℝ≥0) : ℝ≥0∞))
    (fun n => ?_) 0).trans (by simp)
  rw [chargedPhiAtShares_coe one_pos e fun n => 4 * (3 / 4) ^ n, ENNReal.coe_le_coe]
  have hs : 0 < shareValue 1 n true / (1 ^ (n + 1) * passBase e n + 4 * (3 / 4) ^ (n + 1)) :=
    div_pos (shareValue_pos one_pos n true) (by positivity)
  refine (inv_anti₀ hs le_add_self).trans ?_
  have hb : passBase e n = (3 / 4) ^ (n + 1) := by simp [passBase, hh n]
  rw [hb, inv_div, ← NNReal.coe_le_coe]
  simp only [shareValue, if_true]
  have hT : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h34 : (0 : ℝ) < (3 / 4) ^ n := by positivity
  push_cast
  rw [div_le_iff₀ (by positivity), pow_succ, pow_succ]
  field_simp
  rw [one_pow, pow_succ]
  linarith

/-- **Where the code halts on input `0` the least fixed point is `r^n·Y_n`**, with
`Y_n = 2 + 14·2^n`, at a positive scale `r`. Here, on the pass/stop chain, the charge is
`charge r e` and the shares are `shares r`, `r` the scale and `e` the code. -/
theorem chargedLfp_eq_of_dom (hr : 0 < r) (he : (e.eval 0).Dom) (n : ℕ) :
    passStop.chargedLfp (charge r e) (shares r) n = ((r ^ n * value n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨N, hN⟩ := (exists_halted_iff e 0).mpr he
  have h34 : (3 / 4 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have hfl : passStop.HasChargeFloor (charge 1 e) := by
    refine ⟨(3 / 4) ^ N, by positivity, fun k b => ?_⟩
    have h1 : ((3 / 4 : ℝ≥0) ^ N) ≤ 1 := pow_le_one₀ zero_le h34
    cases b
    · exact h1.trans (one_le_stopCharge (passBase_le_one e k) k)
    · change _ ≤ 1 ^ (k + 1) * passBase e k
      rw [one_pow, one_mul, passBase]
      split_ifs with h
      · exact h1
      · refine pow_le_pow_of_le_one zero_le h34 ?_
        by_contra hlt
        exact h (halted_mono (by omega) hN)
  have h := eq_chargedLfp_of_isFixedPt_of_shareScale_le_one hfl
    (fun k => (isShareProfile_shares_one.2 k).le) (chargedPhiAtShares_value one_pos e)
  rw [chargedLfp_eq_pow_mul hr, ← h]
  push_cast
  rw [one_pow, one_mul]

/-- The least fixed point is finite and positive at every rule and every code, at a positive scale.
Here, on the pass/stop chain, the charge is `charge r e` and the shares are `shares r`, `r` the
scale and `e` the code.
-/
theorem isSolvedCharge_chargedLfp_charge (hr : 0 < r) (e : Code) :
    passStop.IsSolvedCharge (charge r e) (shares r)
      (passStop.chargedLfp (charge r e) (shares r)) := by
  have hle : ∀ n, passStop.chargedLfp (charge r e) (shares r) n ≤
      ((r ^ n * value n : ℝ≥0) : ℝ≥0∞) := fun n =>
    chargedLfp_le_of_isSupersolution (chargedPhiAtShares_value hr e).le n
  have hfin : ∀ n, passStop.chargedLfp (charge r e) (shares r) n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hle n)
  refine ⟨fun n => ?_, hfin, chargedPhiAtShares_chargedLfp _ _⟩
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_charge_apply]
  refine ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top ENNReal.coe_ne_top ?_,
    ENNReal.div_ne_top ENNReal.coe_ne_top ?_⟩)
  · exact ENNReal.coe_ne_zero.mpr (isPositiveCharge_charge hr e n false).ne'
  · exact (add_pos_of_pos_of_nonneg (ENNReal.coe_pos.mpr (isPositiveCharge_charge hr e n true))
      zero_le).ne'

/-- The entry of the pricing output at the pass of `R_n`, where the code halts. -/
def passProb (e : Code) (n : ℕ) : ℝ≥0 :=
  (3 + 14 * 2 ^ (n + 1)) / (2 * (passBase e n + 2 + 14 * 2 ^ (n + 1)))

/-- **The priced law where the code halts on input `0`**: on the pass/stop chain, at the charge
`charge r e` and the shares `shares r`, the pass of `R_n` has probability `(1 + Y_{n+1})/(2(u +
Y_{n+1}))`, `u` its charge before the scale; the scale `r` is positive. -/
theorem pricingOutput_true_of_dom (hr : 0 < r) (he : (e.eval 0).Dom) (n : ℕ) :
    passStop.pricingOutput (charge r e) (shares r)
      (passStop.chargedLfp (charge r e) (shares r)) n true = passProb e n := by
  have hu := passBase_pos e n
  have hne : r ^ (n + 1) * passBase e n + r ^ (n + 1) * value (n + 1) ≠ 0 := by positivity
  rw [chain_pricingOutput_apply, chargedLfp_eq_of_dom hr he, chargedLfp_eq_of_dom hr he]
  change (shareValue r n true : ℝ≥0∞) * _ / (((r ^ (n + 1) * passBase e n : ℝ≥0) : ℝ≥0∞) + _) = _
  rw [show ((Bool.toNat true : ℕ) : ℝ≥0∞) = 1 by simp, one_mul, ← ENNReal.coe_add,
    ← ENNReal.coe_mul, ← ENNReal.coe_div hne, ENNReal.coe_inj, ← NNReal.coe_inj]
  have hr' : (0 : ℝ) < r := hr
  have hu' : (0 : ℝ) < passBase e n := hu
  simp only [shareValue, passProb, value, if_true]
  push_cast
  field_simp
  ring

/-- The stop of `R_n` brings `1/2` to the charge per node of the pricing output at the least fixed
point, where the code halts on input `0`, at a positive scale. Here, on the pass/stop chain, the
charge is `charge r e` and the shares are `shares r`, `r` the scale and `e` the code. -/
theorem pricingOutput_false_mul_charge_of_dom (hr : 0 < r) (he : (e.eval 0).Dom) (n : ℕ) :
    passStop.pricingOutput (charge r e) (shares r)
      (passStop.chargedLfp (charge r e) (shares r)) n false * charge r e n false = 2⁻¹ := by
  have ha0 : (charge r e n false : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (isPositiveCharge_charge hr e n false).ne'
  rw [chain_pricingOutput_apply, chargedLfp_eq_of_dom hr he]
  rw [show ((Bool.toNat false : ℕ) : ℝ≥0∞) = 0 by simp, zero_mul, add_zero,
    ENNReal.div_mul_cancel ha0 ENNReal.coe_ne_top]
  change (shareValue r n false : ℝ≥0∞) * _ = _
  rw [← ENNReal.coe_mul, show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by
    rw [ENNReal.coe_inv two_ne_zero]; rfl, ENNReal.coe_inj, ← NNReal.coe_inj]
  have hr' : (0 : ℝ) < r := hr
  simp only [shareValue, value, Bool.false_eq_true, if_false]
  push_cast
  field_simp
  ring

/-- The pass probability is at least one half. -/
theorem half_le_passProb (e : Code) (n : ℕ) : 2⁻¹ ≤ passProb e n := by
  have hu : (passBase e n : ℝ) ≤ 1 := passBase_le_one e n
  rw [passProb, ← NNReal.coe_le_coe]
  push_cast
  rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- **Where the code halts on input `0` the output's expected charge at `R_0` is at most `5`**, at a
scale between `1` and `4/3`. Here, on the pass/stop chain, the charge is `charge r e` and the shares
are `shares r`, `r` the scale and `e` the code. -/
theorem expectedCharge_zero_le_of_dom (h1 : 1 ≤ r) (h2 : r ≤ 4 / 3) (he : (e.eval 0).Dom) :
    passStop.expectedCharge (charge r e) (passStop.pricingOutput (charge r e) (shares r)
      (passStop.chargedLfp (charge r e) (shares r))) 0 ≤ 5 := by
  have hr : 0 < r := zero_lt_one.trans_le h1
  refine (expectedCharge_le_of_le (y := fun n => ((2 + 3 * r ^ n : ℝ≥0) : ℝ≥0∞))
    (fun n => ?_) 0).trans (by norm_num)
  rw [chargePerNode_add_meanMatrix_smul_apply]
  refine (tsum_bool _).trans_le ?_
  rw [chain_prodCharge, chain_prodCharge, pricingOutput_true_of_dom hr he,
    show ((Bool.toNat false : ℕ) : ℝ≥0∞) = 0 by simp, zero_mul, add_zero,
    pricingOutput_false_mul_charge_of_dom hr he, show ((Bool.toNat true : ℕ) : ℝ≥0∞) = 1 by simp,
    one_mul]
  change 2⁻¹ + (passProb e n : ℝ≥0∞) * (((r ^ (n + 1) * passBase e n : ℝ≥0) : ℝ≥0∞) + _) ≤ _
  rw [← ENNReal.coe_add, ← ENNReal.coe_mul, show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by
    rw [ENNReal.coe_inv two_ne_zero]; rfl, ← ENNReal.coe_add, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe]
  have hu : (passBase e n : ℝ) ≤ 1 := passBase_le_one e n
  have hu0 : (0 : ℝ) < passBase e n := passBase_pos e n
  have hT : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h2' : (r : ℝ) ≤ 4 / 3 := by exact_mod_cast h2
  have h1' : (1 : ℝ) ≤ r := by exact_mod_cast h1
  have hrn : (1 : ℝ) ≤ (r : ℝ) ^ n := one_le_pow₀ h1'
  have hP : (passProb e n : ℝ) ≤ 31 / 60 := by
    rw [passProb]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]
    linarith
  push_cast
  have hstep : (r : ℝ) ^ (n + 1) * passBase e n + (2 + 3 * (r : ℝ) ^ (n + 1)) ≤
      2 + 4 * (4 / 3 * (r : ℝ) ^ n) := by
    have h3 : (r : ℝ) ^ (n + 1) ≤ 4 / 3 * (r : ℝ) ^ n := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right h2' (by positivity)
    have h4 : (r : ℝ) ^ (n + 1) * passBase e n ≤ (r : ℝ) ^ (n + 1) :=
      mul_le_of_le_one_right (by positivity) hu
    linarith
  have := mul_le_mul hP hstep (by positivity) (by norm_num)
  linarith

/-- **Where the code halts on input `0` the harmonic part at the least fixed point is at least `14`
at `R_0`**, at a scale at least one. Here, on the pass/stop chain, the charge is `charge r e` and
the shares are `shares r`, `r` the scale and `e` the code. -/
theorem le_harmonicPart_zero_of_dom (h1 : 1 ≤ r) (he : (e.eval 0).Dom) :
    14 ≤ passStop.harmonicPart (charge r e) (shares r)
      (passStop.chargedLfp (charge r e) (shares r)) 0 := by
  have hr : 0 < r := zero_lt_one.trans_le h1
  rw [harmonicPart_apply]
  refine le_iInf fun j => ?_
  rw [chain_meanMatrix_pow_smul_apply, zero_add]
  have hmean : ∀ i, (2⁻¹ : ℝ≥0∞) ≤ chainMean (fun _ b => Bool.toNat b)
      (passStop.pricingOutput (charge r e) (shares r)
        (passStop.chargedLfp (charge r e) (shares r))) (0 + i) := fun i => by
    rw [chainMean]
    refine le_trans ?_ (ENNReal.le_tsum true)
    rw [zero_add, pricingOutput_true_of_dom hr he, Bool.toNat_true, Nat.cast_one, mul_one,
      show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_inv two_ne_zero]; rfl]
    exact ENNReal.coe_le_coe.mpr (half_le_passProb e i)
  calc (14 : ℝ≥0∞) = 2⁻¹ ^ j * (14 * 2 ^ j) := by
        rw [mul_left_comm, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_pow, mul_one]
    _ ≤ _ := by
        refine mul_le_mul' ?_ ?_
        · rw [← card_range j, ← prod_const, card_range]
          exact prod_le_prod' fun i _ => hmean i
        · rw [chargedLfp_eq_of_dom hr he]
          have hv : (14 * 2 ^ j : ℝ≥0) ≤ r ^ j * value j := by
            calc (14 * 2 ^ j : ℝ≥0) ≤ value j := le_add_self
              _ ≤ r ^ j * value j := le_mul_of_one_le_left zero_le (one_le_pow₀ h1)
          have := ENNReal.coe_le_coe.mpr hv
          push_cast at this
          push_cast
          exact this

/-! ### The computable rows -/

/-- The fraction code of `a + 14·2^{n+1}`. -/
def towerCode (a n : ℕ) : FracCode :=
  FracCode.add (FracCode.ofNat a)
    (FracCode.natMul 14 (FracCode.pow (FracCode.ofNat 2) (n + 1)))

/-- The code `towerCode a n` names `a + 14·2^{n+1}`. -/
theorem ofFracCode_towerCode (a n : ℕ) :
    ENNReal.ofFracCode (towerCode a n) = (a : ℝ≥0∞) + 14 * 2 ^ (n + 1) := by
  simp [towerCode]

/-- The code `towerCode a` is primitive recursive. -/
theorem primrec_towerCode (a : ℕ) : Primrec (towerCode a) :=
  FracCode.primrec₂_add.comp (Primrec.const _) (FracCode.primrec₂_natMul.comp (Primrec.const _)
    (FracCode.primrec₂_pow.comp (Primrec.const _) Primrec.succ))

/-- The fraction code of the pass's charge before the scale. -/
def passBaseCode (q : Code × ℕ) : FracCode :=
  bif halted q.1 0 q.2 then FracCode.ofNat 1 else FracCode.pow (some (3, 3)) (q.2 + 1)

/-- The code `passBaseCode` names the base of the pass charge. -/
theorem ofFracCode_passBaseCode (e : Code) (n : ℕ) :
    ENNReal.ofFracCode (passBaseCode (e, n)) = passBase e n := by
  have h34 : ENNReal.ofFracCode (some (3, 3)) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofFracCode_some, ENNReal.coe_div (by norm_num)]
    norm_num
  unfold passBaseCode passBase
  cases halted e 0 n
  · simp only [cond_false, Bool.false_eq_true, if_false, ENNReal.ofFracCode_pow, h34,
      ENNReal.coe_pow]
  · simp

/-- The code of the base of the pass charge is primitive recursive. -/
theorem primrec_passBaseCode : Primrec passBaseCode :=
  Primrec.cond ShareScaleAboveOneHaltingWitness.primrec_halted (Primrec.const _)
    (FracCode.primrec₂_pow.comp (Primrec.const _) (Primrec.succ.comp Primrec.snd))

/-- The fraction codes of the charge at the scale named by `ρ`. -/
def chargeCode (ρ : FracCode) (e : Code) (q : ℕ × ℕ) : FracCode :=
  bif decide (q.2 = 0) then
    FracCode.div (FracCode.add (passBaseCode (e, q.1)) (towerCode 2 q.1))
      (FracCode.add (FracCode.natMul 2 (passBaseCode (e, q.1))) (towerCode 1 q.1))
  else FracCode.mul (FracCode.pow ρ (q.1 + 1)) (passBaseCode (e, q.1))

/-- The code of the charge is primitive recursive. -/
theorem primrec₂_chargeCode (ρ : FracCode) : Primrec₂ (chargeCode ρ) := by
  have hb : Primrec fun a : Code × ℕ × ℕ => passBaseCode (a.1, a.2.1) :=
    primrec_passBaseCode.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  exact Primrec.cond (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
    (FracCode.primrec₂_div.comp
      (FracCode.primrec₂_add.comp hb ((primrec_towerCode 2).comp (Primrec.fst.comp Primrec.snd)))
      (FracCode.primrec₂_add.comp (FracCode.primrec₂_natMul.comp (Primrec.const _) hb)
        ((primrec_towerCode 1).comp (Primrec.fst.comp Primrec.snd))))
    (FracCode.primrec₂_mul.comp (FracCode.primrec₂_pow.comp (Primrec.const _)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))) hb)

/-- The fraction codes of the shares at the scale named by `ρ`. -/
def shareCode (ρ : FracCode) (q : ℕ × ℕ) : FracCode :=
  bif decide (q.2 = 0) then
    FracCode.div (FracCode.ofNat 1) (FracCode.mul (towerCode 4 q.1) (FracCode.pow ρ q.1))
  else FracCode.div (FracCode.mul ρ (towerCode 3 q.1)) (towerCode 4 q.1)

/-- The code of the shares is primitive recursive. -/
theorem primrec_shareCode (ρ : FracCode) : Primrec (shareCode ρ) :=
  Primrec.cond (Primrec.eq.decide.comp Primrec.snd (Primrec.const 0))
    (FracCode.primrec₂_div.comp (Primrec.const _) (FracCode.primrec₂_mul.comp
      ((primrec_towerCode 4).comp Primrec.fst)
      (FracCode.primrec₂_pow.comp (Primrec.const _) Primrec.fst)))
    (FracCode.primrec₂_div.comp (FracCode.primrec₂_mul.comp (Primrec.const _)
      ((primrec_towerCode 3).comp Primrec.fst)) ((primrec_towerCode 4).comp Primrec.fst))

/-- **The charge is a computable row** over the codes, at a scale named by a fraction code. -/
theorem isComputableRow_charge {ρ : FracCode} (hρ : ENNReal.ofFracCode ρ = r) :
    (passStopComputablePresentation Code).IsComputableRow
      fun e n b => (charge r e n b : ℝ≥0∞) := by
  refine ⟨chargeCode ρ, (primrec₂_chargeCode ρ).to_comp, fun e n b => ?_⟩
  cases b
  · change (stopCharge (passBase e n) n : ℝ≥0∞) = ENNReal.ofFracCode (chargeCode ρ e (n, 0))
    rw [stopCharge, ENNReal.coe_div (by positivity)]
    simp only [chargeCode, decide_true, cond_true, ENNReal.ofFracCode_div, ENNReal.ofFracCode_add,
      ENNReal.ofFracCode_natMul, ofFracCode_passBaseCode, ofFracCode_towerCode]
    push_cast
    rw [add_assoc, add_assoc]
  · change ((r ^ (n + 1) * passBase e n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (chargeCode ρ e (n, 1))
    simp [chargeCode, ofFracCode_passBaseCode, hρ]

/-- **The shares are a computable row**, at a positive scale named by a fraction code. -/
theorem isComputableRow_shares (hr : 0 < r) {ρ : FracCode} (hρ : ENNReal.ofFracCode ρ = r) :
    (passStopComputablePresentation Code).IsComputableRow fun _ => shares r := by
  refine ⟨fun _ q => shareCode ρ q, ((primrec_shareCode ρ).to_comp.comp Computable.snd).to₂,
    fun e n b => ?_⟩
  cases b
  · change ((1 / ((4 + 14 * 2 ^ (n + 1)) * r ^ n) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofFracCode (shareCode ρ (n, 0))
    rw [ENNReal.coe_div (by positivity)]
    simp [shareCode, ofFracCode_towerCode, hρ]
  · change ((r * (3 + 14 * 2 ^ (n + 1)) / (4 + 14 * 2 ^ (n + 1)) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofFracCode (shareCode ρ (n, 1))
    rw [ENNReal.coe_div (by positivity)]
    simp [shareCode, ofFracCode_towerCode, hρ]

/-! ### The two readings -/

/-- **The harmonic part at the least fixed point has no upper approximation uniform in the code**,
at a scale of at least `1`. Here, on the pass/stop chain, the charge is `charge r e` and the shares
are `shares r`, `r` the scale and `e` the code. -/
theorem not_isUpperSemicomputable_harmonicPart (h1 : 1 ≤ r) :
    ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
      passStop.harmonicPart (charge r q.1) (shares r)
        (passStop.chargedLfp (charge r q.1) (shares r)) q.2 := by
  have hr : 0 < r := zero_lt_one.trans_le h1
  intro h
  refine ShareScaleAboveOneHaltingWitness.not_isUpperSemicomputable_of_dom_ge_of_not_dom_le
    (n := 0) (a := 4) (b := 14) (by norm_num) (fun e he => le_harmonicPart_zero_of_dom h1 he)
    (fun e he => ?_)
    (h.comp (f := fun e : Code => (e, 0)) (Computable.id.pair (Computable.const 0)))
  refine le_trans ?_ (chargedLfp_zero_le_of_not_dom hr he)
  rw [harmonicPart_apply]
  exact (iInf_le _ 0).trans (by rw [pow_zero, one_smul])

/-- **The least fixed point minus the output's expected charge has no upper approximation uniform in
the code**, at a scale between `1` and `4/3`. Here, on the pass/stop chain, the charge is
`charge r e` and the shares are `shares r`, `r` the scale and `e` the code. -/
theorem not_isUpperSemicomputable_sub (h1 : 1 ≤ r) (h2 : r ≤ 4 / 3) :
    ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
      passStop.chargedLfp (charge r q.1) (shares r) q.2 -
        passStop.expectedCharge (charge r q.1) (passStop.pricingOutput (charge r q.1) (shares r)
          (passStop.chargedLfp (charge r q.1) (shares r))) q.2 := by
  have hr : 0 < r := zero_lt_one.trans_le h1
  intro h
  refine ShareScaleAboveOneHaltingWitness.not_isUpperSemicomputable_of_dom_ge_of_not_dom_le
    (n := 0) (a := 4) (b := 11) (by norm_num) (fun e he => ?_)
    (fun e he => tsub_le_self.trans (chargedLfp_zero_le_of_not_dom hr he))
    (h.comp (f := fun e : Code => (e, 0)) (Computable.id.pair (Computable.const 0)))
  dsimp only
  have hx : passStop.chargedLfp (charge r e) (shares r) 0 = 16 := by
    rw [chargedLfp_eq_of_dom hr he, pow_zero, one_mul, value]
    norm_num
  rw [hx]
  refine le_trans (le_of_eq ?_) (tsub_le_tsub_left (expectedCharge_zero_le_of_dom h1 h2 he) 16)
  rw [show (16 : ℝ≥0∞) = 11 + 5 by norm_num, ENNReal.add_sub_cancel_right (by norm_num)]

/-- **Without a charge floor neither the harmonic part nor the gap to the expected charge need be
upper semicomputable.** On the pass/stop chain, a productive skeleton presented over the codes, at
one share profile and the charges `charge 1 e`, computable rows, each charge positive: the harmonic
part at the least fixed point, over the code and the rule, is not upper semicomputable, and neither
is the least fixed point minus the output's expected charge, which equals it
(`CountableSkeleton.IsSolvedCharge.expectedCharge_add_harmonicPart`). The charge has no floor at a
code that never halts on input `0`. -/
theorem gap_not_isUpperSemicomputable_without_floor :
    passStop.Productive ∧
      (passStopComputablePresentation Code).IsComputableRow
        (fun e n b => (charge 1 e n b : ℝ≥0∞)) ∧
      (passStopComputablePresentation Code).IsComputableRow (fun _ => shares 1) ∧
      (∀ e, passStop.IsPositiveCharge (charge 1 e)) ∧
      (∀ e : Code, ¬ (e.eval 0).Dom → ¬ passStop.HasChargeFloor (charge 1 e)) ∧
      passStop.IsShareProfile (shares 1) ∧
      (∀ e, passStop.IsSolvedCharge (charge 1 e) (shares 1)
        (passStop.chargedLfp (charge 1 e) (shares 1))) ∧
      (¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
        passStop.harmonicPart (charge 1 q.1) (shares 1)
          (passStop.chargedLfp (charge 1 q.1) (shares 1)) q.2) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
        passStop.chargedLfp (charge 1 q.1) (shares 1) q.2 -
          passStop.expectedCharge (charge 1 q.1) (passStop.pricingOutput (charge 1 q.1) (shares 1)
            (passStop.chargedLfp (charge 1 q.1) (shares 1))) q.2 := by
  have hone : ENNReal.ofFracCode (FracCode.ofNat 1) = ((1 : ℝ≥0) : ℝ≥0∞) := by simp
  refine ⟨passStop_productive,
    isComputableRow_charge hone, isComputableRow_shares one_pos hone,
    isPositiveCharge_charge one_pos, fun e he ⟨c, hc, hle⟩ => ?_, isShareProfile_shares_one,
    isSolvedCharge_chargedLfp_charge one_pos, not_isUpperSemicomputable_harmonicPart le_rfl,
    not_isUpperSemicomputable_sub le_rfl (by rw [← NNReal.coe_le_coe]; norm_num)⟩
  have hh : ∀ n, halted e 0 n = false := fun n => by
    by_contra h
    exact he ((exists_halted_iff e 0).mp ⟨n, by simpa using h⟩)
  have h34 : (3 / 4 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc h34
  have h := hle n true
  have h3 : charge 1 e n true = (3 / 4) ^ (n + 1) := by simp [charge, passBase, hh n]
  rw [h3] at h
  exact absurd (h.trans (pow_le_pow_of_le_one zero_le h34.le n.le_succ)) (not_le.mpr hn)

/-- **Above share scale one, under a charge floor, neither the harmonic part nor the gap to the
expected charge need be upper semicomputable.** On the pass/stop chain, a productive skeleton
presented over the codes, at one table of unnormalised shares of share scale above `1` and at most
`4/3` at every rule and the charges `charge (4/3) e`, computable rows, each charge at least `1`: the
harmonic part at the least fixed point, over the code and the rule, is not upper semicomputable, and
neither is the least fixed point minus the output's expected charge. -/
theorem gap_not_isUpperSemicomputable_above_shareScale_one :
    passStop.Productive ∧
      (passStopComputablePresentation Code).IsComputableRow
        (fun e n b => (charge (4 / 3) e n b : ℝ≥0∞)) ∧
      (passStopComputablePresentation Code).IsComputableRow (fun _ => shares (4 / 3)) ∧
      (∀ e n b, 1 ≤ charge (4 / 3) e n b) ∧
      passStop.IsUnnormalizedShares (shares (4 / 3)) ∧
      (∀ n, 1 < passStop.shareScale (shares (4 / 3)) n ∧
        passStop.shareScale (shares (4 / 3)) n ≤ ((4 / 3 : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ e, passStop.IsSolvedCharge (charge (4 / 3) e) (shares (4 / 3))
        (passStop.chargedLfp (charge (4 / 3) e) (shares (4 / 3)))) ∧
      (¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
        passStop.harmonicPart (charge (4 / 3) q.1) (shares (4 / 3))
          (passStop.chargedLfp (charge (4 / 3) q.1) (shares (4 / 3))) q.2) ∧
      ¬ ENNReal.IsUpperSemicomputable fun q : Code × ℕ =>
        passStop.chargedLfp (charge (4 / 3) q.1) (shares (4 / 3)) q.2 -
          passStop.expectedCharge (charge (4 / 3) q.1)
            (passStop.pricingOutput (charge (4 / 3) q.1) (shares (4 / 3))
              (passStop.chargedLfp (charge (4 / 3) q.1) (shares (4 / 3)))) q.2 := by
  have hρ : ENNReal.ofFracCode (some (4, 2)) = ((4 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofFracCode_some, ENNReal.coe_div (by norm_num)]
    norm_num
  have h1 : (1 : ℝ≥0) ≤ 4 / 3 := by rw [← NNReal.coe_le_coe]; norm_num
  have hr : (0 : ℝ≥0) < 4 / 3 := by positivity
  refine ⟨passStop_productive,
    isComputableRow_charge hρ, isComputableRow_shares hr hρ, fun e n b => ?_,
    isUnnormalizedShares_shares hr, fun n => ?_, isSolvedCharge_chargedLfp_charge hr,
    not_isUpperSemicomputable_harmonicPart h1, not_isUpperSemicomputable_sub h1 le_rfl⟩
  · cases b
    · exact one_le_stopCharge (passBase_le_one e n) n
    · change 1 ≤ (4 / 3) ^ (n + 1) * passBase e n
      unfold passBase
      split_ifs
      · rw [mul_one]
        exact one_le_pow₀ h1
      · rw [← mul_pow]
        exact one_le_pow₀ (by rw [← NNReal.coe_le_coe]; norm_num)
  · rw [shareScale_shares, ENNReal.one_lt_coe_iff, ENNReal.coe_le_coe, ← NNReal.coe_lt_coe,
      ← NNReal.coe_le_coe]
    have hT : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hR : (1 : ℝ) ≤ (4 / 3) ^ n := one_le_pow₀ (by norm_num)
    simp only [shareValue, if_true, Bool.false_eq_true, if_false]
    push_cast
    constructor
    · refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (by positivity))
      rw [lt_div_iff₀ (by positivity), pow_succ]
      linarith
    · have h5 : 1 / ((4 + 14 * 2 ^ (n + 1)) * (4 / 3 : ℝ) ^ n) ≤ 1 / (4 + 14 * 2 ^ (n + 1)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact le_mul_of_one_le_right (by positivity) hR
      refine (add_le_add le_rfl h5).trans ?_
      rw [← add_div, div_le_iff₀ (by positivity)]
      linarith

end GapHaltingWitness

end CountableSkeleton

end PricedGrammars

end

end
