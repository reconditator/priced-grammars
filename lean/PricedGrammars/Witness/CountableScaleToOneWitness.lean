/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PassStopHarmonicRay

/-!
# Two solved charges at share scales above one that tend to one

Under a charge floor there is one solved charge where finitely many rules have a share scale above
one (`CountableSkeleton.IsSolvedCharge.eq_of_finite_one_lt_shareScale`). On the pass/stop chain at
the unit charge, with shares whose share scale is above one at every rule and tends to one, there
are two: the least fixed point, at most `n + 1` at `R_n`, and `2(n+1)²`.

## Main definitions

* `CountableSkeleton.ScaleToOneWitness.shares` — the shares, `(n+2)²/(n+1)²` on the pass of `R_n`
  and `1/(2(n+1)²(1 + 2(n+2)²))` on its stop.
* `CountableSkeleton.ScaleToOneWitness.dearCharge` — the dear solved charge `2(n+1)²`.

## Main results

* `CountableSkeleton.ScaleToOneWitness.two_solvedCharges_with_shareScale_tendsto_one` — two solved
  charges at share scales above one that tend to one.

## Modeling decisions

* **The dear solved charge** is chosen first and the shares are read off it.

## Scope

* One chain at the unit charge.

## Tags

countable skeleton, pass/stop chain, solved charge, uniqueness, share scale, witness
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ScaleToOneWitness


/-- The shares in `ℝ≥0`: `(n+2)²/(n+1)²` on the pass of `R_n`, `1/(2(n+1)²(1 + 2(n+2)²))` on its
stop. -/
def shareValue (n : ℕ) (b : Bool) : ℝ≥0 :=
  if b then ((n : ℝ≥0) + 2) ^ 2 / ((n : ℝ≥0) + 1) ^ 2
  else 1 / (2 * ((n : ℝ≥0) + 1) ^ 2 * (1 + 2 * ((n : ℝ≥0) + 2) ^ 2))

/-- **The shares** on the pass/stop chain, in `[0, ∞]`. -/
def shares : ∀ n, passStop.Production n → ℝ≥0∞ := fun n b => (shareValue n b : ℝ≥0∞)

/-- The dear solved charge `2(n+1)²`. -/
def dearCharge (n : ℕ) : ℝ≥0 := 2 * ((n : ℝ≥0) + 1) ^ 2

/-- The shares of the chain are positive. -/
theorem shareValue_pos (n : ℕ) (b : Bool) : 0 < shareValue n b := by
  unfold shareValue
  split_ifs <;> positivity

/-- The charged operator at the unit charge and the shares, at a finite vector. -/
theorem chargedPhiAtShares_coe (y : ℕ → ℝ≥0) (n : ℕ) :
    passStop.chargedPhiAtShares passStop.unitCharge shares (fun k => (y k : ℝ≥0∞)) n =
      ((shareValue n false + shareValue n true / (1 + y (n + 1)))⁻¹ : ℝ≥0) := by
  have h1 : (1 + y (n + 1) : ℝ≥0) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos zero_le).ne'
  have h2 : shareValue n false + shareValue n true / (1 + y (n + 1)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (shareValue_pos n false) zero_le).ne'
  rw [chain_chargedPhiAtShares_apply, chainPricingStep, ENNReal.coe_inv h2, ENNReal.coe_add,
    ENNReal.coe_div h1, ENNReal.coe_add, ENNReal.coe_one]
  refine congrArg _ ((tsum_bool _).trans ?_)
  simp [shares, unitCharge]

/-- **`2(n+1)²` is a solved charge** at the unit charge and `shares`. -/
theorem isSolvedCharge_dearCharge :
    passStop.IsSolvedCharge passStop.unitCharge shares fun n => (dearCharge n : ℝ≥0∞) := by
  refine ⟨fun n => ENNReal.coe_pos.mpr (by unfold dearCharge; positivity),
    fun n => ENNReal.coe_ne_top, funext fun n => ?_⟩
  rw [chargedPhiAtShares_coe, ENNReal.coe_inj, inv_eq_iff_eq_inv, ← NNReal.coe_inj]
  simp only [shareValue, dearCharge, if_true, Bool.false_eq_true, if_false]
  push_cast
  field_simp
  ring

/-- **The least fixed point at `R_n` is at most `n + 1`.** Here the chain is the pass/stop chain,
the charge the unit charge and the shares `shares`. -/
theorem chargedLfp_le (n : ℕ) :
    passStop.chargedLfp passStop.unitCharge shares n ≤ ((n + 1 : ℝ≥0) : ℝ≥0∞) := by
  refine chargedLfp_le_of_isSupersolution (y := fun n : ℕ => (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ≥0∞))
    (fun n => ?_) n
  rw [chargedPhiAtShares_coe fun n => (n : ℝ≥0) + 1, ENNReal.coe_le_coe]
  refine (inv_anti₀ (div_pos (shareValue_pos n true) (by positivity)) le_add_self).trans ?_
  rw [inv_div, ← NNReal.coe_le_coe]
  simp only [shareValue, if_true]
  push_cast
  rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]

/-- The least fixed point is a solved charge. Here the chain is the pass/stop chain, the charge the
unit charge and the shares `shares`. -/
theorem isSolvedCharge_chargedLfp :
    passStop.IsSolvedCharge passStop.unitCharge shares
      (passStop.chargedLfp passStop.unitCharge shares) := by
  have hfin : ∀ n, passStop.chargedLfp passStop.unitCharge shares n ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top ENNReal.coe_ne_top (chargedLfp_le n)
  have hc : (fun n => (((passStop.chargedLfp passStop.unitCharge shares n).toNNReal : ℝ≥0) :
      ℝ≥0∞)) = passStop.chargedLfp passStop.unitCharge shares :=
    funext fun n => ENNReal.coe_toNNReal (hfin n)
  refine ⟨fun n => ?_, hfin, chargedPhiAtShares_chargedLfp _ _⟩
  rw [← chargedPhiAtShares_chargedLfp, ← hc, chargedPhiAtShares_coe]
  exact ENNReal.coe_pos.mpr
    (inv_pos.mpr (add_pos_of_pos_of_nonneg (shareValue_pos n false) zero_le))

/-- The share scale at `R_n` is the sum of the two shares. -/
theorem shareScale_shares (n : ℕ) :
    passStop.shareScale shares n = ((shareValue n true + shareValue n false : ℝ≥0) : ℝ≥0∞) := by
  rw [shareScale_apply]
  refine (tsum_bool _).trans ?_
  rw [add_comm]
  exact (ENNReal.coe_add _ _).symm

/-- **Finitely many rules are needed: a share scale above one that tends to one leaves two solved
charges.** On the pass/stop chain at the unit charge and the shares `shares`: the skeleton is
productive, the unit charge has a floor, the shares are unnormalised, the share scale is above one
at every rule and tends to one along the chain, the least fixed point is a solved charge, at most
`1` at `R_0`, and `2(n+1)²` is another, `2` at `R_0`. -/
theorem two_solvedCharges_with_shareScale_tendsto_one :
    passStop.Productive ∧ passStop.HasChargeFloor passStop.unitCharge ∧
      passStop.IsUnnormalizedShares shares ∧ (∀ n, 1 < passStop.shareScale shares n) ∧
      Tendsto (fun n : ℕ => passStop.shareScale shares n) atTop (𝓝 1) ∧
      passStop.IsSolvedCharge passStop.unitCharge shares
        (passStop.chargedLfp passStop.unitCharge shares) ∧
      passStop.chargedLfp passStop.unitCharge shares 0 ≤ 1 ∧
      passStop.IsSolvedCharge passStop.unitCharge shares (fun n => (dearCharge n : ℝ≥0∞)) ∧
      dearCharge 0 = 2 := by
  refine ⟨passStop_productive, passStop.hasChargeFloor_unitCharge,
    fun n b => ⟨ENNReal.coe_pos.mpr (shareValue_pos n b), ENNReal.coe_ne_top⟩, fun n => ?_, ?_,
    isSolvedCharge_chargedLfp, by simpa using chargedLfp_le 0, isSolvedCharge_dearCharge,
    by norm_num [dearCharge]⟩
  · rw [shareScale_shares, ENNReal.one_lt_coe_iff]
    refine lt_of_lt_of_le ?_ le_self_add
    rw [← NNReal.coe_lt_coe]
    simp only [shareValue, if_true]
    push_cast
    rw [one_lt_div (by positivity)]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  · simp only [shareScale_shares]
    rw [← ENNReal.coe_one, ENNReal.tendsto_coe, ← NNReal.tendsto_coe]
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hup : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ 2 + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 1) := by
      simpa using ((h0.const_add 1).pow 2).add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => ?_)
      fun n => ?_
    · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      simp only [shareValue, if_true, Bool.false_eq_true, if_false]
      push_cast
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      rw [one_le_div (by positivity)]
      nlinarith
    · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      simp only [shareValue, if_true, Bool.false_eq_true, if_false]
      push_cast
      refine add_le_add (le_of_eq ?_) (one_div_le_one_div_of_le (by positivity) ?_)
      · field_simp
        ring
      · nlinarith [sq_nonneg ((n : ℝ) + 1), mul_nonneg hn hn,
          mul_nonneg (sq_nonneg ((n : ℝ) + 1)) (sq_nonneg ((n : ℝ) + 2))]

end ScaleToOneWitness

end CountableSkeleton

end PricedGrammars

end

end
