/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.FamilyOfALaw

/-!
# A law of finite expected charge that no profile with the positive rule floor prices

On `S → a_k⟨T⟩`, `T → b_k` (`k ≥ 0`), every production of the root rule charged `2^{−k}` and every
production of `T` charged `1`: the skeleton is rank-decreasing, the charge positive with no floor.
The law with the row `2^{−(k+1)}` at both rules is strictly positive and has finite expected charge.
A share profile whose chart is that law has shares at `S` of the order of the probabilities, since
the reference `⟨T⟩` alone is worth `1`; divided by the charges `2^{−k}` their sum diverges. So on a
rank-decreasing skeleton without a charge floor the chart need not carry the profiles with the
positive rule floor onto all the laws of finite expected charge.

## Main results

* `CountableSkeleton.RankDecreasingFloorWitness.law_mem_lawsOfFiniteExpectedCharge` — the law is
  strictly positive and of finite expected charge.
* `CountableSkeleton.RankDecreasingFloorWitness.chart_ne_rows_of_hasPositiveRuleFloor` — no share
  profile with the positive rule floor has that law as its chart.
* `CountableSkeleton.RankDecreasingFloorWitness.chart_chartInv_law` — the exact read-off of the law
  (`CountableSkeleton.chartInv`) has a positive finite least fixed point, its chart is the law, and
  it has not the positive rule floor.

## Modeling decisions

* The rules are `Bool` (`S` is `false`, `T` is `true`) and both have the productions `ℕ`; the
  production `k` of `S` references `T` once and those of `T` reference nothing.

## Scope

* This module is a witness: one hand-built skeleton with two rules, at one charge and one law. The
  exact read-off of the law is not computed.

## Tags

countable skeleton, rank-decreasing, positive rule floor, chart, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace RankDecreasingFloorWitness

/-- **Two rules** `S → a_k⟨T⟩`, `T → b_k`: `S` is `false`, `T` is `true`. -/
abbrev twoLevels : CountableSkeleton Bool where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult v _ := if v then 0 else Finsupp.single true 1

/-- **The charge**: `2^{−k}` on the `k`-th production of `S`, `1` on those of `T`. -/
def charge : ∀ R, twoLevels.Production R → ℝ≥0 := fun v (k : ℕ) => if v then 1 else 2⁻¹ ^ k

/-- **The law**: the row `2^{−(k+1)}` at both rules. -/
def law : twoLevels.ProperLaw :=
  ⟨fun _ => ⟨fun k : ℕ => 2⁻¹ ^ (k + 1), by
    rw [ENNReal.summable.hasSum_iff]; exact ENNReal.tsum_inv_two_pow_add_one⟩⟩

/-- The law has the row `2^{−(k+1)}` at both rules of `S → a_k⟨T⟩`, `T → b_k`. -/
theorem law_rows (R : Bool) (k : ℕ) : law.rows R k = 2⁻¹ ^ (k + 1) := rfl

/-- The charge `2^{−k}` on `S → a_k⟨T⟩`, `1` on `T → b_k`, is positive. -/
theorem isPositiveCharge_charge : twoLevels.IsPositiveCharge charge := fun R p => by
  cases R <;> simp [charge]

/-- The charge `2^{−k}` on `S → a_k⟨T⟩`, `1` on `T → b_k`, has no floor. -/
theorem not_hasChargeFloor_charge : ¬ twoLevels.HasChargeFloor charge := by
  rintro ⟨c, hc, h⟩
  obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one hc (by norm_num : (2⁻¹ : ℝ≥0) < 1)
  have := h false k
  simp only [charge, Bool.false_eq_true, if_false] at this
  exact absurd (lt_of_le_of_lt this hk) (lt_irrefl _)

/-- The skeleton `S → a_k⟨T⟩`, `T → b_k` is rank-decreasing: `S` lies above `T`. -/
theorem rank_lt (R S : Bool) (h : twoLevels.Refs R S) :
    (if S then 0 else 1 : ℕ) < (if R then 0 else 1 : ℕ) := by
  obtain ⟨p, hp⟩ := h
  cases R <;> cases S <;> simp_all

/-- The production charge of the `k`-th production of `S` at a vector `x` is `2^{−k} + x(T)`. Here
the skeleton is `S → a_k⟨T⟩`, `T → b_k`, and the charge is `2^{−k}` on `S` and `1` on `T`. -/
theorem prodCharge_false (x : Bool → ℝ≥0∞) (k : ℕ) :
    twoLevels.prodCharge charge x (R := false) k = 2⁻¹ ^ k + x true := by
  simp [prodCharge, charge, ENNReal.inv_pow]

/-- The production charge of a production of `T` is `1`, at every vector. Here the skeleton is
`S → a_k⟨T⟩`, `T → b_k`, and the charge is `2^{−k}` on `S` and `1` on `T`. -/
theorem prodCharge_true (x : Bool → ℝ≥0∞) (k : ℕ) :
    twoLevels.prodCharge charge x (R := true) k = 1 := by
  simp [prodCharge, charge]

/-- **The law is strictly positive and has finite expected charge**. Here the skeleton is
`S → a_k⟨T⟩`, `T → b_k`, the charge `2^{−k}` on `S` and `1` on `T`, and the law has the row
`2^{−(k+1)}` at both rules. -/
theorem law_mem_lawsOfFiniteExpectedCharge :
    law ∈ twoLevels.lawsOfFiniteExpectedCharge charge := by
  refine ⟨fun R k => ENNReal.pow_pos (by simp) _, fun R => ?_⟩
  set y : Bool → ℝ≥0∞ := fun v => if v then 1 else 2 with hy
  have hle : twoLevels.expectedCharge charge law.rows ≤ y := by
    refine expectedCharge_le_of_le fun R => ?_
    have hc : ∀ R (k : ℕ), (charge R k : ℝ≥0∞) ≤ 1 := fun R k => by
      cases R
      · simp only [charge, Bool.false_eq_true, if_false]
        exact_mod_cast pow_le_one₀ (by positivity) (by norm_num : (2⁻¹ : ℝ≥0) ≤ 1)
      · simp [charge]
    have hd : twoLevels.chargePerNode charge law.rows R ≤ 1 := by
      calc twoLevels.chargePerNode charge law.rows R
          ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := ENNReal.tsum_le_tsum fun k => by
            rw [law_rows]; exact mul_le_of_le_one_right bot_le (hc R k)
        _ = 1 := ENNReal.tsum_inv_two_pow_add_one
    have hM : (twoLevels.meanMatrix law.rows • y) R ≤ if R then 0 else 1 := by
      rw [NonnegKernel.smul_apply]
      cases R
      · rw [tsum_bool]
        simp only [meanMatrix_apply, law_rows, hy]
        have : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ((1 : ℕ) : ℝ≥0∞) = 1 := by
          simpa using ENNReal.tsum_inv_two_pow_add_one
        simpa using this.le
      · simp [meanMatrix_apply]
    calc (twoLevels.chargePerNode charge law.rows + twoLevels.meanMatrix law.rows • y) R
        ≤ 1 + if R then 0 else 1 := add_le_add hd hM
      _ ≤ y R := by cases R <;> simp [hy, one_add_one_eq_two]
  exact ne_top_of_le_ne_top (by cases R <;> simp [hy]) (hle R)

/-- **No share profile with the positive rule floor has the law as its chart.** Here the skeleton is
`S → a_k⟨T⟩`, `T → b_k`, the charge `2^{−k}` on `S` and `1` on `T`, and the law has the row
`2^{−(k+1)}` at both rules. -/
theorem chart_ne_rows_of_hasPositiveRuleFloor {sp : ∀ R, twoLevels.Production R → ℝ≥0∞}
    (hsp : twoLevels.IsShareProfile sp) (hRF : twoLevels.HasPositiveRuleFloor charge sp) :
    twoLevels.chart charge sp ≠ law.rows := by
  intro h
  set Γ := twoLevels.chargedLfp charge sp with hΓ
  have hfix := chargedPhiAtShares_chargedLfp (G := twoLevels) charge sp
  have hT : Γ true = 1 := by
    have := congrFun hfix true
    rw [chargedPhiAtShares_apply] at this
    simp only [prodCharge_true, div_one] at this
    rw [show ∑' p, sp true p = 1 from hsp.2 true, inv_one] at this
    exact this.symm
  have hrow : ∀ k : ℕ, sp false k * Γ false / (2⁻¹ ^ k + 1) = 2⁻¹ ^ (k + 1) := fun k => by
    have := congrFun (congrFun h false) k
    rwa [chart_apply, pricingOutput_apply, prodCharge_false, ← hΓ, hT, law_rows] at this
  have hSt : Γ false ≠ ⊤ := fun htop => by
    have := hrow 0
    rw [htop, ENNReal.mul_top (hsp.1 false 0).1.ne'] at this
    norm_num at this
    rw [ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at this
    exact ENNReal.inv_ne_top.mpr two_ne_zero this.symm
  have hS0 : Γ false ≠ 0 := fun h0 => by
    have := hrow 0
    rw [h0, mul_zero, ENNReal.zero_div] at this
    exact absurd this.symm (by simp)
  have hge : ∀ k : ℕ, (2 * Γ false)⁻¹ ≤ sp false k / (charge false k : ℝ≥0∞) := fun k => by
    have hk0 : ((2⁻¹ : ℝ≥0∞) ^ k) ≠ 0 := (ENNReal.pow_pos (by simp) k).ne'
    have hkt : ((2⁻¹ : ℝ≥0∞) ^ k) ≠ ⊤ := ENNReal.pow_ne_top (by simp)
    have hle : (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≤ sp false k * Γ false := by
      rw [← hrow k]
      exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right bot_le le_add_self)
    have hc : (charge false k : ℝ≥0∞) = 2⁻¹ ^ k := by
      simp [charge, ENNReal.inv_pow]
    rw [hc, ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl hkt),
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    calc 2⁻¹ * (Γ false)⁻¹ * 2⁻¹ ^ k = 2⁻¹ ^ (k + 1) * (Γ false)⁻¹ := by ring
      _ ≤ sp false k * Γ false * (Γ false)⁻¹ := mul_le_mul' hle le_rfl
      _ = sp false k := by rw [mul_assoc, ENNReal.mul_inv_cancel hS0 hSt, mul_one]
  refine hRF false (top_le_iff.mp ?_)
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (2 * Γ false)⁻¹ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero
          (ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hSt))).symm
    _ ≤ ∑' k, sp false k / (charge false k : ℝ≥0∞) := ENNReal.tsum_le_tsum hge

/-- **The exact read-off prices the law**: the least fixed point at the exact read-off of the law is
positive and finite at both rules, the chart at the exact read-off is the law, and the exact
read-off has not the positive rule floor. Here the skeleton is `S → a_k⟨T⟩`, `T → b_k`, the charge
`2^{−k}` on `S` and `1` on `T`, and the law has the row `2^{−(k+1)}` at both rules. -/
theorem chart_chartInv_law :
    (∀ R, 0 < twoLevels.chargedLfp charge (twoLevels.chartInv charge law) R ∧
      twoLevels.chargedLfp charge (twoLevels.chartInv charge law) R ≠ ⊤) ∧
      twoLevels.chart charge (twoLevels.chartInv charge law) = law.rows ∧
      ¬ twoLevels.HasPositiveRuleFloor charge (twoLevels.chartInv charge law) := by
  have hQ := law_mem_lawsOfFiniteExpectedCharge.2
  have hx := isSolvedCharge_chartInv isPositiveCharge_charge hQ
  have hfix := chargedPhiAtShares_chargedLfp (G := twoLevels) charge (twoLevels.chartInv charge law)
  have key : ∀ (y z : Bool → ℝ≥0∞) (R : Bool), (R = false → y true = z true) →
      twoLevels.chargedPhiAtShares charge (twoLevels.chartInv charge law) y R =
        twoLevels.chargedPhiAtShares charge (twoLevels.chartInv charge law) z R := by
    intro y z R h
    have hp : ∀ p, twoLevels.prodCharge charge y (R := R) p =
        twoLevels.prodCharge charge z (R := R) p := by
      intro p
      cases R
      · rw [prodCharge_false, prodCharge_false, h rfl]
      · rw [prodCharge_true, prodCharge_true]
    rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
    simp only [hp]
  have ht : twoLevels.chargedLfp charge (twoLevels.chartInv charge law) true =
      twoLevels.expectedCharge charge law.rows true := by
    rw [← congrFun hfix true, ← congrFun hx.fixed true]
    exact key _ _ true fun h => by simp at h
  have he : twoLevels.chargedLfp charge (twoLevels.chartInv charge law) =
      twoLevels.expectedCharge charge law.rows := by
    funext R
    rw [← congrFun hfix R, ← congrFun hx.fixed R]
    exact key _ _ R fun _ => ht
  have hc : twoLevels.chart charge (twoLevels.chartInv charge law) = law.rows := by
    rw [chart, he]
    exact pricingOutput_lawFamily isPositiveCharge_charge law
      (expectedCharge_pos isPositiveCharge_charge law) hQ
  exact ⟨fun R => he ▸ ⟨hx.pos R, hx.ne_top R⟩, hc, fun hRF =>
    chart_ne_rows_of_hasPositiveRuleFloor
      (isShareProfile_chartInv isPositiveCharge_charge
        law_mem_lawsOfFiniteExpectedCharge.1 hQ) hRF hc⟩

end RankDecreasingFloorWitness

end CountableSkeleton

end PricedGrammars
