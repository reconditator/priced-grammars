/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LeastFixedPoint
public import PricedGrammars.Witness.CountableFixedPointUniquenessWitness
import PricedGrammars.Countable.FiniteRuleFamily
import PricedGrammars.Countable.SolvedChargeComparison

/-!
# One solved charge, and the least fixed point is not it

**Many loops** `R → ⟨R⟩_k` (`k ≥ 0`), with charge `2^{−k}` and share `2^{−k}` on the `k`-th
loop: one rule, a positive charge, unnormalised shares of share scale `2`, not productive, with
no positive rule floor. Each loop contributes `1` to the rule floor's harmonic sum, which
diverges, so the charged operator sends `0` to `0` and the least fixed point is `0`: it is not a
solved charge. Yet there is exactly one solved charge, the positive root of
`Σ_k x/(1 + 2^k x) = 1`; it lies between `1/4` and `1`.

The bracket `Φ^k(∞) ≤ c·Φ^k(0)` outside a finite set holds for every `k` and `c` (there is one
rule). So the bracket test's conclusion "every solved charge is the least fixed point" fails
without "the least fixed point is a solved charge", while its uniqueness half stands
(`PricedGrammars.CountableSkeleton.IsSolvedCharge.eq_of_eventually_iterate_top_le_mul`).

## Main definitions

* `CountableSkeleton.LeastFixedPointNotSolvedWitness.halvingShares` — the share `2^{−k}` of the
  `k`-th loop.

## Main results

* `CountableSkeleton.LeastFixedPointNotSolvedWitness.chargedLfp_eq_zero` — the least fixed
  point is `0`.
* `CountableSkeleton.LeastFixedPointNotSolvedWitness.existsUnique_isSolvedCharge` — exactly one
  solved charge.
* `CountableSkeleton.LeastFixedPointNotSolvedWitness.leastFixedPoint_hypothesis_needed` — every
  hypothesis of the bracket test
  `PricedGrammars.CountableSkeleton.isSolvedCharge_iff_eq_chargedLfp_of_iterate_top_le` but
  "the least fixed point is a solved charge" holds (positive charge, unnormalised shares, the
  bracket at every `k` and `c`), the skeleton is not productive and has no positive rule floor,
  there is exactly one solved charge, and no solved charge is the least fixed point.

## Modeling decisions

* The skeleton and the charge are
  `CountableSkeleton.FixedPointUniquenessWitness.manyLoops` and
  `CountableSkeleton.FixedPointUniquenessWitness.halvingCharge`; the shares here are twice that
  module's share profile, so the share scale is `2`.
* Existence is read between the subsolution `1/4` and the supersolution `1`
  (`PricedGrammars.CountableSkeleton.exists_isSolvedCharge_of_isSubsolution_le`); uniqueness is
  the comparison on finitely many rules
  (`PricedGrammars.CountableSkeleton.IsSolvedCharge.le_of_finite_of_isUnnormalizedShares`).

## Scope

* The solved charge is located in `[1/4, 1]`, not computed.
* A witness on one rule: it says nothing of productive skeletons, where at unnormalised shares under
  the positive rule floor the least fixed point is a solved charge
  (`CountableSkeleton.isSolvedCharge_chargedLfp`).

## Tags

witness, countable skeleton, least fixed point, solved charge, uniqueness, bracket
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter

namespace PricedGrammars

namespace CountableSkeleton

namespace LeastFixedPointNotSolvedWitness

open FixedPointUniquenessWitness

/-- **The shares** `2^{−k}` on the `k`-th loop: equal to the charge, share scale `2`. -/
def halvingShares : ∀ R, manyLoops.Production R → ℝ≥0∞ := fun _ k ↦ 2⁻¹ ^ k

/-- The charge `2^{−k}` read in `[0, ∞]`. -/
theorem coe_halvingCharge (k : ℕ) : (halvingCharge () k : ℝ≥0∞) = 2⁻¹ ^ k := by
  simp [halvingCharge, ENNReal.inv_pow]

/-- The shares `2^{−k}` of many loops are positive and finite. -/
theorem isUnnormalizedShares_halvingShares : manyLoops.IsUnnormalizedShares halvingShares :=
  fun _ _ ↦ ⟨ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _,
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)⟩

/-- The charged operator at the one rule. Here the charge and the share of the `k`-th of the many
loops are `2^{−k}`. -/
theorem chargedPhiAtShares_apply_unit (x : Unit → ℝ≥0∞) (R : Unit) :
    manyLoops.chargedPhiAtShares halvingCharge halvingShares x R =
      (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + x ()))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  simp only [prodCharge_manyLoops, coe_halvingCharge]
  rfl

/-- Each loop contributes `1` to the rule floor's harmonic sum. Here the charge and the share of the
`k`-th of the many loops are `2^{−k}`. -/
theorem halvingShares_div_halvingCharge (k : ℕ) :
    halvingShares () k / (halvingCharge () k : ℝ≥0∞) = 1 := by
  rw [coe_halvingCharge]
  exact ENNReal.div_self (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))

/-- There is no positive rule floor. Here the charge and the share of the `k`-th of the many loops
are `2^{−k}`. -/
theorem not_hasPositiveRuleFloor : ¬ manyLoops.HasPositiveRuleFloor halvingCharge halvingShares :=
  fun h ↦ h () (by
    simp only [halvingShares_div_halvingCharge]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero)

/-- The charged operator sends `0` to `0`. Here the charge and the share of the `k`-th of the many
loops are `2^{−k}`. -/
theorem chargedPhiAtShares_zero :
    manyLoops.chargedPhiAtShares halvingCharge halvingShares 0 = 0 := by
  funext R
  cases R
  rw [chargedPhiAtShares_zero_apply]
  simp only [halvingShares_div_halvingCharge, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero,
    ENNReal.inv_top, Pi.zero_apply]

/-- **The least fixed point is `0`.** Here the charge and the share of the `k`-th of the many loops
are `2^{−k}`. -/
theorem chargedLfp_eq_zero : manyLoops.chargedLfp halvingCharge halvingShares = 0 :=
  le_antisymm (chargedLfp_le_of_isSupersolution chargedPhiAtShares_zero.le) bot_le

/-- The least fixed point is not a solved charge. Here the charge and the share of the `k`-th of the
many loops are `2^{−k}`. -/
theorem not_isSolvedCharge_chargedLfp :
    ¬ manyLoops.IsSolvedCharge halvingCharge halvingShares
      (manyLoops.chargedLfp halvingCharge halvingShares) := fun h ↦ by
  have := h.pos ()
  rw [chargedLfp_eq_zero] at this
  exact lt_irrefl _ this

/-- The harmonic sum at `1/4` is at most `4`. Here the charge and the share of the `k`-th of the
many loops are `2^{−k}`. -/
theorem tsum_div_add_quarter_le :
    ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + 4⁻¹) ≤ 4 := by
  have h1 : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + 4⁻¹) ≤ 1 := fun k ↦
    ENNReal.div_le_of_le_mul (le_of_le_of_eq le_self_add (one_mul _).symm)
  have hq : ((2⁻¹ : ℝ≥0∞) ^ 2) * 4 = 1 := by
    rw [← ENNReal.inv_pow, show ((2 : ℝ≥0∞) ^ 2) = 4 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h2 : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 2) / (2⁻¹ ^ (k + 2) + 4⁻¹) ≤ 2⁻¹ ^ k := fun k ↦
    calc (2⁻¹ : ℝ≥0∞) ^ (k + 2) / (2⁻¹ ^ (k + 2) + 4⁻¹) ≤ 2⁻¹ ^ (k + 2) / 4⁻¹ :=
          ENNReal.div_le_div_left le_add_self _
      _ = 2⁻¹ ^ k := by rw [div_eq_mul_inv, inv_inv, pow_add, mul_assoc, hq, mul_one]
  rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
  calc _ ≤ 1 + (1 + ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) := by
        gcongr
        · exact h1 0
        · exact h1 (0 + 1)
        · exact h2 _
    _ = 4 := by
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      norm_num

/-- The constant `1/4` is a subsolution. Here the charge and the share of the `k`-th of the many
loops are `2^{−k}`. -/
theorem isSubsolution_quarter :
    manyLoops.IsSubsolution halvingCharge halvingShares (fun _ ↦ 4⁻¹) := fun R ↦ by
  rw [chargedPhiAtShares_apply_unit]
  exact ENNReal.inv_le_inv.mpr tsum_div_add_quarter_le

/-- The harmonic sum at `1` is at least `1`. Here the charge and the share of the `k`-th of the many
loops are `2^{−k}`. -/
theorem one_le_tsum_div_add_one : 1 ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / (2⁻¹ ^ k + 1) :=
  calc (1 : ℝ≥0∞) = ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * 2⁻¹ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    _ ≤ _ := ENNReal.tsum_le_tsum fun k ↦ by
        rw [← div_eq_mul_inv]
        refine ENNReal.div_le_div_left ?_ _
        calc (2⁻¹ : ℝ≥0∞) ^ k + 1 ≤ 1 + 1 := by
              gcongr
              exact pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two)
          _ = 2 := one_add_one_eq_two

/-- The constant `1` is a supersolution. Here the charge and the share of the `k`-th of the many
loops are `2^{−k}`. -/
theorem isSupersolution_one :
    manyLoops.IsSupersolution halvingCharge halvingShares (fun _ ↦ 1) := fun R ↦ by
  rw [chargedPhiAtShares_apply_unit]
  exact ENNReal.inv_le_one.mpr one_le_tsum_div_add_one

/-- **There is exactly one solved charge**, between `1/4` and `1`
(`PricedGrammars.CountableSkeleton.exists_isSolvedCharge_of_isSubsolution_le`, from
`isSubsolution_quarter` and `isSupersolution_one`). Here the charge and the share of the `k`-th of
the many loops are `2^{−k}`. -/
theorem existsUnique_isSolvedCharge :
    ∃! y, manyLoops.IsSolvedCharge halvingCharge halvingShares y := by
  obtain ⟨x, hx, -, -⟩ := exists_isSolvedCharge_of_isSubsolution_le isSubsolution_quarter
    (fun _ ↦ ENNReal.inv_pos.mpr (by norm_num)) isSupersolution_one
    (fun _ ↦ ENNReal.inv_le_one.mpr (by norm_num)) (fun _ ↦ ENNReal.one_ne_top)
  exact ⟨x, hx, fun y hy ↦ le_antisymm
    (IsSolvedCharge.le_of_finite_of_isUnnormalizedShares isPositiveCharge_halvingCharge
      isUnnormalizedShares_halvingShares hx hy)
    (IsSolvedCharge.le_of_finite_of_isUnnormalizedShares isPositiveCharge_halvingCharge
      isUnnormalizedShares_halvingShares hy hx)⟩

/-- **The least fixed point hypothesis of the bracket test is needed for its conclusion**: on
many loops at charge and shares `2^{−k}`, the charge is positive, the shares are unnormalised
shares, the bracket `Φ^k(∞) ≤ c·Φ^k(0)` holds outside a finite set for every `k` and `c`, the
skeleton is not productive and has no positive rule floor, the least fixed point is not a
solved charge, there is exactly one solved charge, and no solved charge is the least fixed
point. -/
theorem leastFixedPoint_hypothesis_needed :
    manyLoops.IsPositiveCharge halvingCharge ∧ manyLoops.IsUnnormalizedShares halvingShares ∧
      (∀ (k : ℕ) (c : ℝ≥0∞), ∀ᶠ R in cofinite,
        (⇑(manyLoops.chargedPhiAtShares halvingCharge halvingShares))^[k] ⊤ R ≤
          c * (⇑(manyLoops.chargedPhiAtShares halvingCharge halvingShares))^[k] 0 R) ∧
      ¬ manyLoops.IsProductive () ∧
      ¬ manyLoops.HasPositiveRuleFloor halvingCharge halvingShares ∧
      ¬ manyLoops.IsSolvedCharge halvingCharge halvingShares
        (manyLoops.chargedLfp halvingCharge halvingShares) ∧
      (∃! y, manyLoops.IsSolvedCharge halvingCharge halvingShares y) ∧
      ∀ y, manyLoops.IsSolvedCharge halvingCharge halvingShares y →
        y ≠ manyLoops.chargedLfp halvingCharge halvingShares :=
  ⟨isPositiveCharge_halvingCharge, isUnnormalizedShares_halvingShares,
    fun _ _ ↦ Filter.eventually_cofinite.mpr (Set.toFinite _), not_isProductive_manyLoops,
    not_hasPositiveRuleFloor, not_isSolvedCharge_chargedLfp, existsUnique_isSolvedCharge,
    fun _ hy h ↦ not_isSolvedCharge_chargedLfp (h ▸ hy)⟩

end LeastFixedPointNotSolvedWitness

end CountableSkeleton

end PricedGrammars
