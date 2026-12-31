/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleShareScale
import Mathlib.Algebra.Order.Star.Real

/-!
# Witness: a charge floor without a ceiling can leave no read-off at any share scale

The skeleton has one rule: `S → ⟨S⟩` as production `0` and `S → a_p` as production `p ≥ 1`. The law
gives production `p` the probability `2^{-(p+1)}`, so the pass has probability `1/2` and the mean
matrix is `(1/2)`. The charge is `4^p`, at least one everywhere. The charge per node is
`∑ 2^{-(p+1)} 4^p = ∞`, so the expected charge discounted at any finite share scale is infinite, and
the read-off at that scale is zero at every production.

## Main definitions

* `CountableSkeleton.UnboundedChargeReadOffWitness.skeleton`: the one-rule skeleton.
* `CountableSkeleton.UnboundedChargeReadOffWitness.law`: the law `2^{-(p+1)}`.
* `CountableSkeleton.UnboundedChargeReadOffWitness.charge`: the charge `4^p`.

## Main results

* `CountableSkeleton.UnboundedChargeReadOffWitness.shareScaleReadOff_eq_zero`: the floor, the mean
  matrix, the infinite discounted charge and the zero read-off.

## Modeling decisions

* **The quotient by an infinite charge is zero** in the extended nonnegative reals, so the read-off
  is the zero row, which is a share vector at no positive share scale.

## Scope

One skeleton, one law and one charge. At charges between a floor and a ceiling, with finitely many
productions at every rule, the discounted expected charge is finite at every finite share scale
above the global rate (`CountableSkeleton.discountedExpectedCharge_ne_top_iff`).

## Tags

share scale, read-off, charge floor, charge ceiling, discounted expected charge, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace UnboundedChargeReadOffWitness

/-- **The one-rule skeleton**: production `0` is `S → ⟨S⟩`, and every other production is a
terminal. -/
abbrev skeleton : CountableSkeleton Unit where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ p := if p = 0 then Finsupp.single () 1 else 0

/-- **The law** with probability `2^{-(p+1)}` at production `p`. -/
def law : skeleton.ProperLaw where
  productionLaw _ := ⟨fun p => 2⁻¹ ^ (p + 1), ENNReal.summable.hasSum_iff.mpr (by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)⟩

/-- **The charge** `4^p` at production `p`. -/
def charge : ∀ R, skeleton.Production R → ℝ≥0 := fun _ p => 4 ^ p

/-- The rows of the law on the one-rule skeleton are `2^{−(p+1)}` at production `p`. -/
theorem law_rows (R : Unit) (p : ℕ) : law.rows R p = 2⁻¹ ^ (p + 1) := rfl

/-- The law `2^{−(p+1)}` at the production `p` of the one-rule skeleton is strictly positive. -/
theorem isPositiveLaw_law : IsPositiveLaw law := fun _ p => by
  change (0 : ℝ≥0∞) < 2⁻¹ ^ (p + 1)
  exact ENNReal.pow_pos (by simp) _

/-- The one-rule skeleton is productive. -/
theorem productive : skeleton.Productive := fun R =>
  .step (R := R) (1 : ℕ) fun S hS => by simp at hS

/-- **The mean matrix is `1/2`** under the law with probability `2^{−(p+1)}` at production `p` on
the one-rule skeleton. -/
theorem meanMatrix_law (R S : Unit) : skeleton.meanMatrix law.rows R S = 2⁻¹ := by
  rw [meanMatrix_apply, tsum_eq_single (0 : ℕ) fun p hp => by simp [hp], law_rows]
  simp

/-- **The charge per node is infinite** under the law `2^{−(p+1)}` and the charge `4^p` at the
production `p` of the one-rule skeleton. -/
theorem chargePerNode_law (R : Unit) : skeleton.chargePerNode charge law.rows R = ⊤ := by
  rw [chargePerNode_apply, eq_top_iff,
    ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := (2⁻¹ : ℝ≥0∞)) (by simp)]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have h2 : (2⁻¹ : ℝ≥0∞) * 4 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h1 : law.rows R p * (charge R p : ℝ≥0∞) = 2 ^ p * 2⁻¹ := by
    rw [law_rows, pow_succ, mul_right_comm]
    congr 1
    rw [show (charge R p : ℝ≥0∞) = 4 ^ p by simp [charge], ← mul_pow, h2]
  rw [h1]
  exact le_mul_of_one_le_left zero_le (one_le_pow₀ one_le_two)

/-- **The discounted expected charge is infinite at every finite share scale** under the law
`2^{−(p+1)}` and the charge `4^p` at the production `p` of the one-rule skeleton. -/
theorem discountedExpectedCharge_law {s : ℝ≥0∞} (hs : s ≠ ⊤) (R : Unit) :
    skeleton.discountedExpectedCharge charge law.rows s R = ⊤ := by
  rw [discountedExpectedCharge, eq_top_iff]
  rw [NonnegKernel.potential_eq]
  refine le_trans ?_ (le_add_right (le_refl ((s⁻¹ • skeleton.chargePerNode charge law.rows) R)))
  rw [Pi.smul_apply, chargePerNode_law, smul_eq_mul, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hs)]

/-- **A charge floor alone gives no read-off at any share scale.** The one-rule skeleton is
productive, the law `2^{−(p+1)}` is strictly positive with mean matrix `(1/2)`, and the charge `4^p`
is at least one at every production `p` and unbounded; at every finite share scale the discounted
expected charge is infinite, and the read-off is zero at every production, so its shares do not add
up to one. -/
theorem shareScaleReadOff_eq_zero :
    skeleton.Productive ∧ IsPositiveLaw law ∧ skeleton.HasChargeFloor charge ∧
      ¬ skeleton.IsBoundedCharge charge ∧ skeleton.meanMatrix law.rows () () = 2⁻¹ ∧
      ∀ s : ℝ≥0∞, s ≠ ⊤ →
        skeleton.discountedExpectedCharge charge law.rows s () = ⊤ ∧
          skeleton.shareScaleReadOff charge s law = 0 := by
  refine ⟨productive, isPositiveLaw_law, ?_, ?_, meanMatrix_law _ _, fun s hs =>
    ⟨discountedExpectedCharge_law hs (), ?_⟩⟩
  · exact ⟨1, one_pos, fun _ p => one_le_pow₀ (by norm_num)⟩
  · rintro ⟨C, hC⟩
    obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ≥0) < 4 by norm_num)
    exact not_le.2 hp (hC () p)
  · have hy : skeleton.discountedExpectedCharge charge law.rows s = fun _ => ⊤ :=
      funext fun R => discountedExpectedCharge_law hs R
    funext R p
    rw [shareScaleReadOff, hy, lawFamily_apply]
    simp

end UnboundedChargeReadOffWitness

end CountableSkeleton

end PricedGrammars
