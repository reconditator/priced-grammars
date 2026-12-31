/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.BoundedChargeProfiles
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# A bounded-charge profile whose mean matrix has operator norm above one

The two-rule skeleton `A → ⟨B⟩⟨B⟩ | a`, `B → b` at the unit charge and the share profile
`sp(A → ⟨B⟩⟨B⟩) = 9/10`, `sp(A → a) = 1/10`, `sp(B → b) = 1`. Its least fixed point is
`Γ̄(A) = 5/2`, `Γ̄(B) = 1`; the pricing output takes `A → ⟨B⟩⟨B⟩` with probability `3/4`, so the
mean matrix has row sum `3/2` at `A` and operator norm (largest row sum) above one, while its
`ℓ∞` spectral radius is at most `1 − γ_min/sup Γ̄ = 3/5`. The bound on the rate cannot be read as
a bound on the operator norm.

## Main definitions

* `CountableSkeleton.BoundedChargeProfilesWitness.twoRule` — the skeleton.
* `CountableSkeleton.BoundedChargeProfilesWitness.shares` — the share profile.
* `CountableSkeleton.BoundedChargeProfilesWitness.charge` — the vector `(5/2, 1)`.

## Main results

* `CountableSkeleton.BoundedChargeProfilesWitness.chargedLfp_shares` — the least fixed
  point is `(5/2, 1)`.
* `CountableSkeleton.BoundedChargeProfilesWitness.tsum_meanMatrix_true` — the row sum of the mean
  matrix at `A` is `3/2`.
* `CountableSkeleton.BoundedChargeProfilesWitness.one_lt_linftyNorm_meanMatrix` — the operator
  norm exceeds one.
* `CountableSkeleton.BoundedChargeProfilesWitness.linftySpectralRadius_meanMatrix_le` — the `ℓ∞`
  spectral radius is at most `3/5`.

## Modeling decisions

* **Rules and productions.** The rule `true` is `A`, `false` is `B`; the productions of `A` are
  `true` (`⟨B⟩⟨B⟩`) and `false` (`a`), and `B` has one production.

## Scope

This module is a witness: one hand-built skeleton with two rules; nothing here is a result about
every admissible grammar.

## Tags

witness, countable skeleton, mean matrix, operator norm, spectral radius
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundedChargeProfilesWitness

/-- The productions of the two rules: two at `A` (the rule `true`), one at `B`. -/
abbrev prods : Bool → Type
  | true => Bool
  | false => Unit

/-- **The two-rule skeleton** `A → ⟨B⟩⟨B⟩ | a`, `B → b`: the rule `true` is `A`, with productions
`true` (`⟨B⟩⟨B⟩`, two references to `B`) and `false` (the terminal `a`); the rule `false` is `B`,
with its one terminal production. -/
abbrev twoRule : CountableSkeleton Bool where
  Production := prods
  countable R := by
    cases R
    · exact (inferInstance : Countable Unit)
    · exact (inferInstance : Countable Bool)
  nonempty R := by
    cases R
    · exact (inferInstance : Nonempty Unit)
    · exact (inferInstance : Nonempty Bool)
  mult R := match R with
    | true => fun p : Bool => if p then Finsupp.single false 2 else 0
    | false => fun _ => 0

/-- **The share profile** `sp(A → ⟨B⟩⟨B⟩) = 9/10`, `sp(A → a) = 1/10`, `sp(B → b) = 1`. -/
def shares : ∀ R, twoRule.Production R → ℝ≥0∞
  | true => fun p : Bool => if p then 9 / 10 else 1 / 10
  | false => fun _ => 1

/-- The solved charge `Γ̄(A) = 5/2`, `Γ̄(B) = 1`. -/
def charge : Bool → ℝ≥0∞ := fun R => if R then 5 / 2 else 1

/-- The shares `sp(A → ⟨B⟩⟨B⟩) = 9/10`, `sp(A → a) = 1/10`, `sp(B → b) = 1` are a share profile. -/
theorem isShareProfile_shares : twoRule.IsShareProfile shares := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · cases R
    · simp [shares]
    · change Bool at p
      cases p <;> simp [shares, ENNReal.div_pos_iff, ENNReal.div_eq_top]
  · cases R
    · change ∑' _ : Unit, (1 : ℝ≥0∞) = 1
      simp
    · change ∑' p : Bool, (if p then (9 / 10 : ℝ≥0∞) else 1 / 10) = 1
      rw [tsum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ENNReal.div_add_div_same, show (1 + 9 : ℝ≥0∞) = 10 by norm_num]
      exact ENNReal.div_self (by norm_num) (by norm_num)

theorem prodCharge_pair (x : Bool → ℝ≥0∞) :
    twoRule.prodCharge twoRule.unitCharge x (show twoRule.Production true from true) =
      1 + 2 * x false := by
  simp [prodCharge, unitCharge]

theorem prodCharge_a (x : Bool → ℝ≥0∞) :
    twoRule.prodCharge twoRule.unitCharge x (show twoRule.Production true from false) = 1 := by
  simp [prodCharge, unitCharge]

theorem prodCharge_b (x : Bool → ℝ≥0∞) (p : twoRule.Production false) :
    twoRule.prodCharge twoRule.unitCharge x p = 1 := by
  simp [prodCharge, unitCharge]

/-- **The vector `(5/2, 1)` is a solved charge** of the share profile `sp(A → ⟨B⟩⟨B⟩) = 9/10`,
`sp(A → a) = 1/10`, `sp(B → b) = 1` at the unit charge. -/
theorem isSolvedCharge_charge : twoRule.IsSolvedCharge twoRule.unitCharge shares charge where
  pos R := by cases R <;> simp [charge]
  ne_top R := by cases R <;> simp [charge, ENNReal.div_eq_top]
  fixed := by
    funext R
    rw [chargedPhiAtShares_apply]
    cases R
    · change (∑' p : Unit, (1 : ℝ≥0∞) /
        twoRule.prodCharge (R := false) twoRule.unitCharge charge p)⁻¹ = 1
      simp [prodCharge_b]
    · change (∑' p : Bool, shares true p /
        twoRule.prodCharge (R := true) twoRule.unitCharge charge p)⁻¹ = 5 / 2
      rw [tsum_bool]
      rw [show twoRule.prodCharge twoRule.unitCharge charge (show twoRule.Production true from
          false) = 1 from prodCharge_a charge,
        show twoRule.prodCharge twoRule.unitCharge charge (show twoRule.Production true from
          true) = 1 + 2 * 1 from prodCharge_pair charge]
      simp only [shares, Bool.false_eq_true, ↓reduceIte]
      rw [← inv_inv (5 / 2 : ℝ≥0∞)]
      congr 1
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_div, ENNReal.toReal_inv,
        ENNReal.toReal_add (by finiteness : (1 : ℝ≥0∞) ≠ ⊤) (by finiteness : (2 * 1 : ℝ≥0∞) ≠ ⊤),
        ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one]
      norm_num

/-- **The least fixed point is `Γ̄(A) = 5/2`, `Γ̄(B) = 1`.** Here the charge is the unit charge and
the share profile has `sp(A → ⟨B⟩⟨B⟩) = 9/10`. -/
theorem chargedLfp_shares :
    twoRule.chargedLfp twoRule.unitCharge shares = charge :=
  (eq_chargedLfp_of_hasChargeFloor hasChargeFloor_unitCharge
    (fun R => (isShareProfile_shares.2 R).le) isSolvedCharge_charge).symm

/-- **The row sum of the mean matrix at `A` is `3/2`**: the pricing output takes `A → ⟨B⟩⟨B⟩` with
probability `3/4`, and that production has two references. Here the charge is the unit charge and
the share profile has `sp(A → ⟨B⟩⟨B⟩) = 9/10`. -/
theorem tsum_meanMatrix_true :
    ∑' S, twoRule.meanMatrix (twoRule.pricingOutput twoRule.unitCharge shares
      (twoRule.chargedLfp twoRule.unitCharge shares)) true S = 3 / 2 := by
  rw [chargedLfp_shares]
  simp only [meanMatrix_apply, pricingOutput_apply]
  rw [tsum_bool, tsum_bool, tsum_bool]
  rw [show twoRule.prodCharge twoRule.unitCharge charge (show twoRule.Production true from
      true) = 1 + 2 * 1 from prodCharge_pair charge]
  simp only [Bool.false_eq_true, ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply,
    CharP.cast_eq_zero, mul_zero, mul_one, Finsupp.single_eq_same, Nat.cast_ofNat, zero_add, ne_eq,
    Bool.true_eq_false, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, shares, charge]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp [ENNReal.div_eq_top])]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (by finiteness : (1 : ℝ≥0∞) ≠ ⊤) (by finiteness : (2 : ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_one]
  norm_num

/-- **The operator norm of the mean matrix exceeds one**: its largest row sum is above `1`. Here the
charge is the unit charge and the share profile has `sp(A → ⟨B⟩⟨B⟩) = 9/10`. -/
theorem one_lt_linftyNorm_meanMatrix :
    1 < (twoRule.meanMatrix (twoRule.pricingOutput twoRule.unitCharge shares
      (twoRule.chargedLfp twoRule.unitCharge shares))).linftyNorm := by
  refine lt_of_lt_of_le ?_ (NonnegKernel.tsum_le_linftyNorm _ true)
  rw [tsum_meanMatrix_true, ENNReal.lt_div_iff_mul_lt (by norm_num) (by norm_num), one_mul]
  norm_num

/-- The supremum of the least fixed point over the rules is `5/2`. Here the charge is the unit
charge and the share profile has `sp(A → ⟨B⟩⟨B⟩) = 9/10`. -/
theorem iSup_chargedLfp_shares :
    ⨆ R, twoRule.chargedLfp twoRule.unitCharge shares R = 5 / 2 := by
  rw [chargedLfp_shares, iSup_bool_eq]
  simp only [charge, ↓reduceIte, Bool.false_eq_true]
  refine sup_eq_left.mpr ?_
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), one_mul]
  norm_num

/-- **The profile is of bounded charge.** Here the charge is the unit charge and the share profile
has `sp(A → ⟨B⟩⟨B⟩) = 9/10`. -/
theorem shares_mem_boundedChargeProfiles :
    shares ∈ twoRule.boundedChargeProfiles twoRule.unitCharge :=
  ⟨isShareProfile_shares, by
    rw [iSup_chargedLfp_shares]
    exact ENNReal.div_lt_top (by norm_num) (by norm_num)⟩

/-- The least charge of the unit charge is `1` on the two-rule skeleton `twoRule`. -/
theorem leastCharge_unitCharge : twoRule.leastCharge twoRule.unitCharge = 1 :=
  le_antisymm ((leastCharge_le _ false ()).trans_eq ENNReal.coe_one)
    (le_iInf fun _ => le_iInf fun _ => ENNReal.coe_one.ge)

/-- **The `ℓ∞` spectral radius of the mean matrix is at most `3/5`**, below one, while its operator
norm exceeds one (`one_lt_linftyNorm_meanMatrix`). Here the charge is the unit charge and the share
profile has `sp(A → ⟨B⟩⟨B⟩) = 9/10`. -/
theorem linftySpectralRadius_meanMatrix_le :
    (twoRule.meanMatrix (twoRule.pricingOutput twoRule.unitCharge shares
      (twoRule.chargedLfp twoRule.unitCharge shares))).linftySpectralRadius ≤ 3 / 5 := by
  refine (linftySpectralRadius_meanMatrix_le_of_mem_boundedChargeProfiles hasChargeFloor_unitCharge
    shares_mem_boundedChargeProfiles).trans_eq ?_
  rw [iSup_chargedLfp_shares, leastCharge_unitCharge]
  have h52 : (1 : ℝ≥0∞) ≤ 5 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), one_mul]
    norm_num
  have h1 : 1 / (5 / 2 : ℝ≥0∞) ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact h52)
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp [ENNReal.div_eq_top]),
    ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

end BoundedChargeProfilesWitness

end CountableSkeleton

end PricedGrammars

end
