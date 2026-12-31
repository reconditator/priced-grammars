/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem

/-!
# Without (RF) the charged operator is not continuous along increasing sequences

One rule `R` with productions `⟨S_k⟩`, `k ≥ 1`, at shares `2^{−k}` and charges `4^{−k}`, and
rules `S_k → a` (share `1`, charge `1`). The vectors equal to `1` on `S_1, …, S_n` and `0`
elsewhere increase with `n`; the charged operator at `R` is `0` at each of them (the rule series at
`R` diverges through the references priced at `0`), and positive at their supremum, the vector equal
to `1` on every `S_k`.

## Main definitions

* `CountableSkeleton.ChargedOperatorContinuityWitness.fanOut` — the skeleton on `Option ℕ`: `none`
  is `R`, `some k` is `S_{k+1}`.
* `CountableSkeleton.ChargedOperatorContinuityWitness.fanShares`,
  `CountableSkeleton.ChargedOperatorContinuityWitness.fanCharge` — the profile and the charge.
* `CountableSkeleton.ChargedOperatorContinuityWitness.firstOnes` — `1` on `S_1, …, S_n`, `0`
  elsewhere.

## Main results

* `CountableSkeleton.ChargedOperatorContinuityWitness.isShareProfile_fanShares` — a share profile.
* `CountableSkeleton.ChargedOperatorContinuityWitness.monotone_firstOnes` — the vectors increase.
* `CountableSkeleton.ChargedOperatorContinuityWitness.chargedPhiAtShares_firstOnes` — the charged
  operator is `0` at `R` at each of them.
* `CountableSkeleton.ChargedOperatorContinuityWitness.chargedPhiAtShares_iSup_firstOnes_pos` — it is
  positive at `R` at their supremum.
* `CountableSkeleton.ChargedOperatorContinuityWitness.chargedPhiAtShares_iSup_ne` — so the charged
  operator does not commute with this increasing supremum.

## Modeling decisions

* The rule `S_k` carries one terminal production, so that every rule has a production; it plays no
  part at `R` beyond its value.

## Scope

This module is a witness: one hand-built skeleton with infinitely many rules; nothing here is a
result about every admissible grammar. It shows that continuity from below of the charged operator
fails without (RF) on infinitely many rules; it says nothing about whether the least fixed point
is the limit of the iterates from `0` here.

## Tags

witness, countable skeleton, charged operator, continuity, rule floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ChargedOperatorContinuityWitness

/-- The productions of the fan-out skeleton: `ℕ` at `R` (`none`), one production at each `S_k`. -/
abbrev fanProduction : Option ℕ → Type
  | none => ℕ
  | some _ => Unit

/-- **The fan-out skeleton**: `R → ⟨S_1⟩ | ⟨S_2⟩ | …` and `S_k → a`; the rule `none` is `R`, the
rule `some k` is `S_{k+1}`, production `k` of `R` references `S_{k+1}` once. -/
abbrev fanOut : CountableSkeleton (Option ℕ) where
  Production := fanProduction
  countable v := by cases v <;> exact inferInstanceAs (Countable _)
  nonempty v := by cases v <;> exact inferInstanceAs (Nonempty _)
  mult
    | none, k => Finsupp.single (some k) 1
    | some _, _ => 0

/-- **The profile**: share `2^{−(k+1)}` on `⟨S_{k+1}⟩`, share `1` on `S_k → a`. -/
def fanShares : ∀ v, fanProduction v → ℝ≥0∞
  | none, k => 2⁻¹ ^ (k + 1)
  | some _, _ => 1

/-- **The charge**: `4^{−(k+1)}` on `⟨S_{k+1}⟩`, `1` on `S_k → a`. -/
def fanCharge : ∀ v, fanProduction v → ℝ≥0
  | none, k => 4⁻¹ ^ (k + 1)
  | some _, _ => 1

/-- **The vectors** `1` on `S_1, …, S_n` and `0` elsewhere. -/
def firstOnes (n : ℕ) : Option ℕ → ℝ≥0∞ := fun v => Option.elim v 0 fun k => if k < n then 1 else 0

/-- The profile sums to one at every rule. -/
theorem isShareProfile_fanShares : fanOut.IsShareProfile fanShares := by
  refine ⟨fun v p => ?_, fun v => ?_⟩
  · cases v
    · exact ⟨ENNReal.pow_pos (by norm_num) _, ENNReal.pow_ne_top (by simp)⟩
    · exact ⟨by simp [fanShares], by simp [fanShares]⟩
  · cases v
    · change ∑' k : ℕ, fanShares none k = 1
      simp only [fanShares]
      simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
        inv_inv]
      exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    · change ∑' p : Unit, fanShares (some _) p = 1
      simp [fanShares]

/-- The charge is positive. -/
theorem isPositiveCharge_fanCharge : fanOut.IsPositiveCharge fanCharge := by
  intro v p
  cases v
  · exact pow_pos (by norm_num) _
  · simp [fanCharge]

/-- **The vectors increase.** -/
theorem monotone_firstOnes : Monotone firstOnes := by
  intro n m hnm v
  cases v with
  | none => exact le_rfl
  | some k =>
    simp only [firstOnes, Option.elim]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega

/-- The charged operator at `R`. -/
theorem chargedPhiAtShares_none (x : Option ℕ → ℝ≥0∞) :
    fanOut.chargedPhiAtShares fanCharge fanShares x none =
      (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (k + 1) + x (some k)))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine tsum_congr fun k => ?_
  rw [prodCharge_eq_tsum, tsum_eq_single (some k) fun S hS => by simp [Ne.symm hS]]
  simp [fanShares, fanCharge, ENNReal.inv_pow]

/-- **The charged operator is `0` at `R` at each vector**: the references priced at `0` make the
rule series diverge. -/
theorem chargedPhiAtShares_firstOnes (n : ℕ) :
    fanOut.chargedPhiAtShares fanCharge fanShares (firstOnes n) none = 0 := by
  rw [chargedPhiAtShares_none, ENNReal.inv_eq_zero]
  refine top_le_iff.mp ?_
  have hterm : ∀ k : ℕ, 1 ≤ (2⁻¹ : ℝ≥0∞) ^ (k + n + 1) /
      ((4 : ℝ≥0∞)⁻¹ ^ (k + n + 1) + firstOnes n (some (k + n))) := fun k => by
    simp only [firstOnes, Option.elim, show ¬ (k + n < n) by omega, if_false, add_zero]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact pow_le_pow_left₀ (by simp) (ENNReal.inv_le_inv.mpr (by norm_num)) _
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + n + 1) /
        ((4 : ℝ≥0∞)⁻¹ ^ (k + n + 1) + firstOnes n (some (k + n))) := ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (k + 1) + firstOnes n (some k)) :=
        ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
          (fun k => (2⁻¹ : ℝ≥0∞) ^ (k + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (k + 1) + firstOnes n (some k)))

/-- **The supremum of the vectors** is `1` on every `S_k` and `0` at `R`. -/
theorem iSup_firstOnes : ⨆ n, firstOnes n = fun v => Option.elim v 0 fun _ => 1 := by
  funext v
  rw [iSup_apply]
  cases v with
  | none => simp [firstOnes]
  | some k =>
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · simp only [firstOnes, Option.elim]
      split_ifs <;> simp
    · refine le_trans ?_ (le_iSup _ (k + 1))
      simp [firstOnes]

/-- **The charged operator is positive at `R` at the supremum.** -/
theorem chargedPhiAtShares_iSup_firstOnes_pos :
    0 < fanOut.chargedPhiAtShares fanCharge fanShares (⨆ n, firstOnes n) none := by
  rw [chargedPhiAtShares_none, ENNReal.inv_pos, iSup_firstOnes]
  refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) ?_ (ENNReal.tsum_le_tsum fun k => ?_)
  · rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (by simp [ENNReal.one_sub_inv_two])
  · simp only [Option.elim]
    calc (2⁻¹ : ℝ≥0∞) ^ (k + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (k + 1) + 1) ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) / 1 :=
          ENNReal.div_le_div_left le_add_self _
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
          rw [div_one, pow_succ]
          exact mul_le_of_le_one_right' (by norm_num)

/-- **Continuity from below fails**: the charged operator at `R` at the supremum of the increasing
vectors is not the supremum of its values. -/
theorem chargedPhiAtShares_iSup_ne :
    fanOut.chargedPhiAtShares fanCharge fanShares (⨆ n, firstOnes n) none ≠
      ⨆ n, fanOut.chargedPhiAtShares fanCharge fanShares (firstOnes n) none := by
  simp only [chargedPhiAtShares_firstOnes, iSup_const]
  exact chargedPhiAtShares_iSup_firstOnes_pos.ne'

end ChargedOperatorContinuityWitness

end CountableSkeleton

end PricedGrammars
