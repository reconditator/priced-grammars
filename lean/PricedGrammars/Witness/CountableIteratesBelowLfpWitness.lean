/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import PricedGrammars.Countable.PricingMap

/-!
# The iterates from zero can stop short of the least fixed point

On countably many rules, without the positive rule floor, the iterates `Φ_sp^n(0)` of the charged
operator need not reach its least fixed point: their supremum can be `0` at a rule where the least
fixed point is at least `1`. The skeleton has the rules `S_0, S_1, …` and `R`, each with
productions numbered `j ≥ 0`. Every production of `S_0` is terminal and charged `1`; every
production of `S_{k+1}` references `S_k`; the production `j` of `R` references `S_j`; and off `S_0`
the production `j` is charged `4^{−(j+1)}`. The production `j` has the share `2^{−(j+1)}` at every
rule. A row whose references are priced at `0` from some production on has a divergent rule series
and is priced at `0`, so `S_k` waits `k` steps for a positive value, and `R` waits for all of them.

## Main definitions

* `CountableSkeleton.IteratesBelowLfpWitness.tower` — the skeleton, on the rules `Option ℕ`.
* `CountableSkeleton.IteratesBelowLfpWitness.towerShares`,
  `CountableSkeleton.IteratesBelowLfpWitness.towerCharge` — the profile and the charge.

## Main results

* `CountableSkeleton.IteratesBelowLfpWitness.iterate_zero_none` — `Φ_sp^n(0)(R) = 0` at every `n`.
* `CountableSkeleton.IteratesBelowLfpWitness.one_le_chargedLfp` — the least fixed point is at least
  `1` at every rule.
* `CountableSkeleton.IteratesBelowLfpWitness.iSup_iterate_zero_ne_chargedLfp` — the skeleton is
  productive, the shares a profile, the charge positive, and the supremum of the iterates is not
  the least fixed point.

## Modeling decisions

* The rule `some k` is `S_k` and `none` is `R`. The charge has values in `ℝ≥0`, the shares in
  `[0, ∞]`; the iterates are those of `CountableSkeleton.chargedPhiAtShares` in `[0, ∞]^V`.

## Scope

* The positive rule floor fails here
  (`CountableSkeleton.IteratesBelowLfpWitness.not_hasPositiveRuleFloor`), as it must: under it
  the supremum of the iterates is the least fixed point
  (`CountableSkeleton.chargedLfp_eq_iSup_iterate`).
* How many further steps, indexed past the natural numbers, reach the least fixed point is not
  treated here.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace IteratesBelowLfpWitness

/-- **The tower**: `S_0 → a_j`, `S_{k+1} → ⟨S_k⟩_j`, `R → ⟨S_j⟩`, `j ≥ 0`; the rule `none` is `R`,
the rule `some k` is `S_k`. -/
abbrev tower : CountableSkeleton (Option ℕ) where
  Production _ := ℕ
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult
    | none, j => Finsupp.single (some j) 1
    | some 0, _ => 0
    | some (k + 1), _ => Finsupp.single (some k) 1

/-- **The profile**: share `2^{−(j+1)}` on the production `j` of every rule. -/
def towerShares : ∀ v, tower.Production v → ℝ≥0∞ := fun _ (j : ℕ) => 2⁻¹ ^ (j + 1)

/-- **The charge**: `1` at `S_0`, `4^{−(j+1)}` on the production `j` elsewhere. -/
def towerCharge : ∀ v, tower.Production v → ℝ≥0
  | some 0, _ => 1
  | none, (j : ℕ) => 4⁻¹ ^ (j + 1)
  | some (_ + 1), (j : ℕ) => 4⁻¹ ^ (j + 1)

private theorem tsum_half : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The shares `towerShares` are a profile of the tower. -/
theorem isShareProfile_towerShares : tower.IsShareProfile towerShares :=
  ⟨fun _ _ => ⟨ENNReal.pow_pos (by norm_num) _, ENNReal.pow_ne_top (by simp)⟩, fun _ => tsum_half⟩

/-- The charge `towerCharge` of the tower is positive. -/
theorem isPositiveCharge_towerCharge : tower.IsPositiveCharge towerCharge := by
  rintro (_ | _ | k) j
  · exact pow_pos (by norm_num) _
  · exact one_pos
  · exact pow_pos (by norm_num) _

/-- The tower is productive. -/
theorem productive_tower : tower.Productive := by
  have h : ∀ k : ℕ, tower.IsProductive (some k) := fun k => by
    induction k with
    | zero => exact .step (0 : ℕ) fun S hS => absurd hS (by simp)
    | succ k ih =>
      refine .step (0 : ℕ) fun S hS => ?_
      obtain rfl : some k = S := by
        by_contra hne
        simp [hne] at hS
      exact ih
  rintro (_ | k)
  · refine .step (0 : ℕ) fun S hS => ?_
    obtain rfl : some 0 = S := by
      by_contra hne
      simp [hne] at hS
    exact h 0
  · exact h k

/-- The charged operator at `R`. Here the operator is that of `towerCharge` and `towerShares`. -/
theorem chargedPhiAtShares_none (x : Option ℕ → ℝ≥0∞) :
    tower.chargedPhiAtShares towerCharge towerShares x none =
      (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (j + 1) + x (some j)))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine tsum_congr fun j => ?_
  rw [prodCharge_eq_tsum, tsum_eq_single (some j) fun S hS => by simp [Ne.symm hS]]
  simp [towerShares, towerCharge, ENNReal.inv_pow]

/-- The charged operator at `S_{k+1}`. Here the operator is that of `towerCharge` and `towerShares`.
-/
theorem chargedPhiAtShares_succ (x : Option ℕ → ℝ≥0∞) (k : ℕ) :
    tower.chargedPhiAtShares towerCharge towerShares x (some (k + 1)) =
      (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (j + 1) + x (some k)))⁻¹ := by
  rw [chargedPhiAtShares_apply]
  congr 1
  refine tsum_congr fun j => ?_
  rw [prodCharge_eq_tsum, tsum_eq_single (some k) fun S hS => by simp [Ne.symm hS]]
  simp [towerShares, towerCharge, ENNReal.inv_pow]

/-- The charged operator at `S_0` is `1`. Here the operator is that of `towerCharge` and
`towerShares`. -/
theorem chargedPhiAtShares_zero (x : Option ℕ → ℝ≥0∞) :
    tower.chargedPhiAtShares towerCharge towerShares x (some 0) = 1 := by
  rw [chargedPhiAtShares_apply, ENNReal.inv_eq_one]
  refine Eq.trans (tsum_congr fun j => ?_) tsum_half
  rw [prodCharge_eq_tsum]
  simp [towerShares, towerCharge]

/-- A row whose references are priced at `0` from the production `n` on has a divergent series. -/
theorem tsum_eq_top {y : ℕ → ℝ≥0∞} {n : ℕ} (hy : ∀ j, n ≤ j → y j = 0) :
    ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (j + 1) + y j) = ⊤ := by
  refine top_le_iff.mp ?_
  have hterm : ∀ j : ℕ, 1 ≤ (2⁻¹ : ℝ≥0∞) ^ (j + n + 1) /
      ((4 : ℝ≥0∞)⁻¹ ^ (j + n + 1) + y (j + n)) := fun j => by
    rw [hy (j + n) (by omega), add_zero,
      ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact pow_le_pow_left₀ (by simp) (ENNReal.inv_le_inv.mpr (by norm_num)) _
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + n + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (j + n + 1) + y (j + n)) :=
        ENNReal.tsum_le_tsum hterm
    _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (j + 1) + y j) :=
        ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n)
          (fun j => (2⁻¹ : ℝ≥0∞) ^ (j + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (j + 1) + y j))

/-- A row whose references are priced at `1` or more is priced at `1` or more. -/
theorem one_le_inv_tsum {y : ℕ → ℝ≥0∞} (hy : ∀ j, 1 ≤ y j) :
    1 ≤ (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (j + 1) + y j))⁻¹ := by
  rw [ENNReal.one_le_inv]
  calc ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) / ((4 : ℝ≥0∞)⁻¹ ^ (j + 1) + y j)
      ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) := ENNReal.tsum_le_tsum fun j =>
        (ENNReal.div_le_div_left ((hy j).trans le_add_self) _).trans_eq (div_one _)
    _ = 1 := tsum_half

/-- **The rule `S_k` waits**: its iterate from zero is `0` up to the step `k`. Here the operator is
that of `towerCharge` and `towerShares`. -/
theorem iterate_zero_some (n : ℕ) : ∀ k, n ≤ k →
    (⇑(tower.chargedPhiAtShares towerCharge towerShares))^[n] 0 (some k) = 0 := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rintro (_ | k) hk
    · omega
    · rw [Function.iterate_succ_apply', chargedPhiAtShares_succ, ENNReal.inv_eq_zero]
      exact tsum_eq_top (n := 0) fun _ _ => ih k (by omega)

/-- **The iterates from zero are `0` at `R`**, at every step. Here the operator is that of
`towerCharge` and `towerShares`. -/
theorem iterate_zero_none (n : ℕ) :
    (⇑(tower.chargedPhiAtShares towerCharge towerShares))^[n] 0 none = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Function.iterate_succ_apply', chargedPhiAtShares_none, ENNReal.inv_eq_zero]
    exact tsum_eq_top (n := n) fun j hj => iterate_zero_some n j hj

/-- **The least fixed point is at least `1`** at every rule. Here the charge is `towerCharge` and
the profile `towerShares`. -/
theorem one_le_chargedLfp (v : Option ℕ) : 1 ≤ tower.chargedLfp towerCharge towerShares v := by
  have hfix := chargedPhiAtShares_chargedLfp (G := tower) towerCharge towerShares
  have h : ∀ k : ℕ, 1 ≤ tower.chargedLfp towerCharge towerShares (some k) := fun k => by
    induction k with
    | zero => rw [← hfix, chargedPhiAtShares_zero]
    | succ k ih =>
      rw [← hfix, chargedPhiAtShares_succ]
      exact one_le_inv_tsum fun _ => ih
  rcases v with _ | k
  · rw [← hfix, chargedPhiAtShares_none]
    exact one_le_inv_tsum h
  · exact h k

/-- The positive rule floor fails. Here the charge is `towerCharge` and the profile `towerShares`.
-/
theorem not_hasPositiveRuleFloor : ¬ tower.HasPositiveRuleFloor towerCharge towerShares :=
  fun h => (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) <| le_antisymm (by
    have h1 := one_le_chargedLfp none
    rw [chargedLfp_eq_iSup_iterate h, iSup_apply] at h1
    simpa only [iterate_zero_none, iSup_const] using h1) zero_le

/-- **The supremum of the iterates from zero is not the least fixed point**: on the productive
tower, at the profile `towerShares` and the positive charge `towerCharge`, the supremum is `0` at
`R`, where the least fixed point is at least `1`. -/
theorem iSup_iterate_zero_ne_chargedLfp :
    tower.Productive ∧ tower.IsShareProfile towerShares ∧ tower.IsPositiveCharge towerCharge ∧
      (⨆ n : ℕ, (⇑(tower.chargedPhiAtShares towerCharge towerShares))^[n] 0) none = 0 ∧
      1 ≤ tower.chargedLfp towerCharge towerShares none ∧
      ⨆ n : ℕ, (⇑(tower.chargedPhiAtShares towerCharge towerShares))^[n] 0 ≠
        tower.chargedLfp towerCharge towerShares := by
  have h0 : (⨆ n : ℕ, (⇑(tower.chargedPhiAtShares towerCharge towerShares))^[n] 0) none = 0 := by
    rw [iSup_apply]
    simp only [iterate_zero_none, iSup_const]
  refine ⟨productive_tower, isShareProfile_towerShares, isPositiveCharge_towerCharge, h0,
    one_le_chargedLfp none, fun h => ?_⟩
  have h1 := one_le_chargedLfp none
  rw [← h, h0] at h1
  exact absurd h1 (by norm_num)

end IteratesBelowLfpWitness

end CountableSkeleton

end PricedGrammars
