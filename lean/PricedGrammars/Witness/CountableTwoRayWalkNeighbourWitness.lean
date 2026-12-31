/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.TabooSeries
public import PricedGrammars.Countable.CoreRuleSetProfile
public import PricedGrammars.Witness.CountableTwoRayWalkWitness
import PricedGrammars.Classical.NonnegKernel.TabooAction
import PricedGrammars.Countable.InliningShareScale
import PricedGrammars.Witness.CountableTwoRayWalkCoreWitness

/-!
# The two-ray walk: two core rules of one set, two share scales

On the walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` (`PricedGrammars.CountableSkeleton.TwoRayWalkWitness`)
at the unit charge and the fibre profile `(cp, cm) = (1, 0)` (solved charge `x = 4 + 𝔥⁺`), read at
the core rule set `{R_{−1}, R_0, R_1}`: the core rule's share scale at `R_0` is one (its productions
reference only core rules), while at `R_1` it is strictly below one. The deficit at `R_1` times
`x(R_1)` is the harmonic part of `x` under the killed kernel, and that harmonic part is at least
`6/5` at `R_1`: the vector `g = (3/2)^n − 9·6^{−n}` on `n ≥ 2`, `6/5` at `n = 1`, `0` below, lies
under `x` and is not decreased by the killed kernel (the climb above `R_1` escapes to the right). So
the deficit at `R_1` is positive.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.six_fifths_le_harmonicPart_taboo` — the harmonic part of
  `x` under the kernel killed at `{R_{−1}, R_0, R_1}` is at least `6/5` at `R_1`.
* `CountableSkeleton.TwoRayWalkWitness.coreShareScale_three_neighbour` — at `(cp, cm) = (1, 0)`
  and `{R_{−1}, R_0, R_1}`, the core rule's share scale at `R_1` is below one and at `R_0` is one.

## Modeling decisions

* The deficit is read through `CountableSkeleton.coreShareScaleDeficit_mul_eq_harmonicPart`, whose
  row-mass hypothesis holds because the law finishes (`TwoRayWalkWitness.rowMass_walkLaw`).
* The lower bound is a subharmonic comparison vector, not the exact harmonic part.

## Scope

A witness: one grammar, one profile, one core rule set. Only a strict inequality at `R_1` is
proved; the value of the deficit there is not computed.

## Tags

witness, walk, core rule set, share scale, harmonic part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

/-- The comparison vector: `(3/2)^n − 9·6^{−n}` at `n ≥ 2`, `6/5` at `n = 1`, `0` below. -/
def escapeLowerR (n : ℤ) : ℝ :=
  if 2 ≤ n then (3 / 2) ^ n.toNat - 9 * (1 / 6) ^ n.toNat else if n = 1 then 6 / 5 else 0

/-- The comparison vector with its values on `{R_{−1}, R_0, R_1}` cut. -/
def escapeLowerCutR (n : ℤ) : ℝ :=
  if 2 ≤ n then (3 / 2) ^ n.toNat - 9 * (1 / 6) ^ n.toNat else 0

theorem escape_pow_nonneg (k : ℕ) : 0 ≤ (3 / 2 : ℝ) ^ (k + 2) - 9 * (1 / 6) ^ (k + 2) := by
  have h1 : (9 / 4 : ℝ) ≤ (3 / 2) ^ (k + 2) := by
    rw [pow_add]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := k)]
  have h2 : (1 / 6 : ℝ) ^ (k + 2) ≤ 1 / 36 := by
    rw [pow_add]; nlinarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num) (n := k),
      pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) k]
  linarith

theorem escapeLowerR_nonneg (n : ℤ) : 0 ≤ escapeLowerR n := by
  unfold escapeLowerR
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
    rw [show ((k : ℤ) + 2).toNat = k + 2 by omega]
    exact escape_pow_nonneg k
  · norm_num
  · exact le_rfl

theorem escapeLowerCutR_nonneg (n : ℤ) : 0 ≤ escapeLowerCutR n := by
  unfold escapeLowerCutR
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
    rw [show ((k : ℤ) + 2).toNat = k + 2 by omega]
    exact escape_pow_nonneg k
  · exact le_rfl

/-- The comparison vector is not decreased by the walk with `{R_{−1}, R_0, R_1}` cut. -/
theorem escapeLowerR_le (n : ℤ) :
    escapeLowerR n ≤ upR n * escapeLowerCutR (n + 1) + downR n * escapeLowerCutR (n - 1) := by
  rcases lt_or_ge n 1 with h | h
  · have h0 : escapeLowerR n = 0 := by
      unfold escapeLowerR; rw [if_neg (by omega), if_neg (by omega)]
    rw [h0]
    exact add_nonneg (mul_nonneg (upR_nonneg n) (escapeLowerCutR_nonneg _))
      (mul_nonneg (downR_nonneg n) (escapeLowerCutR_nonneg _))
  rcases eq_or_lt_of_le h with rfl | h
  · simp only [escapeLowerR, escapeLowerCutR]
    norm_num [upR_of_pos, show Int.toNat 2 = 2 from rfl]
  rcases eq_or_lt_of_le (show (2 : ℤ) ≤ n by omega) with rfl | h2
  · simp only [escapeLowerR, escapeLowerCutR]
    norm_num [upR_of_pos, downR_of_pos, show Int.toNat 2 = 2 from rfl,
      show Int.toNat 3 = 3 from rfl]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 3 := ⟨(n - 3).toNat, by omega⟩
  have e0 : ((k : ℤ) + 3).toNat = k + 3 := by omega
  have e1 : ((k : ℤ) + 3 + 1).toNat = k + 4 := by omega
  have e2 : ((k : ℤ) + 3 - 1).toNat = k + 2 := by omega
  simp only [escapeLowerR, escapeLowerCutR, if_pos (show (2 : ℤ) ≤ (k : ℤ) + 3 by omega),
    if_pos (show (2 : ℤ) ≤ (k : ℤ) + 3 + 1 by omega),
    if_pos (show (2 : ℤ) ≤ (k : ℤ) + 3 - 1 by omega),
    e0, e1, e2, upR_of_pos (show (0 : ℤ) < (k : ℤ) + 3 by omega),
    downR_of_pos (show (0 : ℤ) < (k : ℤ) + 3 by omega)]
  ring_nf
  exact le_rfl

/-- The comparison vector lies under the solved charge `4 + 𝔥⁺` of the two-ray walk. -/
theorem escapeLowerR_le_fibreChargeR (n : ℤ) : escapeLowerR n ≤ fibreChargeR 1 0 n := by
  have hx := fibreChargeR_pos (cp := 1) (cm := 0) zero_le_one le_rfl n
  unfold escapeLowerR
  split_ifs with h h1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 2 := ⟨(n - 2).toNat, by omega⟩
    rw [show ((k : ℤ) + 2).toNat = k + 2 by omega, fibreChargeR, hpR_of_nonneg (by omega),
      show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hb : (6 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have ha : (0 : ℝ) ≤ (3 / 2) ^ (k + 2) := by positivity
    have hc : (0 : ℝ) ≤ (1 / 6) ^ (k + 2) := by positivity
    nlinarith
  · subst h1
    rw [fibreChargeR, hpR_one]
    norm_num
  · exact hx.le

/-- **The harmonic part at `R_1`**: under the mean matrix of the two-ray walk's law killed at
`{R_{−1}, R_0, R_1}`, the harmonic part of `x = 4 + 𝔥⁺` is at least `6/5` at `R_1`. -/
theorem six_fifths_le_harmonicPart_taboo :
    ENNReal.ofReal (6 / 5) ≤
      ((twoRayWalk.meanMatrix walkLaw.rows).taboo {-1, 0, 1}).harmonicPart (fibreCharge 1 0) 1 := by
  set T := (twoRayWalk.meanMatrix walkLaw.rows).taboo {-1, 0, 1}
  set g : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (escapeLowerR n)
  have hcut : ({-1, 0, 1} : Set ℤ)ᶜ.indicator g = fun n => ENNReal.ofReal (escapeLowerCutR n) := by
    funext n
    by_cases hn : n ∈ ({-1, 0, 1} : Set ℤ)
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hn)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      unfold escapeLowerCutR
      rw [if_neg (by omega), ENNReal.ofReal_zero]
    · rw [Set.indicator_of_mem (Set.mem_compl hn)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
      simp only [g, escapeLowerR, escapeLowerCutR]
      congr 1
      split_ifs <;> first | rfl | omega
  have hsub : g ≤ T • g := fun n => by
    rw [NonnegKernel.taboo_smul_eq_smul_indicator_compl, hcut, meanMatrix_walkLaw_smul_apply,
      ← ENNReal.ofReal_mul (upR_nonneg n), ← ENNReal.ofReal_mul (downR_nonneg n),
      ← ENNReal.ofReal_add (mul_nonneg (upR_nonneg n) (escapeLowerCutR_nonneg _))
        (mul_nonneg (downR_nonneg n) (escapeLowerCutR_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (escapeLowerR_le n)
  have hpow : ∀ k : ℕ, g ≤ T ^ k • g := fun k => by
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih =>
      rw [pow_succ, mul_smul]
      exact ih.trans (NonnegKernel.smul_mono_right _ hsub)
  have hgx : g ≤ fibreCharge 1 0 := fun n =>
    ENNReal.ofReal_le_ofReal (escapeLowerR_le_fibreChargeR n)
  rw [NonnegKernel.harmonicPart_apply]
  refine le_iInf fun k => ?_
  calc ENNReal.ofReal (6 / 5) = g 1 := by simp [g, escapeLowerR]
    _ ≤ (T ^ k • g) 1 := hpow k 1
    _ ≤ (T ^ k • fibreCharge 1 0) 1 := NonnegKernel.smul_mono_right _ hgx 1

/-- **Two core rules of one set, two share scales**: at the fibre profile `(cp, cm) = (1, 0)` and
the core rule set `{R_{−1}, R_0, R_1}`, the core rule's share scale at `R_1` is below one, while at
`R_0` it is one. Here the charge is the unit charge and the law is that of the two-ray walk. -/
theorem coreShareScale_three_neighbour :
    twoRayWalk.coreShareScale twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
        (fibreCharge 1 0) {-1, 0, 1}
        ⟨1, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton 1))⟩ < 1 ∧
      twoRayWalk.coreShareScale twoRayWalk.unitCharge
          (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
          (fibreCharge 1 0) {-1, 0, 1} ⟨0, Set.mem_insert_of_mem _ (Set.mem_insert 0 _)⟩ = 1 := by
  obtain ⟨hsp, hx, hP⟩ := prices_fibreCharge (cp := 1) (cm := 0) zero_le_one le_rfl
  refine ⟨?_, coreShareScale_three_eq_one twoRayWalk.isPositiveCharge_unitCharge
    hsp.isClosedShareProfile hx⟩
  have h := coreShareScaleDeficit_mul_eq_harmonicPart {-1, 0, 1}
    twoRayWalk.isPositiveCharge_unitCharge hsp.isClosedShareProfile hx
    (fun R => by rw [hP]; exact rowMass_walkLaw _ _)
    ⟨1, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton 1))⟩
  rw [hP] at h
  have hpos : coreShareScaleDeficit twoRayWalk twoRayWalk.unitCharge
      (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0)) (fibreCharge 1 0)
      {-1, 0, 1} ⟨1, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton 1))⟩
      ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    have := h ▸ six_fifths_le_harmonicPart_taboo
    exact absurd (le_zero_iff.1 this) (by simp)
  rw [coreShareScaleDeficit, Ne, tsub_eq_zero_iff_le, not_le] at hpos
  exact hpos

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars
