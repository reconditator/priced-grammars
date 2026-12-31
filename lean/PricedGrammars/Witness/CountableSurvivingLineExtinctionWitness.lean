/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableSurvivingLineWitness
import Mathlib.Algebra.Order.Star.Real

/-!
# A line that does not finish: a bracket on its finishing probability at `R_0`

For the line with returns of `PricedGrammars.Witness.CountableSurvivingLineWitness`
(`R_n → ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_0⟩ | a` at `(1 − e_n − 2b_n, b_n, b_n, e_n)`,
`e_n = (n+2)^{−2}`, `b_n = 2^{−(n+4)}`), the finishing probability from `R_0` lies in
`[23/72, 4/7]`. The upper end comes from the supersolution `1/(n+2) + 2^{−n}/14` of the tree
system: without branching and returns the climb finishes from `R_n` with probability exactly
`1/(n+2)`, and the correction `2^{−n}/14` absorbs the branching and the returns. The lower end
reads the tree system twice: `q(R_0) ≥ e_0 + (1 − e_0 − 2b_0)·q(R_1)` and `q(R_1) ≥ e_1`.

## Main results

* `CountableSkeleton.SurvivingLineWitness.extinctionVector_le_supersolution` — `q(R_n) ≤
  1/(n+2) + 2^{−n}/14` at every rule.
* `CountableSkeleton.SurvivingLineWitness.extinctionVector_zero_mem` — `23/72 ≤ q(R_0) ≤ 4/7`.

## Modeling decisions

* The bracket is rational; no decimal value of `q(R_0)` is claimed.

## Scope

* The bracket is loose on both sides; a sharper one needs more iterations of the tree system or a
  sharper supersolution.

## Tags

witness, countable skeleton, finishing probability, supersolution, tree system
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SurvivingLineWitness

/-- The supersolution `1/(n+2) + 2^{−n}/14` of the tree system of the line with returns. -/
def lineSupersolution (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2) + (1 / 2) ^ n / 14

theorem lineSupersolution_nonneg (n : ℕ) : 0 ≤ lineSupersolution n := by
  unfold lineSupersolution; positivity

theorem lineSupersolution_zero : lineSupersolution 0 = 4 / 7 := by
  unfold lineSupersolution; norm_num

/-- **The tree system of the line with returns does not raise `1/(n+2) + 2^{−n}/14`.** -/
theorem generatingMap_le_lineSupersolution :
    lineSkeleton.generatingMap lineLaw.rows (fun m => ENNReal.ofReal (lineSupersolution m)) ≤
      fun m => ENNReal.ofReal (lineSupersolution m) := by
  intro n
  rw [generatingMap_ofReal _ lineSupersolution_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  change (1 - stopMass n - 2 * branchMass n) * lineSupersolution (n + 1) +
    branchMass n * lineSupersolution (n + 1) ^ 2 + branchMass n * lineSupersolution 0 +
    stopMass n ≤ lineSupersolution n
  rw [lineSupersolution_zero]
  set t : ℝ := (n : ℝ) with ht
  have t0 : 0 ≤ t := Nat.cast_nonneg n
  set u : ℝ := (1 / 2) ^ n with hu
  have u0 : 0 < u := by positivity
  have u1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb : branchMass n = u / 16 := by
    rw [branchMass, pow_add, ← hu]; norm_num; ring
  have hs1 : lineSupersolution (n + 1) = 1 / (t + 3) + u / 28 := by
    rw [lineSupersolution, pow_succ, ← hu]; push_cast; ring
  have hsn : lineSupersolution n = 1 / (t + 2) + u / 14 := by
    rw [lineSupersolution, ← hu]
  have he : stopMass n = 1 / (t + 2) ^ 2 := rfl
  rw [hb, hs1, hsn, he]
  set s := 1 / (t + 3) + u / 28 with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ≤ 2 := by
    have : 1 / (t + 3) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hlin : (1 - 1 / (t + 2) ^ 2) * (1 / (t + 3)) + 1 / (t + 2) ^ 2 = 1 / (t + 2) := by
    field_simp; ring
  have he0 : 0 ≤ 1 / (t + 2) ^ 2 := by positivity
  have hid : (1 - 1 / (t + 2) ^ 2 - 2 * (u / 16)) * s + u / 16 * s ^ 2 + u / 16 * (4 / 7) +
      1 / (t + 2) ^ 2 = ((1 - 1 / (t + 2) ^ 2) * (1 / (t + 3)) + 1 / (t + 2) ^ 2) +
        (1 - 1 / (t + 2) ^ 2) * (u / 28) + u / 16 * (s ^ 2 - 2 * s + 4 / 7) := by
    rw [hs]; ring
  rw [hid, hlin]
  have h1 : (1 - 1 / (t + 2) ^ 2) * (u / 28) ≤ u / 28 := by nlinarith
  have h2 : u / 16 * (s ^ 2 - 2 * s + 4 / 7) ≤ u / 16 * (4 / 7) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith
  linarith

/-- **The finishing probability of the line with returns from `R_n` is at most
`1/(n+2) + 2^{−n}/14`.** -/
theorem extinctionVector_le_supersolution (n : ℕ) :
    lineSkeleton.extinctionVector lineLaw.rows n ≤ ENNReal.ofReal (lineSupersolution n) :=
  extinctionVector_le_of_generatingMap_le generatingMap_le_lineSupersolution n

/-- **The finishing probability of the line with returns from `R_0` lies in `[23/72, 4/7]`.** -/
theorem extinctionVector_zero_mem :
    ENNReal.ofReal (23 / 72) ≤ lineSkeleton.extinctionVector lineLaw.rows 0 ∧
      lineSkeleton.extinctionVector lineLaw.rows 0 ≤ ENNReal.ofReal (4 / 7) := by
  refine ⟨?_, by simpa [lineSupersolution_zero] using extinctionVector_le_supersolution 0⟩
  set q := lineSkeleton.extinctionVector lineLaw.rows
  have hq1 : ∀ m, q m ≠ ⊤ := fun m => ne_top_of_le_ne_top ENNReal.one_ne_top
    (extinctionVector_le_one lineLaw m)
  have hfix : ∀ m, q m = ENNReal.ofReal (lineRow m 0 * (q (m + 1)).toReal +
      lineRow m 1 * (q (m + 1)).toReal ^ 2 + lineRow m 2 * (q 0).toReal + lineRow m 3) := by
    intro m
    have h : lineSkeleton.generatingMap lineLaw.rows q m = q m :=
      congrFun (generatingMap_extinctionVector _) m
    have hq : (fun k => ENNReal.ofReal ((q k).toReal)) = q :=
      funext fun k => ENNReal.ofReal_toReal (hq1 k)
    rw [← h, ← generatingMap_ofReal _ fun k => ENNReal.toReal_nonneg, hq]
  have hreal : ∀ m, (q m).toReal = lineRow m 0 * (q (m + 1)).toReal +
      lineRow m 1 * (q (m + 1)).toReal ^ 2 + lineRow m 2 * (q 0).toReal + lineRow m 3 := by
    intro m
    rw [hfix m, ENNReal.toReal_ofReal]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (lineRow_pos m 0).le
      ENNReal.toReal_nonneg) (mul_nonneg (lineRow_pos m 1).le (pow_nonneg ENNReal.toReal_nonneg
        2))) (mul_nonneg (lineRow_pos m 2).le ENNReal.toReal_nonneg)) (lineRow_pos m 3).le
  have hge : ∀ m, lineRow m 0 * (q (m + 1)).toReal + lineRow m 3 ≤ (q m).toReal := by
    intro m
    rw [hreal m]
    have := fun p => (lineRow_pos m p).le
    have := (q (m + 1)).toReal_nonneg
    have := (q 0).toReal_nonneg
    nlinarith [this, (lineRow_pos m 1).le, (lineRow_pos m 2).le]
  have h1 : 1 / 9 ≤ (q 1).toReal := by
    have := hge 1
    have h3 : lineRow 1 3 = 1 / 9 := by simp [lineRow, stopMass]; norm_num
    have := (lineRow_pos 1 0).le
    have := (q 2).toReal_nonneg
    nlinarith
  have h0 : 23 / 72 ≤ (q 0).toReal := by
    have := hge 0
    have h3 : lineRow 0 3 = 1 / 4 := by simp [lineRow, stopMass]; norm_num
    have h0' : lineRow 0 0 = 5 / 8 := by simp [lineRow, stopMass, branchMass]; norm_num
    rw [h3, h0'] at this
    nlinarith
  rw [← ENNReal.ofReal_toReal (hq1 0)]
  exact ENNReal.ofReal_le_ofReal h0

end SurvivingLineWitness

end CountableSkeleton

end PricedGrammars

end
