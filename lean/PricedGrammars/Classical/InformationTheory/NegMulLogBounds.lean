/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PricedGrammars.Classical.InformationTheory.Gibbs

/-!
# Pointwise bounds on `−x log x`

Three pointwise bounds on `Real.negMulLog x = −x log x`: it is at most `exp (−1)` for every
`x ≥ 0`; on an interval `[lo, hi]` with `lo ≥ 0` it is at most its value at the clamp of `e⁻¹`
into the interval; and on `[0, s]` it dominates the linear function `x ↦ x·(−log s)`.

## Main results

* `Real.negMulLog_le_exp_neg_one` — `−x log x ≤ e⁻¹` for `x ≥ 0`.
* `Real.negMulLog_le_of_mem_Icc` — `−x log x ≤ −c log c`, `c = max lo (min hi e⁻¹)`, for
  `x ∈ [lo, hi]`, `0 ≤ lo`.
* `Real.mul_neg_log_le_negMulLog` — `x·(−log s) ≤ −x log x` for `0 ≤ x ≤ s`.

## Modeling decisions

* Each bound is read off the pointwise Gibbs inequality `Real.negMulLog_le_sub_sub_mul_log` or
  from the monotonicity of `log`.

## Scope

* These are pointwise real inequalities; nothing is summed or integrated here.

## Tags

entropy, negMulLog, Gibbs inequality
-/

@[expose] public section

namespace Real

open Matrix in
open scoped BigOperators in
/-- **The entropy term is bounded by its interior maximum.** `−x·log x` is at
most `exp (−1)` for every nonnegative `x`; this is the pointwise Gibbs
inequality at `y = exp (−1)`, where the linear terms cancel. -/
theorem negMulLog_le_exp_neg_one (x : ℝ) (hx : (0 : ℝ) ≤ x) : x.negMulLog ≤ Real.exp (-1 :
    ℝ) := by
  have h := Real.negMulLog_le_sub_sub_mul_log hx (Real.exp_pos (-1))
  rw [Real.log_exp] at h
  linarith

open Matrix in
open scoped BigOperators in
/-- **The entropy term over an interval is maximal at the clamped interior
point.** For `x` in `[lo, hi]` with `lo` nonnegative, `−x·log x` is at most its
value at the interior maximiser `exp (−1)` clamped to the interval: the interior
maximum when the interval straddles `exp (−1)`, and the nearer endpoint
otherwise, since the term rises to the left of `exp (−1)` and falls to its
right.

Each case is the pointwise Gibbs inequality at the clamp, whose linear
correction has the sign that discards it. -/
theorem negMulLog_le_of_mem_Icc {lo hi x : ℝ} (hlo : (0 : ℝ) ≤ lo)
    (hx : x ∈ Set.Icc lo hi) : x.negMulLog ≤ (Max.max lo (Min.min hi (Real.exp (-1 : ℝ)))).negMulLog
        :=
    by
  obtain ⟨hxlo, hxhi⟩ := hx
  have hx0 : 0 ≤ x := hlo.trans hxlo
  have hlohi : lo ≤ hi := hxlo.trans hxhi
  rcases le_or_gt (Real.exp (-1)) hi with hhi | hhi
  · rcases le_or_gt lo (Real.exp (-1)) with hlo' | hlo'
    · rw [min_eq_right hhi, max_eq_right hlo']
      have hval : Real.negMulLog (Real.exp (-1)) = Real.exp (-1) := by
        simp only [Real.negMulLog, Real.log_exp]
        ring
      rw [hval]
      exact negMulLog_le_exp_neg_one x hx0
    · have hlopos : 0 < lo := (Real.exp_pos (-1)).trans hlo'
      rw [min_eq_right hhi, max_eq_left hlo'.le]
      have htan := Real.negMulLog_le_sub_sub_mul_log hx0 hlopos
      have hloglo : -1 < Real.log lo := by
        have h := Real.log_lt_log (Real.exp_pos (-1)) hlo'
        rwa [Real.log_exp] at h
      have hstep : lo + lo * Real.log lo - x - x * Real.log lo ≤ 0 := by
        nlinarith [mul_nonpos_of_nonpos_of_nonneg
          (show lo - x ≤ 0 by linarith)
          (show (0 : ℝ) ≤ 1 + Real.log lo by linarith)]
      simp only [Real.negMulLog] at htan ⊢
      linarith
  · rw [min_eq_left hhi.le, max_eq_right hlohi]
    rcases eq_or_lt_of_le (hlo.trans hlohi) with hhi0 | hhi0
    · have hxzero : x = 0 := le_antisymm (hhi0 ▸ hxhi) hx0
      rw [hxzero, ← hhi0]
    · have htan := Real.negMulLog_le_sub_sub_mul_log hx0 hhi0
      have hloghi : Real.log hi < -1 := by
        have h := Real.log_lt_log hhi0 hhi
        rwa [Real.log_exp] at h
      have hstep : hi + hi * Real.log hi - x - x * Real.log hi ≤ 0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos
          (show (0 : ℝ) ≤ hi - x by linarith)
          (show 1 + Real.log hi ≤ 0 by linarith)]
      simp only [Real.negMulLog] at htan ⊢
      linarith

open Matrix Filter Topology in
open scoped BigOperators in
/-- `negMulLog` dominates the linear function `x ↦ x·(−log s)` on `[0, s]`. -/
theorem mul_neg_log_le_negMulLog {x s : ℝ} (hx : (0 : ℝ) ≤ x) (hxs : x ≤ s) : x *
    -Real.log s ≤ x.negMulLog := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · rw [Real.negMulLog, neg_mul, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx hxs) hx.le

end Real
