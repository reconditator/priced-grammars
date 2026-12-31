/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Classical.Calculus.LogExpansion

/-!
# The iteration-count sandwich

The iteration count is

    N(μ₀, ε) := ⌈log₂( ln(1 + 1/ε) / ln(1 + 1/μ₀) )⌉⁺

and it is *sandwiched*:

    log₂ μ₀ + log₂ ln(1/ε) ≤ N(μ₀, ε) ≤ log₂⁺ μ₀ + log₂ ln(1/ε) + 3

for `0 < ε ≤ 1/2`, where `log₂⁺ μ₀ := max(0, log₂ μ₀)`: the lower half at `μ₀ ≥ 1`, the upper
half at every `μ₀ > 0` (at `μ₀ ≥ 1`, `log₂⁺ μ₀ = log₂ μ₀`).

That `k ≥ N` suffices for the majorant to fall below `ε` is proved in
`QuadraticPhase` (`Real.quadMajorant_le_of_ceil_le`); both halves of the sandwich on the size
of `N` are proved here.

## Main definitions

* `iterCount` — `N(μ₀, ε)`, spelled with the same `Nat.ceil` the sufficiency
  theorem uses (`⌈t⌉₊ = max(0, ⌈t⌉)` on `ℝ`, i.e. `⌈t⌉⁺`).

## Main results

* `mul_log_le_ratio`, `ratio_le_mul_log` — from the three scalar inequalities `ln(1+u) ≤ u` for
  `u > 0`, `u/2 ≤ ln(1+u)` on `(0,1]`, and `ln(1+v) ≤ 2·ln v` for `v ≥ 2` (used at `v = 1/ε`,
  `ε ≤ 1/2`; `Real.log_one_add_le`, `Real.half_le_log_one_add`, `Real.log_one_add_le_two_log`,
  proved in `PricedGrammars.Classical.Calculus.LogExpansion`),
  `μ₀·ln(1/ε) ≤ ln(1+1/ε)/ln(1+1/μ₀) ≤ 4·max(1,μ₀)·ln(1/ε)`.
* `logb_add_logb_le_iterCount` — **the lower half**.
* `iterCount_le_logbPos_add` — **the upper half**, in the `log₂⁺` form valid for every
  `μ₀ > 0`.

## Modeling decisions

* **Scalar statements only.** `μ₀` is a positive real (the starting relative error) and `ε` the
  target; the count is about the closed-form majorant `Real.quadMajorant` of the scalar recursion
  `μ_{k+1} ≤ μ_k²/(2μ_k + 1)`. No grammar, charge or share vector enters.
* **The ceiling is `Nat.ceil`**, so the count is a natural number and negative arguments round
  up to `0`.

## Scope

The sandwich is about the count `iterCount`, not about any solver run: that the count is the least
number of steps a particular solver needs is not claimed, only that it suffices for the majorant.
Both halves need `0 < ε ≤ 1/2`; the lower half needs `μ₀ ≥ 1`, and for `0 < μ₀ < 1` only the
upper half, in its `log₂⁺` form, is proved.

## Implementation notes

### Hypothesis inventory

`hμ₀ : 1 ≤ μ₀` and `hε : ε ≤ 1/2` are **stated side conditions of the
sandwich**; the lower bound is stated at `μ₀ ≥ 1` only. `hε0 : 0 < ε` is a
**mathematical side condition named at its occurrence**: without it `ln(1/ε)` and
`1 + 1/ε` have no meaning.

## Tags

iteration count, quadratic convergence, logarithm, ceiling, sandwich bound
-/

@[expose] public section

open scoped Topology

namespace PricedGrammars

namespace IterationCount

open PricedGrammars

/-! ### The count -/

/-- **The iteration count `N(μ₀, ε)`.** On `ℝ`, `Nat.ceil` is exactly `⌈t⌉⁺ = max(0, ⌈t⌉)`. JUNK
VALUE: `0` at `ε = 0` and at `μ₀ = 0`. -/
noncomputable def iterCount (μ₀ ε : ℝ) : ℕ :=
  ⌈Real.logb 2 (Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀))⌉₊

/-! ### The three scalar inequalities -/

/-! ### The ratio bounds -/

section Ratio

variable {μ₀ ε : ℝ}

/-- `ln(1/ε) > 0` for `0 < ε ≤ 1/2`. -/
lemma log_inv_pos (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) : 0 < Real.log (1 / ε) := by
  refine Real.log_pos ?_
  rw [lt_div_iff₀ hε0]
  linarith

/-- `2 ≤ 1/ε` for `0 < ε ≤ 1/2`. -/
lemma two_le_one_div (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) : (2 : ℝ) ≤ 1 / ε := by
  rw [le_div_iff₀ hε0]
  linarith

/-- The sandwich's denominator `ln(1 + 1/μ₀)` is strictly positive at `μ₀ > 0`. -/
lemma log_one_add_one_div_pos (h0 : 0 < μ₀) : 0 < Real.log (1 + 1 / μ₀) :=
  Real.log_pos (by have : (0 : ℝ) < 1 / μ₀ := by positivity
                   linarith)

/-- **The ratio from below.** `μ₀·ln(1/ε) ≤ ln(1+1/ε)/ln(1+1/μ₀)`, from `ln(1+1/μ₀) ≤ 1/μ₀` and
`ln(1/ε) ≤ ln(1+1/ε)`. Here `μ₀ > 0` and `0 < ε ≤ 1/2`. -/
theorem mul_log_le_ratio (h0 : 0 < μ₀) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    μ₀ * Real.log (1 / ε)
      ≤ Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀) := by
  have hu : (0 : ℝ) < 1 / μ₀ := by positivity
  have hden := log_one_add_one_div_pos h0
  have hdenle : Real.log (1 + 1 / μ₀) ≤ 1 / μ₀ := Real.log_one_add_le hu
  have hlv := log_inv_pos hε0 hε
  have hnum : Real.log (1 / ε) ≤ Real.log (1 + 1 / ε) := by
    refine Real.log_le_log (by positivity) ?_
    linarith
  rw [le_div_iff₀ hden]
  calc μ₀ * Real.log (1 / ε) * Real.log (1 + 1 / μ₀)
      ≤ μ₀ * Real.log (1 / ε) * (1 / μ₀) := by
        refine mul_le_mul_of_nonneg_left hdenle ?_
        positivity
    _ = Real.log (1 / ε) := by field_simp
    _ ≤ Real.log (1 + 1 / ε) := hnum

/-- **The ratio from above.** `ln(1+1/ε)/ln(1+1/μ₀) ≤ 4·max(1,μ₀)·ln(1/ε)`. For `μ₀ ≥ 1` the
denominator is bounded below by `1/(2μ₀)` (the second scalar inequality); for `μ₀ < 1` it exceeds
`ln 2 > 1/2`. Here `μ₀ > 0` and `0 < ε ≤ 1/2`. -/
theorem ratio_le_mul_log (h0 : 0 < μ₀) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀)
      ≤ 4 * max 1 μ₀ * Real.log (1 / ε) := by
  have hden := log_one_add_one_div_pos h0
  have hlv := log_inv_pos hε0 hε
  have hnum : Real.log (1 + 1 / ε) ≤ 2 * Real.log (1 / ε) :=
    Real.log_one_add_le_two_log (two_le_one_div hε0 hε)
  -- a lower bound on the denominator, uniform in the two regimes
  have hlow : 1 / (2 * max 1 μ₀) ≤ Real.log (1 + 1 / μ₀) := by
    rcases le_or_gt 1 μ₀ with hμ | hμ
    · have hmax : max 1 μ₀ = μ₀ := max_eq_right hμ
      have hu1 : 1 / μ₀ ≤ 1 := by
        rw [div_le_one h0]
        exact hμ
      have := Real.half_le_log_one_add (show (0 : ℝ) < 1 / μ₀ by positivity) hu1
      rw [hmax]
      calc 1 / (2 * μ₀) = (1 / μ₀) / 2 := by field_simp
        _ ≤ Real.log (1 + 1 / μ₀) := this
    · have hmax : max 1 μ₀ = 1 := max_eq_left hμ.le
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hmono : Real.log 2 ≤ Real.log (1 + 1 / μ₀) := by
        refine Real.log_le_log (by norm_num) ?_
        have : (1 : ℝ) < 1 / μ₀ := by
          rw [lt_div_iff₀ h0]
          linarith
        linarith
      rw [hmax]
      calc (1 : ℝ) / (2 * 1) = 1 / 2 := by norm_num
        _ ≤ Real.log 2 := hlog2
        _ ≤ Real.log (1 + 1 / μ₀) := hmono
  have hmaxpos : (0 : ℝ) < max 1 μ₀ := lt_of_lt_of_le one_pos (le_max_left 1 μ₀)
  have hlowpos : (0 : ℝ) < 1 / (2 * max 1 μ₀) := by positivity
  rw [div_le_iff₀ hden]
  calc Real.log (1 + 1 / ε) ≤ 2 * Real.log (1 / ε) := hnum
    _ = 4 * max 1 μ₀ * Real.log (1 / ε) * (1 / (2 * max 1 μ₀)) := by
        field_simp
        ring
    _ ≤ 4 * max 1 μ₀ * Real.log (1 / ε) * Real.log (1 + 1 / μ₀) := by
        refine mul_le_mul_of_nonneg_left hlow ?_
        positivity

end Ratio

/-! ### The sandwich -/

section Sandwich

variable {μ₀ ε : ℝ}

/-- `log₂ 4 = 2`. -/
lemma logb_two_four : Real.logb 2 4 = 2 := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- `log₂` turns `max 1 μ₀` into `log₂⁺ μ₀ = max 0 (log₂ μ₀)`, at `μ₀ > 0`. -/
lemma logb_max_eq (h0 : 0 < μ₀) :
    Real.logb 2 (max 1 μ₀) = max 0 (Real.logb 2 μ₀) := by
  rcases le_or_gt 1 μ₀ with hμ | hμ
  · rw [max_eq_right hμ, max_eq_right (Real.logb_nonneg (by norm_num) hμ)]
  · rw [max_eq_left hμ.le, Real.logb_one]
    exact (max_eq_left (Real.logb_nonpos (b := 2) (by norm_num) h0.le hμ.le)).symm

/-- **The lower half of the sandwich.**
`log₂ μ₀ + log₂ ln(1/ε) ≤ N(μ₀, ε)` for `μ₀ ≥ 1` and `0 < ε ≤ 1/2`. -/
theorem logb_add_logb_le_iterCount (hμ₀ : 1 ≤ μ₀) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) :
    Real.logb 2 μ₀ + Real.logb 2 (Real.log (1 / ε)) ≤ (iterCount μ₀ ε : ℝ) := by
  have h0 : (0 : ℝ) < μ₀ := lt_of_lt_of_le one_pos hμ₀
  have hlv := log_inv_pos hε0 hε
  have hratio := mul_log_le_ratio h0 hε0 hε
  have hprodpos : (0 : ℝ) < μ₀ * Real.log (1 / ε) := by positivity
  have hstep : Real.logb 2 (μ₀ * Real.log (1 / ε))
      ≤ Real.logb 2 (Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀)) :=
    Real.logb_le_logb_of_le (by norm_num) hprodpos hratio
  have hsplit : Real.logb 2 (μ₀ * Real.log (1 / ε))
      = Real.logb 2 μ₀ + Real.logb 2 (Real.log (1 / ε)) :=
    Real.logb_mul h0.ne' hlv.ne'
  have hceil : Real.logb 2 (Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀))
      ≤ (iterCount μ₀ ε : ℝ) := Nat.le_ceil _
  rw [← hsplit]
  exact le_trans hstep hceil

/-- **The upper half of the sandwich, `log₂⁺` form.**
`N(μ₀, ε) ≤ log₂⁺ μ₀ + log₂ ln(1/ε) + 3` for every `μ₀ > 0` and
`0 < ε ≤ 1/2`. -/
theorem iterCount_le_logbPos_add (h0 : 0 < μ₀) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (iterCount μ₀ ε : ℝ)
      ≤ max 0 (Real.logb 2 μ₀) + Real.logb 2 (Real.log (1 / ε)) + 3 := by
  have hlv := log_inv_pos hε0 hε
  have hmaxpos : (0 : ℝ) < max 1 μ₀ := lt_of_lt_of_le one_pos (le_max_left 1 μ₀)
  set t : ℝ := Real.logb 2 (Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀))
    with htdef
  -- `log₂ ln(1/ε) ≥ −1`, because `ln(1/ε) ≥ ln 2 ≥ 1/2`
  have hlow2 : (1 : ℝ) / 2 ≤ Real.log (1 / ε) := by
    have h2 := Real.log_two_gt_d9
    have hmono : Real.log 2 ≤ Real.log (1 / ε) :=
      Real.log_le_log (by norm_num) (two_le_one_div hε0 hε)
    linarith
  have hbig : (-1 : ℝ) ≤ Real.logb 2 (Real.log (1 / ε)) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) hlow2
    have hhalf : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    rw [hhalf] at h
    exact h
  have hmax0 : (0 : ℝ) ≤ max 0 (Real.logb 2 μ₀) := le_max_left _ _
  rcases le_or_gt t 0 with hneg | hpos
  · have hz : iterCount μ₀ ε = 0 := by
      rw [iterCount, ← htdef, Nat.ceil_eq_zero]
      exact hneg
    rw [hz]
    push_cast
    linarith
  · -- `t ≤ 2 + log₂⁺ μ₀ + log₂ ln(1/ε)` and `N < t + 1`
    have hprodpos : (0 : ℝ) < 4 * max 1 μ₀ * Real.log (1 / ε) := by positivity
    have hquot : (0 : ℝ)
        < Real.log (1 + 1 / ε) / Real.log (1 + 1 / μ₀) := by
      refine div_pos ?_ (log_one_add_one_div_pos h0)
      refine Real.log_pos ?_
      have := two_le_one_div hε0 hε
      linarith
    have hstep : t ≤ Real.logb 2 (4 * max 1 μ₀ * Real.log (1 / ε)) :=
      Real.logb_le_logb_of_le (by norm_num) hquot (ratio_le_mul_log h0 hε0 hε)
    have hsplit : Real.logb 2 (4 * max 1 μ₀ * Real.log (1 / ε))
        = 2 + Real.logb 2 (max 1 μ₀) + Real.logb 2 (Real.log (1 / ε)) := by
      rw [Real.logb_mul (by positivity) hlv.ne', Real.logb_mul (by norm_num)
        hmaxpos.ne', logb_two_four]
    rw [logb_max_eq h0] at hsplit
    rw [hsplit] at hstep
    have hceil : (iterCount μ₀ ε : ℝ) < t + 1 := by
      rw [iterCount, ← htdef]
      exact Nat.ceil_lt_add_one hpos.le
    linarith

end Sandwich

end IterationCount

end PricedGrammars
