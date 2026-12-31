/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities

/-!
# The weighted geometric–arithmetic mean inequality for two numbers in `[0, ∞]`

For `a, b ∈ [0, ∞]` and an order `α ∈ [0, 1]`,
`a ^ α · b ^ (1 − α) ≤ α·a + (1 − α)·b`. Mathlib states the weighted inequality for two numbers
in `ℝ≥0` and in `ℝ`; this module reads it in `[0, ∞]`, infinite arguments included, with the
weights as `ENNReal.ofReal α` and `ENNReal.ofReal (1 − α)`.

## Main results

* `ENNReal.rpow_mul_rpow_one_sub_le` — `a ^ α * b ^ (1 − α) ≤ ofReal α * a + ofReal (1 − α) * b`
  for `0 ≤ α ≤ 1` and every `a, b ∈ [0, ∞]`.

## Modeling decisions

* Powers are `ENNReal.rpow`, with `0 ^ 0 = 1` and `0 ^ α = 0` for `α > 0`, `⊤ ^ α = ⊤` for
  `α > 0`; at the endpoints `α = 0` and `α = 1` the inequality is an equality.

## Scope

Two numbers only; the equality case is not stated.

## Tags

AM-GM, weighted mean, geometric mean, ENNReal
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

/-- **The weighted geometric–arithmetic mean inequality in `[0, ∞]`**: for `0 ≤ α ≤ 1`,
`a ^ α · b ^ (1 − α) ≤ α·a + (1 − α)·b`. -/
theorem rpow_mul_rpow_one_sub_le (a b : ℝ≥0∞) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    a ^ α * b ^ (1 - α) ≤ ENNReal.ofReal α * a + ENNReal.ofReal (1 - α) * b := by
  rcases eq_or_lt_of_le h0 with rfl | hα0
  · simp
  rcases eq_or_lt_of_le h1 with rfl | hα1
  · simp
  have hα1' : 0 < 1 - α := sub_pos.mpr hα1
  by_cases ha : a = ⊤
  · subst ha
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα0).ne']
    exact le_top.trans le_self_add
  by_cases hb : b = ⊤
  · subst hb
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα1').ne']
    exact le_top.trans le_add_self
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hw : α.toNNReal + (1 - α).toNNReal = 1 := by
    rw [← Real.toNNReal_add h0 hα1'.le, add_sub_cancel, Real.toNNReal_one]
  have key := NNReal.geom_mean_le_arith_mean2_weighted α.toNNReal (1 - α).toNNReal a b hw
  rw [Real.coe_toNNReal _ h0, Real.coe_toNNReal _ hα1'.le] at key
  rw [← ENNReal.coe_rpow_of_nonneg _ h0, ← ENNReal.coe_rpow_of_nonneg _ hα1'.le,
    ENNReal.ofReal, ENNReal.ofReal, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    ← ENNReal.coe_add]
  exact ENNReal.coe_le_coe.mpr key

end ENNReal

end
