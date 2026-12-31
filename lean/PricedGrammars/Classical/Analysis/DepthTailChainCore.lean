/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# The real-number core of the chain comparison

The one-step margin inequalities for the sub- and supersolutions `ℓ / √m` of the critical chain,
as inequalities between real numbers, and the square-root difference bound.

## Main results

* `DepthTail.core_sub`, `DepthTail.core_super` — the margin inequalities.
* `DepthTail.sqrt_inv_sub_le` — `1/s − 1/√(s²+1) ≤ 1/(2 s³)` for `s > 0`.

## Modeling decisions

* All quantities are plain reals; the grammar does not enter.

## Scope

Real inequalities only.

## Tags

comparison, margin, square root
-/

@[expose] public section

namespace DepthTail

/-- **The square-root difference bound**: `1/s − 1/√(s² + 1) ≤ 1/(2 s³)` for `s > 0`. -/
theorem sqrt_inv_sub_le {s : ℝ} (hs : 0 < s) :
    1 / s - 1 / Real.sqrt (s ^ 2 + 1) ≤ 1 / (2 * s ^ 3) := by
  set t := Real.sqrt (s ^ 2 + 1) with ht
  have ht2 : t ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hts : s ≤ t := Real.le_sqrt_of_sq_le (by nlinarith)
  have ht0 : 0 < t := lt_of_lt_of_le hs hts
  have h1 : t - s = 1 / (t + s) := by
    field_simp
    nlinarith
  have h2 : 1 / s - 1 / t = (t - s) / (s * t) := by field_simp
  rw [h2, h1]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hs hs, mul_pos hs ht0, mul_nonneg (sub_nonneg.2 hts) hs.le,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hts) hs.le) hs.le]

/-- The margin of a subsolution: `B ℓ² + K (ℓ c + c² + ℓ³) ≤ β c` for `ℓ = l / s` with `l, s > 0`,
where `c ≥ 0`, `n ≤ s²`, `γ − η ≤ n c`, `K c ≤ η / 2`, `K l / s ≤ η / 2`, `β − η > 0`,
`B l² + D / 2 ≤ (β − η)(γ − η)` and `2 K l³ ≤ D s`. -/
theorem core_sub {B β K γ l η D s c n : ℝ} (hl : 0 < l) (hs : 0 < s)
    (hns : n ≤ s ^ 2) (hc0 : 0 ≤ c) (hcn : γ - η ≤ n * c) (hKc : K * c ≤ η / 2)
    (hKl : K * l / s ≤ η / 2) (hβη : 0 < β - η)
    (hD : B * l ^ 2 + D / 2 ≤ (β - η) * (γ - η)) (hDs : 2 * (K * l ^ 3) ≤ D * s) :
    B * (l / s) ^ 2 + K * (l / s * c + c ^ 2 + (l / s) ^ 3) ≤ β * c := by
  have hX : γ - η ≤ c * s ^ 2 := by nlinarith
  have h1 : K * (l / s * c + c ^ 2) ≤ c * η := by
    have : K * (l / s * c + c ^ 2) = c * (K * l / s) + c * (K * c) := by ring
    rw [this]; nlinarith
  have h2 : K * l ^ 3 / s ≤ D / 2 := by
    rw [div_le_iff₀ hs]; nlinarith
  have h3 : B * l ^ 2 + K * l ^ 3 / s ≤ (β - η) * (c * s ^ 2) := by
    have : (β - η) * (γ - η) ≤ (β - η) * (c * s ^ 2) := mul_le_mul_of_nonneg_left hX hβη.le
    linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have h4 : (B * (l / s) ^ 2 + K * (l / s) ^ 3) * s ^ 2 = B * l ^ 2 + K * l ^ 3 / s := by
    field_simp
  have h5 : (B * (l / s) ^ 2 + K * (l / s) ^ 3) ≤ (β - η) * c := by
    have : (B * (l / s) ^ 2 + K * (l / s) ^ 3) * s ^ 2 ≤ ((β - η) * c) * s ^ 2 := by
      rw [h4]; nlinarith
    exact le_of_mul_le_mul_right this hs2
  nlinarith

/-- The margin of a supersolution: `β c + K (ℓ c + c² + ℓ³) + μ / (2 s³) ≤ B ℓ²` for `ℓ = μ / s`
with `s > 0`, where `c ≥ 0`, `s² ≤ n`, `n c ≤ γ + η`, `K c ≤ η / 2`, `K μ / s ≤ η / 2`, `β + η ≥ 0`,
`(β + η)(γ + η) + D / 2 ≤ B μ²` and `2 (K μ³ + μ / 2) ≤ D s`. -/
theorem core_super {B β K γ μ η D s c n : ℝ} (hs : 0 < s)
    (hsn : s ^ 2 ≤ n) (hc0 : 0 ≤ c) (hcn : n * c ≤ γ + η) (hKc : K * c ≤ η / 2)
    (hKl : K * μ / s ≤ η / 2) (hβη : 0 ≤ β + η)
    (hD : (β + η) * (γ + η) + D / 2 ≤ B * μ ^ 2) (hDs : 2 * (K * μ ^ 3 + μ / 2) ≤ D * s) :
    β * c + K * (μ / s * c + c ^ 2 + (μ / s) ^ 3) + μ / (2 * s ^ 3) ≤ B * (μ / s) ^ 2 := by
  have hX : c * s ^ 2 ≤ γ + η := by nlinarith
  have hs2 : 0 < s ^ 2 := by positivity
  have h1 : K * (μ / s * c + c ^ 2) ≤ c * η := by
    have : K * (μ / s * c + c ^ 2) = c * (K * μ / s) + c * (K * c) := by ring
    rw [this]; nlinarith
  have h2 : (K * μ ^ 3 + μ / 2) / s ≤ D / 2 := by
    rw [div_le_iff₀ hs]; nlinarith
  have h3 : (β + η) * (c * s ^ 2) ≤ (β + η) * (γ + η) :=
    mul_le_mul_of_nonneg_left hX hβη
  have h4 : (β * c + K * (μ / s) ^ 3 + μ / (2 * s ^ 3)) * s ^ 2 ≤ B * μ ^ 2 - c * η * s ^ 2 := by
    have e : (β * c + K * (μ / s) ^ 3 + μ / (2 * s ^ 3)) * s ^ 2 =
        β * (c * s ^ 2) + (K * μ ^ 3 + μ / 2) / s := by field_simp; ring
    rw [e]; nlinarith
  have h5 : β * c + K * (μ / s) ^ 3 + μ / (2 * s ^ 3) ≤ B * (μ / s) ^ 2 - c * η := by
    have e2 : B * (μ / s) ^ 2 - c * η = (B * μ ^ 2 - c * η * s ^ 2) / s ^ 2 := by
      field_simp
    rw [e2, le_div_iff₀ hs2]; exact h4
  nlinarith

end DepthTail
