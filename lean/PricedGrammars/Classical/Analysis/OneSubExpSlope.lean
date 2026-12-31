/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The slope of `1 - exp(-c t)` from the origin is antitone

For every real `c`, the function `t ↦ (1 - exp(-(t c))) / t` is antitone on `(0, ∞)`: the secant
slope from the origin of the concave function `1 - exp(-(t c))`. It is the monotonicity behind
"`(1 - 𝔼[x^Γ]) / (-ln x)` increases as `x ↑ 1`" for a nonnegative random quantity `Γ`.

## Main results

* `Real.antitoneOn_one_sub_exp_neg_mul_div` — `t ↦ (1 - exp(-(t c))) / t` is antitone on
  `(0, ∞)`, for every real `c`.

## Modeling decisions

* The statement is for real `t > 0` and any real `c`; the proof is the convexity of `exp`
  between `0` and `-(t₂ c)` with the coefficient `t₁ / t₂`.

## Scope

* Only monotonicity is stated; the limit `c` as `t ↓ 0` is the derivative of `exp` at `0` and is
  not restated here.

## Tags

exponential, secant slope, convexity, Laplace transform
-/

@[expose] public section

namespace Real

/-- **The secant slope of `1 - exp(-(t c))` from the origin is antitone**: for every real `c`,
`t ↦ (1 - exp(-(t c))) / t` is antitone on `(0, ∞)`. -/
theorem antitoneOn_one_sub_exp_neg_mul_div (c : ℝ) :
    AntitoneOn (fun t : ℝ => (1 - Real.exp (-(t * c))) / t) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  simp only [Set.mem_Ioi] at ht₁ ht₂
  have hl0 : 0 ≤ t₁ / t₂ := div_nonneg ht₁.le ht₂.le
  have hl1 : 0 ≤ 1 - t₁ / t₂ := sub_nonneg.2 ((div_le_one ht₂).2 hle)
  have hconv := convexOn_exp.2 (Set.mem_univ (-(t₂ * c))) (Set.mem_univ 0) hl0 hl1
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  have hx : t₁ / t₂ * -(t₂ * c) = -(t₁ * c) := by field_simp
  rw [hx] at hconv
  rw [div_le_div_iff₀ ht₂ ht₁]
  have : t₁ * (1 - Real.exp (-(t₂ * c))) ≤ t₂ * (1 - Real.exp (-(t₁ * c))) := by
    have h3 := mul_le_mul_of_nonneg_left hconv ht₂.le
    have h4 : t₂ * (t₁ / t₂ * Real.exp (-(t₂ * c)) + (1 - t₁ / t₂)) =
        t₁ * Real.exp (-(t₂ * c)) + (t₂ - t₁) := by field_simp
    rw [h4] at h3
    linarith
  linarith

end Real
