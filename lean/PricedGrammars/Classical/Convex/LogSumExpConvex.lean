/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities

/-!
# Hölder's inequality for a countable sum of exponentials

For real families `f, g` on a countable index set whose exponential sums `Σ_i e^{f i}` and
`Σ_i e^{g i}` converge, and weights `a, b ≥ 0` with `a + b = 1`, the exponential sum at the
convex combination converges and

`Σ_i e^{a f i + b g i} ≤ (Σ_i e^{f i})^a · (Σ_i e^{g i})^b`.

Read with `f` and `g` the values of a family of linear functionals at two points, this is the
logarithmic convexity of a sum of exponentials of linear functionals, together with the
convexity of the set of points where the sum is finite.

## Main results

* `Real.summable_and_tsum_exp_add_mul_le` — the sum at the convex combination converges and
  is at most `(Σ e^f)^a · (Σ e^g)^b`, for `a, b ≥ 0`, `a + b = 1` and both sums convergent.

## Modeling decisions

* The sums are real `tsum`s with convergence as explicit `Summable` hypotheses; the index type
  is arbitrary (convergence of a sum of positive terms forces the support to be countable).
* The endpoint weights `a = 0` and `b = 0` are included; in between the bound is Hölder's
  inequality at the conjugate exponents `(1/a, 1/b)`,
  `Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg`.

## Scope

* Only the two-point inequality is stated. Strict convexity, and the behaviour when one of the
  two sums diverges, are not treated.

## Tags

Hölder inequality, log-sum-exp, logarithmic convexity
-/

@[expose] public section

namespace Real

/-- **Hölder's inequality for a sum of exponentials.** If `Σ_i e^{f i}` and `Σ_i e^{g i}`
converge and `a, b ≥ 0` with `a + b = 1`, then `Σ_i e^{a f i + b g i}` converges and is at most
`(Σ_i e^{f i})^a · (Σ_i e^{g i})^b`. -/
theorem summable_and_tsum_exp_add_mul_le {ι : Type*} {f g : ι → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) (hf : Summable fun i => exp (f i))
    (hg : Summable fun i => exp (g i)) :
    (Summable fun i => exp (a * f i + b * g i)) ∧
      ∑' i, exp (a * f i + b * g i) ≤ (∑' i, exp (f i)) ^ a * (∑' i, exp (g i)) ^ b := by
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp only [zero_mul, one_mul, zero_add, rpow_zero, rpow_one]
    exact ⟨hg, le_rfl⟩
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp only [zero_mul, one_mul, add_zero, rpow_zero, rpow_one, mul_one]
    exact ⟨hf, le_rfl⟩
  have hpq : (a⁻¹).HolderConjugate b⁻¹ := HolderConjugate.inv_inv ha' hb' hab
  have hF : ∀ i, exp (a * f i) ^ a⁻¹ = exp (f i) := fun i => by
    rw [← exp_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ ha'.ne', one_mul]
  have hG : ∀ i, exp (b * g i) ^ b⁻¹ = exp (g i) := fun i => by
    rw [← exp_mul, mul_comm, ← mul_assoc, inv_mul_cancel₀ hb'.ne', one_mul]
  have h := summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (f := fun i => exp (a * f i)) (g := fun i => exp (b * g i))
    (fun i => (exp_pos _).le) (fun i => (exp_pos _).le)
    (by simpa only [hF] using hf) (by simpa only [hG] using hg)
  simp only [hF, hG, ← exp_add, one_div, inv_inv] at h
  exact h

end Real
