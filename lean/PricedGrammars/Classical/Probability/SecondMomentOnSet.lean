/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The second moment of a function carried by a set

If a function `f ≥ 0` vanishes off a set `s`, the Cauchy–Schwarz inequality against the indicator
of `s` gives `(∫ f)² ≤ μ(s) · ∫ f²`: a function whose mean is large compared with the measure of
its support has a large second moment.

## Main results

* `MeasureTheory.sq_lintegral_le_measure_mul_lintegral_sq` — for `f : α → [0, ∞]` almost
  everywhere measurable and zero off a measurable set `s`, `(∫⁻ f)² ≤ μ s · ∫⁻ f²`.

## Modeling decisions

* Values in `[0, ∞]` and lower Lebesgue integrals: no integrability hypothesis; the inequality
  holds with either side infinite.

## Scope

* Only the inequality against an indicator is stated; the general Cauchy–Schwarz inequality is
  Mathlib's (`ENNReal.lintegral_mul_norm_pow_le`).

## Tags

Cauchy–Schwarz, second moment, lower Lebesgue integral
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The second moment of a function carried by a set**: if `f ≥ 0` vanishes off the measurable
set `s`, then `(∫⁻ f)² ≤ μ s · ∫⁻ f²`. -/
theorem sq_lintegral_le_measure_mul_lintegral_sq {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {s : Set α} (hs : MeasurableSet s) (h0 : ∀ x ∉ s, f x = 0) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ μ s * ∫⁻ x, f x ^ 2 ∂μ := by
  have hind : AEMeasurable (s.indicator fun _ => (1 : ℝ≥0∞)) μ :=
    (measurable_const.indicator hs).aemeasurable
  have h := ENNReal.lintegral_mul_norm_pow_le hind (hf.pow_const 2) (p := 1 / 2) (q := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hpt : ∀ x, (s.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (1 / 2 : ℝ) * (f x ^ 2) ^ (1 / 2 : ℝ) =
      f x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, ENNReal.one_rpow, one_mul]
      norm_num
    · rw [h0 x hx, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
  simp_rw [hpt] at h
  rw [lintegral_indicator_const hs, one_mul] at h
  calc (∫⁻ x, f x ∂μ) ^ 2
      ≤ ((μ s) ^ (1 / 2 : ℝ) * (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = μ s * ∫⁻ x, f x ^ 2 ∂μ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

end MeasureTheory
