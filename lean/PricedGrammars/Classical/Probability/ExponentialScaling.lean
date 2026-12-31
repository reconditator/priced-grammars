/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Exponential

/-!
# Scaling an exponential law

If `W` is exponential of rate `r > 0`, then `k W` is exponential of rate `r / k` for every
`k > 0`: the image of `expMeasure r` under `x ↦ k x` is `expMeasure (r / k)`. At rate `0` the
exponential measure is the zero measure.

## Main results

* `ProbabilityTheory.map_const_mul_expMeasure` — `(k · ·)_* Exp(r) = Exp(r / k)`, `k > 0`, `r > 0`.
* `ProbabilityTheory.expMeasure_zero` — `expMeasure 0 = 0`.
* `ProbabilityTheory.integral_comp_const_mul_expMeasure` — `∫ g(k x) dExp(r)(x) = ∫ g dExp(r/k)`,
  any function `g`, `k > 0`, `r > 0`.

## Modeling decisions

* `expMeasure r` is Mathlib's `gammaMeasure 1 r`; equality of the image measures is tested on the
  intervals `(−∞, a]`.

## Scope

* Positive scale factors only; nonpositive rates other than `0` are not treated.

## Tags

exponential distribution, scaling, image measure
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **Scaling an exponential law**: the image of the exponential law of rate `r > 0` under
`x ↦ k x`, `k > 0`, is the exponential law of rate `r / k`. -/
theorem map_const_mul_expMeasure {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    (expMeasure r).map (fun x => k * x) = expMeasure (r / k) := by
  have hr' : 0 < r / k := div_pos hr hk
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hr'
  have hmeas : Measurable (fun x : ℝ => k * x) := measurable_const_mul k
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (fun x : ℝ => k * x) ⁻¹' Iic a = Iic (a / k) := by
    ext x
    simp only [mem_preimage, mem_Iic, le_div_iff₀ hk, mul_comm k]
  rw [hpre, ← ofReal_measureReal, ← ofReal_measureReal, ← cdf_eq_real, ← cdf_eq_real,
    cdf_expMeasure_eq hr, cdf_expMeasure_eq hr']
  congr 1
  by_cases ha : 0 ≤ a
  · rw [if_pos (div_nonneg ha hk.le), if_pos ha]
    congr 3
    field_simp
  · rw [if_neg (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp ha) hk)), if_neg ha]

/-- **The exponential measure of rate zero is the zero measure.** -/
theorem expMeasure_zero : expMeasure 0 = 0 := by
  have h : gammaPDF 1 0 = 0 := by
    funext x
    simp [gammaPDF, gammaPDFReal, Real.zero_rpow one_ne_zero]
  rw [expMeasure, gammaMeasure, h, withDensity_zero]

/-- **Integrals against a scaled exponential law**: for `k > 0`, `r > 0` and any `g`,
`∫ g(k x) dExp(r)(x) = ∫ g dExp(r / k)`. -/
theorem integral_comp_const_mul_expMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (g : ℝ → E) :
    ∫ x, g (k * x) ∂expMeasure r = ∫ x, g x ∂expMeasure (r / k) := by
  rw [← map_const_mul_expMeasure hk hr]
  exact ((Homeomorph.mulLeft₀ k hk.ne').measurableEmbedding.integral_map g).symm

end ProbabilityTheory
