/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth

/-!
# Subexponential sequences have exponential growth zero

A sequence in `[0, ∞]` that is eventually a positive real `v n` with `ln (v n) / n → 0` (a
polynomial, or any sequence between two polynomials) has upper exponential growth
`ExpGrowth.expGrowthSup` equal to zero.

## Main results

* `ExpGrowth.expGrowthSup_eq_zero_of_tendsto_log_div` — if eventually `u n = v n > 0` and
  `ln (v n) / n → 0`, then `expGrowthSup u = 0`.

## Modeling decisions

* The sequence is read in `ℝ≥0∞` through `ENNReal.ofReal` of a real sequence, the form in which
  the logarithm `ENNReal.log` agrees with `Real.log`.

## Scope

Only the upper growth is treated; the lower growth `expGrowthInf` is not stated.

## Tags

exponential growth, logarithm, subexponential
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace ExpGrowth

/-- **A sequence of subexponential logarithm has exponential growth zero**: if `u n = v n > 0`
eventually and `ln (v n) / n → 0`, then `expGrowthSup u = 0`. -/
theorem expGrowthSup_eq_zero_of_tendsto_log_div {u : ℕ → ℝ≥0∞} {v : ℕ → ℝ}
    (hv : ∀ᶠ n in atTop, 0 < v n ∧ u n = ENNReal.ofReal (v n))
    (h : Tendsto (fun n : ℕ => Real.log (v n) / n) atTop (𝓝 0)) :
    expGrowthSup u = 0 := by
  have hcongr : (fun n : ℕ => ENNReal.log (u n) / (n : EReal)) =ᶠ[atTop]
      fun n : ℕ => ((Real.log (v n) / n : ℝ) : EReal) := by
    filter_upwards [hv] with n hn
    rw [hn.2, ENNReal.log_ofReal_of_pos hn.1, EReal.coe_div]
    rfl
  rw [expGrowthSup, limsup_congr hcongr]
  have ht : Tendsto (fun n : ℕ => ((Real.log (v n) / n : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp h
  rw [ht.limsup_eq]
  rfl

end ExpGrowth
