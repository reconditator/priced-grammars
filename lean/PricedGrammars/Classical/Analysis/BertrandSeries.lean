/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bertrand series at the logarithmic boundary

The series `Σ_{n ≥ 2} 1/(n·(log n)²)` converges and `Σ_{n ≥ 2} 1/(n·log n)` diverges (Bertrand's
series, by Cauchy condensation), and `Σ_{n ≥ 2} log(n + 1)/n²` converges (a comparison with the
`p`-series at `p = 3/2`). The series are indexed from `n = 2` by writing `n + 2` for `n : ℕ`.

## Main results

* `Real.summable_inv_mul_log_sq_nat_add_two` — `Σ_n 1/((n + 2)·log(n + 2)²)` converges.
* `Real.not_summable_inv_mul_log_nat_add_two` — `Σ_n 1/((n + 2)·log(n + 2))` diverges.
* `Real.summable_log_add_one_div_sq_nat_add_two` — `Σ_n log(n + 3)/(n + 2)²` converges.

## Modeling decisions

* Real-valued series with Mathlib's `Summable`; each term is nonnegative, so summability is
  convergence of the series.

## Scope

* Only the three series above; the general Bertrand criterion `Σ 1/(n·(log n)^p)` for every real
  `p` is not stated.

## References

* J. Bertrand, *Règles sur la convergence des séries*, J. Math. Pures Appl. 7 (1842).

## Tags

Bertrand series, Cauchy condensation, logarithm, summability
-/

@[expose] public section

noncomputable section

namespace Real

/-- `Σ_{n ≥ 2} 1/(n·(log n)²)` converges. -/
theorem summable_inv_mul_log_sq_nat_add_two :
    Summable fun n : ℕ => (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) ^ 2)⁻¹ := by
  set f : ℕ → ℝ := fun n => ((n : ℝ) * Real.log n ^ 2)⁻¹ with hf
  have hcond : Summable fun k : ℕ => (2 : ℝ) ^ k * f (2 ^ k) := by
    have h : (fun k : ℕ => (2 : ℝ) ^ k * f (2 ^ k)) =
        fun k : ℕ => (Real.log 2 ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
      funext k
      simp only [hf, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_pow, mul_inv,
        mul_comm]
    rw [h]
    exact (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  have hsum : Summable f := by
    refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).mp hcond
    · exact Filter.Eventually.of_forall fun n => by simp only [hf, Pi.zero_apply]; positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      simp only [hf]
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hl : 0 < Real.log n := Real.log_pos (by linarith)
      refine inv_anti₀ (by positivity) ?_
      push_cast
      have hl' : Real.log n ≤ Real.log (n + 1) := Real.log_le_log (by linarith) (by linarith)
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ hl.le hl' 2) (by positivity)
        (by linarith)
  have := (summable_nat_add_iff 2).mpr hsum
  simpa [hf] using this

/-- `Σ_{n ≥ 2} 1/(n·log n)` diverges. -/
theorem not_summable_inv_mul_log_nat_add_two :
    ¬ Summable fun n : ℕ => (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))⁻¹ := by
  set f : ℕ → ℝ := fun n => ((n : ℝ) * Real.log n)⁻¹ with hf
  intro hs
  have hsum : Summable f := by
    refine (summable_nat_add_iff 2).mp ?_
    simpa [hf] using hs
  have hcond : Summable fun k : ℕ => (2 : ℝ) ^ k * f (2 ^ k) := by
    refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).mpr hsum
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simp only [hf, Pi.zero_apply]
      exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hn'))
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      simp only [hf]
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hl : 0 < Real.log n := Real.log_pos (by linarith)
      refine inv_anti₀ (by positivity) ?_
      push_cast
      have hl' : Real.log n ≤ Real.log (n + 1) := Real.log_le_log (by linarith) (by linarith)
      exact mul_le_mul (by linarith) hl' hl.le (by linarith)
  have h : (fun k : ℕ => (2 : ℝ) ^ k * f (2 ^ k)) =
      fun k : ℕ => (Real.log 2)⁻¹ * (k : ℝ)⁻¹ := by
    funext k
    simp only [hf, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm]
  rw [h] at hcond
  refine Real.not_summable_natCast_inv ?_
  have := hcond.mul_left (Real.log 2)
  simpa [← mul_assoc, mul_inv_cancel₀ (Real.log_pos one_lt_two).ne'] using this

/-- `Σ_{n ≥ 2} log(n + 1)/n²` converges. -/
theorem summable_log_add_one_div_sq_nat_add_two :
    Summable fun n : ℕ => Real.log ((n : ℝ) + 3) / ((n : ℝ) + 2) ^ 2 := by
  have hp : Summable fun n : ℕ => ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) := by
    have := (summable_nat_add_iff 2).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (Real.log_nonneg (by
    have := n.cast_nonneg (α := ℝ); linarith)) (by positivity)) (fun n => ?_) (hp.mul_left 4)
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog : Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (1 / 2 : ℝ) / (1 / 2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hroot : ((n : ℝ) + 3) ^ (1 / 2 : ℝ) ≤ 2 * ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by
    calc ((n : ℝ) + 3) ^ (1 / 2 : ℝ) ≤ (4 * ((n : ℝ) + 2)) ^ (1 / 2 : ℝ) := by
          gcongr; linarith
      _ = 2 * ((n : ℝ) + 2) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) h2.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num)]
          norm_num
  have hsq : ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  calc Real.log ((n : ℝ) + 3) / ((n : ℝ) + 2) ^ 2
      ≤ (2 * (2 * ((n : ℝ) + 2) ^ (1 / 2 : ℝ))) / ((n : ℝ) + 2) ^ 2 := by
        gcongr
        calc Real.log ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (1 / 2 : ℝ) / (1 / 2) := hlog
          _ = 2 * ((n : ℝ) + 3) ^ (1 / 2 : ℝ) := by ring
          _ ≤ 2 * (2 * ((n : ℝ) + 2) ^ (1 / 2 : ℝ)) := by gcongr
    _ = 4 * ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) := by
        rw [hsq, show ((n : ℝ) + 2) ^ (-(3 / 2 : ℝ)) =
          ((n : ℝ) + 2) ^ (1 / 2 : ℝ) / ((n : ℝ) + 2) ^ (2 : ℝ) by
            rw [← Real.rpow_sub h2]; norm_num]
        ring

end Real
