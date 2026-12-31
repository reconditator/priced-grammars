/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bertrand's series

The series `Σ_n 1/(n^a (ln n)^b)` converges exactly when `a > 1`, or `a = 1` and `b > 1`. Above
`a = 1` the logarithm is dominated by every power; below it, by every power from the other side;
at `a = 1` Cauchy condensation turns the series into `Σ_k (k ln 2)^{−b}`, a `p`-series.

## Main results

* `Real.summable_one_div_rpow_mul_log_rpow_iff` — for all real `a`, `b`:
  `Summable (fun n : ℕ ↦ 1 / (n^a · (log n)^b)) ↔ 1 < a ∨ (a = 1 ∧ 1 < b)`.
* `Real.summable_one_div_mul_log_rpow_iff` — the case `a = 1`: `Σ 1/(n (ln n)^b)` converges iff
  `b > 1`.

## Modeling decisions

* The terms are real, with Mathlib's conventions at the first two indices (`log 0 = log 1 = 0`,
  division by zero is zero, `0^0 = 1`); finitely many terms do not affect summability, so the
  statement is the classical one.

## Scope

Only the convergence criterion is proved; no value or asymptotic of the sums is claimed, and the
iterated-logarithm scale (`ln ln n`) is not covered.

## References

* J. Bertrand, *Règles sur la convergence des séries*, J. Math. Pures Appl. 7 (1842), 35–54.

## Tags

Bertrand series, logarithm, summability, Cauchy condensation
-/

@[expose] public section

open Filter Asymptotics

namespace Real

/-- The terms of Bertrand's series are nonnegative. -/
theorem one_div_rpow_mul_log_rpow_nonneg (a b : ℝ) (n : ℕ) :
    0 ≤ 1 / ((n : ℝ) ^ a * Real.log n ^ b) :=
  one_div_nonneg.2 (mul_nonneg (rpow_nonneg n.cast_nonneg _)
    (rpow_nonneg (Real.log_natCast_nonneg n) _))

/-- **Bertrand's series at `a = 1`**: `Σ_n 1/(n (ln n)^b)` converges exactly when `b > 1`. -/
theorem summable_one_div_mul_log_rpow_iff {b : ℝ} :
    Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ b)) ↔ 1 < b := by
  -- the condensed series at a nonnegative order
  have hcond : ∀ c : ℝ, 0 ≤ c →
      (Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ c)) ↔ 1 < c) := by
    intro c hc
    rw [← summable_condensed_iff_of_eventually_nonneg]
    · have hk : ∀ k : ℕ, (2 : ℝ) ^ k * (1 / ((((2 ^ k : ℕ) : ℝ)) * Real.log ((2 ^ k : ℕ)) ^ c))
          = (Real.log 2 ^ c)⁻¹ * ((k : ℝ) ^ c)⁻¹ := by
        intro k
        push_cast
        rw [Real.log_pow, mul_rpow (Nat.cast_nonneg k) (Real.log_nonneg one_le_two)]
        have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
        field_simp
      simp_rw [hk]
      rw [summable_mul_left_iff (inv_ne_zero (rpow_pos_of_pos (Real.log_pos one_lt_two) _).ne'),
        summable_nat_rpow_inv]
    · exact Eventually.of_forall fun n => one_div_nonneg.2 (mul_nonneg n.cast_nonneg
        (rpow_nonneg (Real.log_natCast_nonneg n) _))
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast n.le_succ
      have hlog' : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log hn0 hle
      refine one_div_le_one_div_of_le (mul_pos hn0 (rpow_pos_of_pos hlog _)) ?_
      exact mul_le_mul hle (rpow_le_rpow hlog.le hlog' hc) (rpow_pos_of_pos hlog _).le
        (by positivity)
  rcases le_or_gt 0 b with hb | hb
  · exact hcond b hb
  · refine iff_of_false (fun hs => ?_) (by linarith)
    have h1 := (hcond 1 zero_le_one).not.2 (lt_irrefl 1)
    refine h1 (Summable.of_norm_bounded_eventually_nat hs ?_)
    have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [hev, eventually_ge_atTop 1] with n hlog1 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Real.norm_of_nonneg (by simpa using one_div_rpow_mul_log_rpow_nonneg 1 1 n), rpow_one]
    refine one_div_le_one_div_of_le (mul_pos hn0 (rpow_pos_of_pos (by linarith) _)) ?_
    refine mul_le_mul_of_nonneg_left ?_ hn0.le
    calc Real.log n ^ b ≤ Real.log n ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      _ = Real.log n := rpow_one _

/-- **Bertrand's series**: `Σ_n 1/(n^a (ln n)^b)` converges exactly when `a > 1`, or `a = 1`
and `b > 1`. -/
theorem summable_one_div_rpow_mul_log_rpow_iff {a b : ℝ} :
    Summable (fun n : ℕ => 1 / ((n : ℝ) ^ a * Real.log n ^ b)) ↔ 1 < a ∨ (a = 1 ∧ 1 < b) := by
  rcases lt_trichotomy a 1 with ha | rfl | ha
  · refine iff_of_false (fun hs => ?_) (by rintro (h | ⟨h, -⟩) <;> linarith)
    refine Real.not_summable_one_div_natCast (Summable.of_norm_bounded_eventually_nat hs ?_)
    have hlo := (isLittleO_log_rpow_rpow_atTop b (show 0 < 1 - a by linarith)).bound one_pos
    have hlo' := tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hlo', eventually_ge_atTop 2] with n hb hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [one_mul, Real.norm_of_nonneg (rpow_pos_of_pos hlog _).le,
      Real.norm_of_nonneg (rpow_pos_of_pos hn0 _).le] at hb
    rw [Real.norm_of_nonneg (one_div_nonneg.2 hn0.le)]
    refine one_div_le_one_div_of_le (mul_pos (rpow_pos_of_pos hn0 _) (rpow_pos_of_pos hlog _)) ?_
    calc (n : ℝ) ^ a * Real.log n ^ b ≤ (n : ℝ) ^ a * (n : ℝ) ^ (1 - a) :=
          mul_le_mul_of_nonneg_left hb (rpow_pos_of_pos hn0 _).le
      _ = n := by rw [← rpow_add hn0, add_sub_cancel, rpow_one]
  · simp_rw [rpow_one]
    rw [summable_one_div_mul_log_rpow_iff]
    simp
  · refine iff_of_true ?_ (Or.inl ha)
    set c := (a - 1) / 2
    have hc : 0 < c := by simp only [c]; linarith
    have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (a - c)) :=
      summable_one_div_nat_rpow.2 (by simp only [c]; linarith)
    refine Summable.of_norm_bounded_eventually_nat hsum ?_
    have hlo := (isLittleO_log_rpow_rpow_atTop (-b) hc).bound one_pos
    have hlo' := tendsto_natCast_atTop_atTop.eventually hlo
    filter_upwards [hlo', eventually_ge_atTop 2] with n hb hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [one_mul, Real.norm_of_nonneg (rpow_pos_of_pos hlog _).le,
      Real.norm_of_nonneg (rpow_pos_of_pos hn0 _).le] at hb
    rw [Real.norm_of_nonneg (one_div_rpow_mul_log_rpow_nonneg a b n)]
    refine one_div_le_one_div_of_le (rpow_pos_of_pos hn0 _) ?_
    have hinv : (n : ℝ) ^ (-c) ≤ Real.log n ^ b := by
      rw [rpow_neg hn0.le]
      rw [rpow_neg hlog.le] at hb
      calc ((n : ℝ) ^ c)⁻¹ ≤ ((Real.log n ^ b)⁻¹)⁻¹ :=
            inv_anti₀ (inv_pos.2 (rpow_pos_of_pos hlog _)) hb
        _ = Real.log n ^ b := inv_inv _
    calc (n : ℝ) ^ (a - c) = (n : ℝ) ^ a * (n : ℝ) ^ (-c) := by
          rw [← rpow_add hn0, sub_eq_add_neg]
      _ ≤ (n : ℝ) ^ a * Real.log n ^ b :=
          mul_le_mul_of_nonneg_left hinv (rpow_pos_of_pos hn0 _).le

end Real
