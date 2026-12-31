/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.RClassification
public import PricedGrammars.Witness.CountableSurvivingLineWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.FirstReturnCrossing
import PricedGrammars.Classical.NonnegKernel.FirstReturnRoot
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.RPositivity

/-!
# A line that does not finish is R-positive

The line with returns of `PricedGrammars.Witness.CountableSurvivingLineWitness` (rules `R_n`,
`R_n → ⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_0⟩ | a` at `(1 − e_n − 2b_n, b_n, b_n, e_n)`,
`e_n = 1/(n+2)²`, `b_n = 2^{−(n+4)}`) has the mean matrix `M(R_n, R_{n+1}) = 1 − e_n`,
`M(R_n, R_0) = b_n`. From `R_0` the climb to `R_n` avoiding `R_0` has mean
`g_n = Π_{k<n}(1 − e_k) = (n+2)/(2(n+1))`, so the first-return series at `R_0` is
`F(z) = Σ_n g_n b_n z^{n+1}`. It is finite below `2`, at most `1/4` at one, and infinite at `2`
(its terms there are `g_n/8 ≥ 1/16`). So it crosses one at a point of `(1, 2)`: the mean matrix is
R-positive at every rule and the local rate lies in `(1/2, 1)`. The law does not finish
(`CountableSkeleton.SurvivingLineWitness.not_isFinishing`): R-positivity does not decide finishing.

## Main definitions

* `CountableSkeleton.SurvivingLineWitness.lineClimbMean` — `g_n = Π_{k<n}(1 − e_k)`.

## Main results

* `CountableSkeleton.SurvivingLineWitness.lineClimbMean_eq` — `g_n = (n+2)/(2(n+1))`.
* `CountableSkeleton.SurvivingLineWitness.coeff_succ_firstReturnSeries_line` — the first-return
  coefficients `g_n b_n`.
* `CountableSkeleton.SurvivingLineWitness.evalENNReal_firstReturnSeries_line_ne_top`,
  `CountableSkeleton.SurvivingLineWitness.evalENNReal_firstReturnSeries_line_two` — the series is
  finite below `2` and infinite at `2`.
* `CountableSkeleton.SurvivingLineWitness.isRPositive_lineLaw` — the mean matrix is R-positive
  at every rule.
* `CountableSkeleton.SurvivingLineWitness.localRate_lineLaw_mem` — `1/2 < ρ_loc < 1` at every
  rule.
* `CountableSkeleton.SurvivingLineWitness.isRPositive_and_not_isFinishing` — R-positive, and the
  law does not finish.

## Modeling decisions

* R-positivity is read through the crossing of the first-return series with one
  (`NonnegKernel.exists_lt_evalENNReal_firstReturnSeries_eq_one`); the local rate is the inverse
  of the crossing point
  (`NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one`).

## Scope

A witness: one grammar with infinitely many rules, at one law. The local rate is bracketed, not
computed.

## Tags

witness, countable skeleton, R-positive, local rate, first return, finishing
-/

@[expose] public section

noncomputable section

open PowerSeries

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SurvivingLineWitness

/-- **The climb mean of the line with returns** `g_n = Π_{k<n}(1 − e_k)`, `e_k` the stop mass: the
mean number of `R_n`-nodes reached from an `R_0`-node along the climb without returning to `R_0`. -/
def lineClimbMean (n : ℕ) : ℝ := ∏ k ∈ Finset.range n, (1 - stopMass k)

/-- **The climb mean of the line with returns** is `g_n = (n+2)/(2(n+1))`. -/
theorem lineClimbMean_eq (n : ℕ) : lineClimbMean n = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp [lineClimbMean]
  | succ n ih =>
    rw [lineClimbMean, Finset.prod_range_succ, ← lineClimbMean, ih, stopMass]
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    field_simp
    ring

theorem half_le_lineClimbMean (n : ℕ) : 1 / 2 ≤ lineClimbMean n := by
  rw [lineClimbMean_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

theorem lineClimbMean_le_one (n : ℕ) : lineClimbMean n ≤ 1 := by
  rw [lineClimbMean_eq, div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem lineClimbMean_pos (n : ℕ) : 0 < lineClimbMean n :=
  lt_of_lt_of_le (by norm_num) (half_le_lineClimbMean n)

/-- The paths of the line with returns from `R_0` avoiding `R_0`: after `n` steps they sit at `R_n`,
with mean `g_n`, the climb mean. -/
theorem taboo_pow_apply_line (n j : ℕ) :
    ((lineSkeleton.meanMatrix lineLaw.rows).taboo {0} ^ n) 0 j =
      if j = n then ENNReal.ofReal (lineClimbMean n) else 0 := by
  induction n generalizing j with
  | zero =>
    rcases eq_or_ne j 0 with rfl | hj
    · rw [pow_zero, NonnegKernel.one_apply_self, if_pos rfl, lineClimbMean,
        Finset.prod_range_zero, ENNReal.ofReal_one]
    · rw [pow_zero, NonnegKernel.one_apply_of_ne (Ne.symm hj), if_neg hj]
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply, tsum_eq_single n fun k hk => by
      rw [ih, if_neg hk, zero_mul], ih, if_pos rfl]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton 0), mul_zero, if_neg (by omega)]
    rw [NonnegKernel.taboo_apply_of_notMem _ (Set.notMem_singleton_iff.2 hj0)]
    rcases eq_or_ne j (n + 1) with rfl | hj
    · rw [meanMatrix_succ, if_pos rfl, ← ENNReal.ofReal_mul (lineClimbMean_pos n).le]
      simp only [lineClimbMean, Finset.prod_range_succ]
    · rw [meanMatrix_of_ne hj hj0, mul_zero, if_neg hj]

/-- **The first-return coefficients of the line with returns at `R_0`**: `g_n b_n` at `n + 1`, `g_n`
the climb mean and `b_n` the branch mass. -/
theorem coeff_succ_firstReturnSeries_line (n : ℕ) :
    coeff (n + 1) ((lineSkeleton.meanMatrix lineLaw.rows).firstReturnSeries 0) =
      ENNReal.ofReal (lineClimbMean n * branchMass n) := by
  rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_succ_firstPassageSeries,
    NonnegKernel.mul_apply, tsum_eq_single n fun j hj => by
      rw [taboo_pow_apply_line, if_neg hj, zero_mul],
    taboo_pow_apply_line, if_pos rfl, meanMatrix_zero,
    ← ENNReal.ofReal_mul (lineClimbMean_pos n).le]

theorem coeff_firstReturnSeries_line_le (m : ℕ) :
    coeff m ((lineSkeleton.meanMatrix lineLaw.rows).firstReturnSeries 0) ≤ 8⁻¹ * 2⁻¹ ^ m := by
  rcases m with _ | n
  · rw [NonnegKernel.firstReturnSeries, NonnegKernel.coeff_zero_firstPassageSeries]
    simp
  · rw [coeff_succ_firstReturnSeries_line]
    have h : lineClimbMean n * branchMass n ≤ (1 / 2) ^ (n + 4) := by
      have := lineClimbMean_le_one n
      have := branchMass_pos n
      unfold branchMass at *
      nlinarith
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, show n + 4 = 3 + (n + 1) by ring, pow_add, ← ENNReal.inv_pow]
    norm_num

/-- **The first-return series of the line with returns at `R_0` is finite below `2`.** -/
theorem evalENNReal_firstReturnSeries_line_ne_top {z : ℝ≥0∞} (hz : z < 2) :
    evalENNReal ((lineSkeleton.meanMatrix lineLaw.rows).firstReturnSeries 0) z ≠ ⊤ := by
  have hq : z * 2⁻¹ < 1 := by
    calc z * 2⁻¹ < 2 * 2⁻¹ := ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hz
      _ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  refine ne_top_of_le_ne_top (b := 8⁻¹ * (1 - z * 2⁻¹)⁻¹) (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq).ne')) ?_
  rw [evalENNReal_apply, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  calc coeff m ((lineSkeleton.meanMatrix lineLaw.rows).firstReturnSeries 0) * z ^ m
      ≤ 8⁻¹ * 2⁻¹ ^ m * z ^ m := mul_le_mul' (coeff_firstReturnSeries_line_le m) le_rfl
    _ = 8⁻¹ * (z * 2⁻¹) ^ m := by ring

/-- **The first-return series of the line with returns at `R_0` is at most `1/4` at one.** -/
theorem evalENNReal_firstReturnSeries_line_one_le :
    evalENNReal ((lineSkeleton.meanMatrix lineLaw.rows).firstReturnSeries 0) 1 ≤ 4⁻¹ := by
  calc _ ≤ ∑' m : ℕ, 8⁻¹ * (2⁻¹ : ℝ≥0∞) ^ m := by
        rw [evalENNReal_apply]
        exact ENNReal.tsum_le_tsum fun m => by
          rw [one_pow, mul_one]; exact coeff_firstReturnSeries_line_le m
    _ = 4⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
          mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **The first-return series of the line with returns at `R_0` is infinite at `2`**: its terms are
`g_n/8 ≥ 1/16`, `g_n` the climb mean. -/
theorem evalENNReal_firstReturnSeries_line_two :
    evalENNReal ((lineSkeleton.meanMatrix lineLaw.rows).firstReturnSeries 0) 2 = ⊤ := by
  rw [evalENNReal_apply, tsum_eq_zero_add' ENNReal.summable]
  refine top_unique (le_add_left ((ENNReal.tsum_const_eq_top_of_ne_zero
    (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 16)).ne').symm.le.trans
    (ENNReal.tsum_le_tsum fun n => ?_)))
  have h0 : 0 ≤ lineClimbMean n * branchMass n :=
    (mul_pos (lineClimbMean_pos n) (branchMass_pos n)).le
  rw [coeff_succ_firstReturnSeries_line, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow
    (by norm_num), ← ENNReal.ofReal_mul h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h8 : branchMass n * 2 ^ (n + 1) = 1 / 8 := by
    unfold branchMass
    rw [show n + 4 = (n + 1) + 3 by ring, pow_add, mul_comm, ← mul_assoc, ← mul_pow]
    norm_num
  have := half_le_lineClimbMean n
  nlinarith

/-- **The mean matrix of the line with returns is R-positive at every rule.** -/
theorem isRPositive_lineLaw (R : ℕ) : (lineSkeleton.meanMatrix lineLaw.rows).IsRPositive R :=
  (isIrreducible_meanMatrix.isRPositive_iff R 0).2
    (NonnegKernel.isRPositive_of_one_lt_evalENNReal_firstReturnSeries
      (fun _ hz => evalENNReal_firstReturnSeries_line_ne_top hz)
      (by rw [evalENNReal_firstReturnSeries_line_two]; exact ENNReal.one_lt_top))

/-- **The local rate of the line with returns lies in `(1/2, 1)`** at every rule. -/
theorem localRate_lineLaw_mem (R : ℕ) :
    2⁻¹ < lineSkeleton.localRate lineLaw.rows R ∧ lineSkeleton.localRate lineLaw.rows R < 1 := by
  obtain ⟨z, w, hzw, hw2, hz, -⟩ := NonnegKernel.exists_lt_evalENNReal_firstReturnSeries_eq_one
    (fun _ hz => evalENNReal_firstReturnSeries_line_ne_top hz)
    (by rw [evalENNReal_firstReturnSeries_line_two]; exact ENNReal.one_lt_top)
  have hz1 : 1 < z := by
    by_contra hle
    have h := (evalENNReal_mono_right _ (not_lt.1 hle)).trans
      evalENNReal_firstReturnSeries_line_one_le
    rw [hz] at h
    exact absurd h (by norm_num)
  rw [localRate_eq, isIrreducible_meanMatrix.convergenceNorm_eq R 0,
    NonnegKernel.convergenceNorm_eq_inv_of_evalENNReal_firstReturnSeries_eq_one hz]
  exact ⟨ENNReal.inv_lt_inv.2 (hzw.trans hw2), ENNReal.inv_lt_one.2 hz1⟩

/-- **R-positivity does not decide finishing**: the mean matrix is R-positive at every rule, and the
law does not finish. Here the grammar and the law are those of the line with returns. -/
theorem isRPositive_and_not_isFinishing :
    (∀ R, (lineSkeleton.meanMatrix lineLaw.rows).IsRPositive R) ∧
      ¬ lineSkeleton.IsFinishing lineLaw.rows :=
  ⟨isRPositive_lineLaw, not_isFinishing⟩

end SurvivingLineWitness

end CountableSkeleton

end PricedGrammars
