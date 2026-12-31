/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse

/-!
# Signs of determinants at a subinvariant vector

For a nonnegative matrix `M` with a positive row vector `u`, `u M ≤ u`, the determinant of `1 - M`
and the determinants of `1 - M` with one column replaced by a nonnegative vector are nonnegative. At
a scale `0 ≤ t < 1` the matrix `1 - t M` has the sum of the powers of `t M` for its inverse and a
positive determinant; the statements at `t = 1` are the limits, and no invertibility of `1 - M` is
assumed.

## Main results

* `Matrix.det_one_sub_nonneg_of_vecMul_le` — `0 ≤ det (1 - M)` for `M ≥ 0`, `u > 0`, `u M ≤ u`.
* `Matrix.cramer_one_sub_nonneg_of_vecMul_le` — `0 ≤ cramer (1 - M) b` for `b ≥ 0`, under the same
  hypotheses.
* `Matrix.det_one_sub_smul_pos_of_vecMul_le` — `0 < det (1 - t M)` for `0 ≤ t < 1`, under the same
  hypotheses on `M` and `u`.
* `Matrix.summable_smul_pow_of_vecMul_le` — the powers of `t M` are summable for `0 ≤ t < 1`.

## Modeling decisions

* The matrices are real and indexed by a finite type.
* `Matrix.cramer A b j` is the determinant of `A` with its column `j` replaced by `b`.

## Scope

* No strict positivity is proved at `t = 1`.

## Tags

determinant, Cramer's rule, nonnegative matrix, subinvariant vector
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {M : Matrix n n ℝ} {u : n → ℝ}

/-- The powers of `t M` are summable at a scale `0 ≤ t < 1`, for a nonnegative matrix `M` with a
positive vector `u`, `u M ≤ u`. -/
theorem summable_smul_pow_of_vecMul_le (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 < u i)
    (hle : ∀ j, (u ᵥ* M) j ≤ u j) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (i j : n) :
    Summable fun k : ℕ => ((t • M) ^ k) i j := by
  have hpow : ∀ k : ℕ, ∀ j, (u ᵥ* M ^ k) j ≤ u j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [pow_succ, ← vecMul_vecMul]
      refine le_trans ?_ (hle j)
      simp only [vecMul, dotProduct]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ih l) (hM l j)
  have hnn : ∀ k : ℕ, ∀ i j, 0 ≤ (M ^ k) i j := fun k i j => pow_apply_nonneg hM k i j
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((summable_geometric_of_lt_one h0 h1).mul_right (u j / u i))
  · rw [smul_pow, smul_apply, smul_eq_mul]
    exact mul_nonneg (pow_nonneg h0 k) (hnn k i j)
  · rw [smul_pow, smul_apply, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 k)
    rw [le_div_iff₀ (hu i), mul_comm]
    refine le_trans ?_ (hpow k j)
    exact Finset.single_le_sum (f := fun l => u l * (M ^ k) l j)
      (fun l _ => mul_nonneg (hu l).le (hnn k l j)) (Finset.mem_univ i)

/-- The determinant of `1 - t M` is positive at a scale `0 ≤ t < 1`, for a nonnegative matrix `M`
with a positive vector `u`, `u M ≤ u`. -/
theorem det_one_sub_smul_pos_of_vecMul_le (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 < u i)
    (hle : ∀ j, (u ᵥ* M) j ≤ u j) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    0 < (1 - t • M).det := by
  have hne : ∀ r ∈ Set.Icc 0 t, (1 - r • M).det ≠ 0 := fun r hr =>
    ((isUnit_iff_isUnit_det _).1 (isUnit_one_sub_of_summable_pow_entry
      (summable_smul_pow_of_vecMul_le hM hu hle hr.1 (hr.2.trans_lt h1)))).ne_zero
  have hc : ContinuousOn (fun r : ℝ => (1 - r • M).det) (Set.Icc 0 t) :=
    (Continuous.matrix_det (by fun_prop)).continuousOn
  by_contra hneg
  have hmem : (0 : ℝ) ∈ Set.Icc (1 - t • M).det (1 - (0 : ℝ) • M).det :=
    ⟨not_lt.1 hneg, by simp⟩
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' h0 hc hmem
  exact hne r hr hr0

omit [Fintype n] in
/-- The scaled matrices `1 - t M` tend to `1 - M` as `t` increases to one. -/
theorem tendsto_one_sub_smul (M : Matrix n n ℝ) :
    Tendsto (fun t : ℝ => 1 - t • M) (𝓝[<] 1) (𝓝 (1 - M)) := by
  have h : Continuous fun t : ℝ => 1 - t • M := by fun_prop
  simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds

/-- **The determinant of `1 - M` is nonnegative** for a nonnegative matrix `M` with a positive
vector `u`, `u M ≤ u`. -/
theorem det_one_sub_nonneg_of_vecMul_le (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 < u i)
    (hle : ∀ j, (u ᵥ* M) j ≤ u j) : 0 ≤ (1 - M).det := by
  have hc : Continuous fun A : Matrix n n ℝ => A.det := Continuous.matrix_det continuous_id
  refine ge_of_tendsto ((hc.tendsto _).comp (tendsto_one_sub_smul M)) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
  exact (det_one_sub_smul_pos_of_vecMul_le hM hu hle ht.1.le ht.2).le

/-- **Cramer's numerators are nonnegative** for `1 - M` and a nonnegative right-hand side, for a
nonnegative matrix `M` with a positive vector `u`, `u M ≤ u`. -/
theorem cramer_one_sub_nonneg_of_vecMul_le (hM : ∀ i j, 0 ≤ M i j) (hu : ∀ i, 0 < u i)
    (hle : ∀ j, (u ᵥ* M) j ≤ u j) {b : n → ℝ} (hb : ∀ i, 0 ≤ b i) (j : n) :
    0 ≤ cramer (1 - M) b j := by
  have hc : Continuous fun A : Matrix n n ℝ => cramer A b j := by
    simp only [cramer_apply]
    exact Continuous.matrix_det (continuous_id.matrix_updateCol j continuous_const)
  refine ge_of_tendsto ((hc.tendsto _).comp (tendsto_one_sub_smul M)) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
  have hdet := det_one_sub_smul_pos_of_vecMul_le hM hu hle ht.1.le ht.2
  have hsum := summable_smul_pow_of_vecMul_le hM hu hle ht.1.le ht.2
  have hinv : ∀ i j, 0 ≤ (1 - t • M)⁻¹ i j :=
    inv_one_sub_nonneg (fun i j => mul_nonneg ht.1.le (hM i j)) hsum
  have hadj : cramer (1 - t • M) b = (1 - t • M).det • ((1 - t • M)⁻¹ *ᵥ b) := by
    rw [cramer_eq_adjugate_mulVec, inv_def, smul_mulVec, smul_smul,
      Ring.inverse_eq_inv', mul_inv_cancel₀ hdet.ne', one_smul]
  change 0 ≤ cramer (1 - t • M) b j
  rw [hadj, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hdet.le (Finset.sum_nonneg fun i _ => mul_nonneg (hinv j i) (hb i))

end Matrix
