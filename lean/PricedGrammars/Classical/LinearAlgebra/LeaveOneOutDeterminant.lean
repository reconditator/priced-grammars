/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Determinants with averaged rows

A row of a real square matrix is an average of finitely many vectors, with weights of total `v`.
Taking one unit of weight off one of the vectors, that vector drawn in proportion to its weight,
changes the row; averaged over the draw the determinant does not change, provided `v` is neither `0`
nor `1`.

## Main results

* `Matrix.sum_mul_det_updateRow_leaveOneOut` — the average of the determinants over the row with
  one unit of weight taken off, for a total weight other than `0` and `1`.
* `Matrix.det_eq_of_row_of_col_eq_single` — two matrices that differ in one row and have the same
  unit column at that row's index have the same determinant.

## Modeling decisions

* The matrices are real and indexed by a finite type; the weights are real numbers of any sign.

## Scope

* The first result excludes a total weight of `1`, where one unit less leaves no average; the second
  result serves there when the column of the row's index is a unit column.

## Tags

determinant, averaged row, leave one out
-/

@[expose] public section

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Leaving one unit out of an averaged row**: let the row `R` be `κ` plus the average of the
vectors `b i` at weights `w i` of total `v`, `v` neither `0` nor `1`. With one unit of weight taken
off `b i`, the determinants of the changed matrices, multiplied by `w i`, sum to `v` times the
determinant. -/
theorem sum_mul_det_updateRow_leaveOneOut {ι : Type*} (A : Matrix n n ℝ) (R : n) (κ : n → ℝ)
    (s : Finset ι) (w : ι → ℝ) (b : ι → n → ℝ) {v : ℝ} (hv : ∑ i ∈ s, w i = v) (h0 : v ≠ 0)
    (h1 : v ≠ 1) :
    ∑ i ∈ s, w i * (A.updateRow R (κ + (v - 1)⁻¹ • (∑ j ∈ s, w j • b j - b i))).det =
      v * (A.updateRow R (κ + v⁻¹ • ∑ j ∈ s, w j • b j)).det := by
  let L : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun r => (A.updateRow R r).det
      map_add' := fun x y => det_updateRow_add A R x y
      map_smul' := fun c x => det_updateRow_smul A R c x }
  change ∑ i ∈ s, w i * L (κ + (v - 1)⁻¹ • (∑ j ∈ s, w j • b j - b i)) =
    v * L (κ + v⁻¹ • ∑ j ∈ s, w j • b j)
  have hB : ∑ i ∈ s, w i * L (b i) = L (∑ j ∈ s, w j • b j) := by simp
  simp only [map_add, map_smul, map_sub, smul_eq_mul]
  have h1' : v - 1 ≠ 0 := sub_ne_zero.2 h1
  calc ∑ i ∈ s, w i * (L κ + (v - 1)⁻¹ * (L (∑ j ∈ s, w j • b j) - L (b i)))
      = (∑ i ∈ s, w i) * (L κ + (v - 1)⁻¹ * L (∑ j ∈ s, w j • b j)) -
          (v - 1)⁻¹ * ∑ i ∈ s, w i * L (b i) := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [hv, hB]
        field_simp
        ring

/-- Two matrices that differ in the row `R` only, and whose columns `R` are both the unit vector at
`R`, have the same determinant. -/
theorem det_eq_of_row_of_col_eq_single {A B : Matrix n n ℝ} {R : n}
    (hrow : ∀ T, T ≠ R → A T = B T) (hA : ∀ T, A T R = Pi.single (M := fun _ => ℝ) R 1 T)
    (hB : ∀ T, B T R = Pi.single (M := fun _ => ℝ) R 1 T) : A.det = B.det := by
  have hAB : B.updateRow R (A R) = A := by
    ext T S
    by_cases hT : T = R
    · subst hT
      simp
    · rw [updateRow_ne hT, hrow T hT]
  have h0 : (B.updateRow R (A R - B R)).det = 0 := by
    refine det_eq_zero_of_column_eq_zero R fun T => ?_
    by_cases hT : T = R
    · subst hT
      rw [updateRow_self, Pi.sub_apply, hA, hB, sub_self]
    · rw [updateRow_ne hT, hB, Pi.single_eq_of_ne hT]
  have hsplit := det_updateRow_add B R (A R - B R) (B R)
  rwa [sub_add_cancel, hAB, h0, zero_add, updateRow_eq_self] at hsplit

end Matrix
