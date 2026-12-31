/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.NeumannAgreement
public import PricedGrammars.Classical.NonnegKernel.Riesz

/-!
# Witness: excessive vectors at each index that do not glue

The kernel of the Jordan block `[[1, 1], [0, 1]]` on two indices has every diagonal return
`K^n(i, i) = 1 ≤ 1`, so at each index separately the return means are bounded by one; yet no single
vector finite and positive at both indices is excessive, since `(K y)(0) = y(0) + y(1)`. Bounds on
the return means obtained index by index (or class by class) therefore need not come from one global
excessive vector.

## Main definitions

* `NonnegKernel.jordanBlockTwo` — the kernel `[[1, 1], [0, 1]]` on `Fin 2`.

## Main results

* `NonnegKernel.pow_jordanBlockTwo` — `K^n = [[1, n], [0, 1]]`.
* `NonnegKernel.pow_jordanBlockTwo_apply_self_le_one` — `K^n(i, i) ≤ 1` at both indices and every
  `n`.
* `NonnegKernel.not_exists_isExcessive_jordanBlockTwo` — no `y` with `0 < y i < ∞` at both indices
  has `K y ≤ y`.
* `NonnegKernel.jordanBlockTwo_witness` — the two facts together.

## Modeling decisions

* The kernel is `NonnegKernel.ofMatrix` of the real matrix `!![1, 1; 0, 1]`, so its powers are
  the matrix powers read in `[0, ∞]` (`NonnegKernel.ofMatrix_pow`).

## Scope

A witness only: one kernel on two indices; nothing general is claimed.

## Tags

witness, nonnegative kernel, excessive function, Jordan block, return means
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

/-- **The Jordan block kernel** `[[1, 1], [0, 1]]` on two indices: index `0` returns to itself
with mean one and reaches index `1` with mean one; index `1` returns to itself with mean one. -/
def jordanBlockTwo : NonnegKernel (Fin 2) := ofMatrix !![1, 1; 0, 1]

/-- The powers of the Jordan block: `K^n = [[1, n], [0, 1]]`. -/
theorem pow_jordanBlockTwo (n : ℕ) :
    jordanBlockTwo ^ n = ofMatrix !![1, (n : ℝ); 0, 1] := by
  have hnn : ∀ i j, (0 : ℝ) ≤ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  rw [jordanBlockTwo, ofMatrix_pow hnn]
  congr 1
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- **Every diagonal return mean is at most one**: `K^n(i, i) ≤ 1` at both indices. -/
theorem pow_jordanBlockTwo_apply_self_le_one (n : ℕ) (i : Fin 2) :
    (jordanBlockTwo ^ n) i i ≤ 1 := by
  rw [pow_jordanBlockTwo, ofMatrix_apply]
  fin_cases i <;> simp

/-- **No single excessive vector**: no `y` finite and positive at both indices has `K y ≤ y`. -/
theorem not_exists_isExcessive_jordanBlockTwo :
    ¬∃ y : Fin 2 → ℝ≥0∞, (∀ i, 0 < y i ∧ y i ≠ ⊤) ∧ jordanBlockTwo.IsExcessive y := by
  rintro ⟨y, hy, hexc⟩
  have h0 := hexc 0
  rw [smul_apply, tsum_fintype, Fin.sum_univ_two] at h0
  simp only [jordanBlockTwo, ofMatrix_apply] at h0
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, ENNReal.ofReal_one,
    one_mul] at h0
  have h1 : y 0 + y 1 ≤ y 0 + 0 := by rwa [add_zero]
  exact (hy 1).1.ne' ((ENNReal.add_le_add_iff_left (hy 0).2).mp h1 |>.antisymm zero_le)

/-- **The Jordan block witness**: every diagonal return mean is at most one, and no vector finite
and positive at both indices is excessive. -/
theorem jordanBlockTwo_witness :
    (∀ n i, (jordanBlockTwo ^ n) i i ≤ 1) ∧
      ¬∃ y : Fin 2 → ℝ≥0∞, (∀ i, 0 < y i ∧ y i ≠ ⊤) ∧ jordanBlockTwo.IsExcessive y :=
  ⟨pow_jordanBlockTwo_apply_self_le_one, not_exists_isExcessive_jordanBlockTwo⟩

end NonnegKernel

end
