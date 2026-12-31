/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Powers of a principal block of a nonnegative matrix

For an entrywise-nonnegative real matrix `M` on a finite type and a set `S` of indices, the
zero-padded principal block `blockOn M S` is dominated by `M` power by power, and its powers
are summable entrywise as soon as the powers of `M` are summable on `S`.

## Main results

* `pow_blockOn_le_pow` — for a nonnegative matrix, every power of a principal block is
  dominated entrywise by the same power of the whole matrix.
* `summable_pow_blockOn_of_forall_mem` — for a nonnegative matrix, if the whole matrix's
  powers are summable entrywise on the block's index set, the block's powers are summable
  entrywise at every pair of indices.

## Modeling decisions

* A principal block is `Matrix.blockOn M S`, the `V × V` matrix that agrees with `M` on
  `S × S` and is zero elsewhere, so it lives on the same index type as `M`.
* Nonnegativity is the explicit hypothesis `hM : ∀ i j, 0 ≤ M i j` of each result.

## Scope

* Apart from the transfer of entrywise summability of the powers to a principal block
  (`summable_pow_blockOn_of_forall_mem`), the file is matrix algebra; no spectral-radius statement
  is drawn from summability in this module.

## Tags

principal submatrix, block, nonnegative matrix, matrix powers, summability
-/

@[expose] public section

open scoped Topology

open Filter Matrix

namespace Matrix

variable {V : Type*} [Fintype V]

/-! ### Blocks, powers and paths -/

/-- A power of a principal block is dominated entrywise by the same power of the matrix, for a
matrix with nonnegative entries. -/
theorem pow_blockOn_le_pow [DecidableEq V] {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (S : Set V) :
    ∀ (k : ℕ) (i j : V), ((blockOn M S) ^ k) i j ≤ (M ^ k) i j := by
  intro k
  induction k with
  | zero => intro i j; rw [pow_zero, pow_zero]
  | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun w _ => ?_
      exact mul_le_mul (ih i w) (blockOn_le hM S w j)
        (blockOn_nonneg hM S w j) (Matrix.pow_apply_nonneg hM k i w)

/-- **The powers of a principal block are summable entrywise as soon as the whole matrix's powers
are summable on the block's index set**, for an entrywise nonnegative matrix. Off the set the powers
of the block vanish from the first one on, so only the entries inside the set carry any content, and
there the block's powers are dominated by the whole matrix's. -/
theorem summable_pow_blockOn_of_forall_mem [DecidableEq V] {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (S : Set V)
    (h : ∀ i ∈ S, ∀ j ∈ S, Summable fun k : ℕ => (M ^ k) i j) (i j : V) :
    Summable fun k : ℕ => ((Matrix.blockOn M S) ^ k) i j := by
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · refine Summable.of_nonneg_of_le
        (fun k => Matrix.pow_apply_nonneg (Matrix.blockOn_nonneg hM S) k i j)
        (fun k => pow_blockOn_le_pow hM S k i j) (h i hi j hj)
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hk)
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun U _ => by
        rw [Matrix.blockOn_of_notMem_right hj, mul_zero]
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hk)
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun U _ => by
      rw [Matrix.blockOn_of_notMem_left hi, zero_mul]

variable {sc : ℝ} {yc : V → ℝ}

variable {ι : Type*} (C : ι → Set V)

end Matrix
