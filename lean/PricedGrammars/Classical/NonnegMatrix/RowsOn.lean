/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers

/-!
# The matrix on a set of indices

A matrix cut down to the rows of a set of indices, and in particular to an index and the indices it
reaches. On a closed set, one that no nonzero entry of the matrix leaves, the cut matrix has the
same powers on those rows, and it is the block on the set.

## Main definitions

* `rowsOn` — the matrix with the rows outside a set zero.
* `reachedMatrix` — the matrix on an index and the indices it reaches.

## Main results

* `rowsOn_pow_apply`, `reachedMatrix_pow_apply`: the powers on a closed set.
* `rowsOn_eq_blockOn`, `reachedMatrix_eq_blockOn`: the cut matrix is the block.
* `smul_reachedMatrix_pow_pos_iff`: walks may be read on the indices reached.

## Modeling decisions

* The indices reached are the finset `reachFinset`, which holds the start. The statements on
  `reachedMatrix` assume a matrix with nonnegative entries.

## Scope

* No radius and no law is treated.

## Tags

nonnegative matrix, closed set, reachability
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix cut down to the rows of `U`: the rows outside `U` are zero. -/
noncomputable def rowsOn (M : Matrix V V ℝ) (U : Finset V) : Matrix V V ℝ :=
  fun R S => if R ∈ U then M R S else 0

omit [Fintype V] in
/-- On a row of `U` the cut matrix is the matrix. -/
theorem rowsOn_apply_of_mem {M : Matrix V V ℝ} {U : Finset V} {R : V} (h : R ∈ U) (S : V) :
    rowsOn M U R S = M R S := if_pos h

omit [Fintype V] in
/-- A row outside `U` of the cut matrix is zero. -/
theorem rowsOn_apply_of_notMem {M : Matrix V V ℝ} {U : Finset V} {R : V} (h : R ∉ U) (S : V) :
    rowsOn M U R S = 0 := if_neg h

omit [Fintype V] in
/-- The cut of a nonnegative matrix is nonnegative. -/
theorem rowsOn_nonneg {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (U : Finset V) :
    ∀ i j, 0 ≤ rowsOn M U i j := fun i j => by
  by_cases h : i ∈ U
  · rw [rowsOn_apply_of_mem h]
    exact hM i j
  · rw [rowsOn_apply_of_notMem h]

/-- On the rows of a closed set the powers of the cut matrix are those of the matrix. -/
theorem rowsOn_pow_apply {M : Matrix V V ℝ} {U : Finset V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) (n : ℕ) :
    ∀ R ∈ U, ∀ S, (rowsOn M U ^ n) R S = (M ^ n) R S := by
  induction n with
  | zero =>
    intro R _ S
    rw [pow_zero, pow_zero]
  | succ n ih =>
    intro R hR S
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [rowsOn_apply_of_mem hR]
    by_cases hT : T ∈ U
    · rw [ih T hT]
    · rw [hcl R hR T hT, zero_mul, zero_mul]

/-- The matrix cut down to `R₀` and the indices it reaches: the rows of every other index are
zero. -/
noncomputable def reachedMatrix (M : Matrix V V ℝ) (R₀ : V) : Matrix V V ℝ :=
  rowsOn M (M.reachFinset R₀)

/-- An index and the indices it reaches form a closed set, for a nonnegative matrix. -/
theorem reachFinset_closed {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (R₀ : V) :
    ∀ R ∈ M.reachFinset R₀, ∀ S, S ∉ M.reachFinset R₀ → M R S = 0 := by
  intro R hR S hS
  by_contra h
  have hpos : 0 < M R S := lt_of_le_of_ne (hM R S) (Ne.symm h)
  have h1 : M.reachFinset R ⊆ M.reachFinset R₀ := by
    rcases Matrix.mem_reachFinset.1 hR with rfl | hr
    · exact subset_rfl
    · exact Matrix.reachFinset_subset_of_reachable hM hr
  exact hS (h1 (Matrix.reachFinset_subset_of_apply_pos hM hpos
    (Matrix.mem_reachFinset.2 (Or.inl rfl))))

/-- On the rows of `R₀` and of the indices it reaches, the powers of the cut matrix are those of the
matrix, for a nonnegative matrix. -/
theorem reachedMatrix_pow_apply {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (R₀ : V) (n : ℕ) :
    ∀ R ∈ M.reachFinset R₀, ∀ S, (reachedMatrix M R₀ ^ n) R S = (M ^ n) R S :=
  rowsOn_pow_apply (reachFinset_closed hM R₀) n

/-! ### Row vectors on the indices reached -/

/-- For a row vector carried by `R` and the indices it reaches, `x M ^ n` is `ρ ^ n` times `x`
against the `n`-th power of the matrix on those indices divided by `ρ`. Here `M` is nonnegative and
`ρ > 0`. -/
theorem vecMul_pow_eq_smul_reachedMatrix {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {R : V} {ρ : ℝ}
    (hρ : 0 < ρ) {x : V → ℝ} (hx : ∀ S, x S ≠ 0 → S ∈ M.reachFinset R) (n : ℕ) :
    x ᵥ* M ^ n = ρ ^ n • (x ᵥ* (ρ⁻¹ • reachedMatrix M R) ^ n) := by
  funext T
  rw [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, Matrix.vecMul, dotProduct, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : x S = 0
  · rw [hS, zero_mul, zero_mul, mul_zero]
  · rw [inv_smul_pow_apply, reachedMatrix_pow_apply hM R n S (hx S hS)]
    field_simp [(pow_pos hρ n).ne']

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}

omit [Fintype V] in
/-- Cutting down to a closed set of indices is taking the block on it. -/
theorem rowsOn_eq_blockOn {U : Finset V} (hU : ∀ R ∈ U, ∀ S, S ∉ U → M R S = 0) :
    rowsOn M U = M.blockOn (U : Set V) := by
  ext R S
  by_cases hR : R ∈ U
  · rw [rowsOn_apply_of_mem hR]
    by_cases hS : S ∈ U
    · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hR) (Finset.mem_coe.2 hS)]
    · rw [Matrix.blockOn_of_notMem_right fun h => hS (Finset.mem_coe.1 h), hU R hR S hS]
  · rw [rowsOn_apply_of_notMem hR, Matrix.blockOn_of_notMem_left fun h => hR (Finset.mem_coe.1 h)]

/-- The matrix cut down to an index and the indices it reaches is the block on those indices, for a
nonnegative matrix. -/
theorem reachedMatrix_eq_blockOn (hM : ∀ i j, 0 ≤ M i j) (R : V) :
    reachedMatrix M R = M.blockOn (M.reachFinset R : Set V) :=
  rowsOn_eq_blockOn (reachFinset_closed hM R)

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} {R : V}

/-! ### The indices reached -/

/-- The indices reached from `R`, with `R`, form a closed set of every multiple of the matrix, for a
nonnegative matrix. -/
theorem smul_reachFinset_closed (hM : ∀ i j, 0 ≤ M i j) (c : ℝ) (R : V) :
    ∀ T ∈ (M.reachFinset R : Set V), ∀ S, S ∉ (M.reachFinset R : Set V) → (c • M) T S = 0 :=
  fun T hT S hS => by
    rw [Matrix.smul_apply, reachFinset_closed hM R T hT S hS, smul_zero]

/-- A multiple of the matrix on the indices reached is the block of that multiple of the matrix, for
a nonnegative matrix. -/
theorem smul_reachedMatrix (hM : ∀ i j, 0 ≤ M i j) (c : ℝ) (R : V) :
    c • reachedMatrix M R = (c • M).blockOn (M.reachFinset R : Set V) := by
  rw [reachedMatrix_eq_blockOn hM, blockOn_smul]

/-- Walks may be read on the indices reached: a power of the matrix on them, divided by a rate, is
positive where the power of the matrix is. Here `M` is nonnegative, `ρ > 0` and the walk starts at
an index reached. -/
theorem smul_reachedMatrix_pow_pos_iff (hM : ∀ i j, 0 ≤ M i j) {ρ : ℝ} (hρ : 0 < ρ) {S : V}
    (hS : S ∈ M.reachFinset R) (n : ℕ) (T : V) :
    0 < ((ρ⁻¹ • reachedMatrix M R) ^ n) S T ↔ 0 < (M ^ n) S T := by
  rw [inv_smul_pow_apply, div_pos_iff_of_pos_right (pow_pos hρ n),
    reachedMatrix_pow_apply hM R n S hS]

/-- A walk from an index reached ends in an index reached, for a nonnegative matrix. -/
theorem mem_reachFinset_of_pow_pos (hM : ∀ i j, 0 ≤ M i j) {S T : V} (hS : S ∈ M.reachFinset R)
    {n : ℕ} (h : 0 < (M ^ n) S T) : T ∈ M.reachFinset R := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Matrix.one_apply] at h
    by_cases e : S = T
    · exact e ▸ hS
    · rw [if_neg e] at h; exact absurd h (lt_irrefl 0)
  · exact Finset.mem_coe.1 (mem_of_reachable_of_closed hM (fun T hT X hX =>
      reachFinset_closed hM R T hT X hX) (Finset.mem_coe.2 hS) ⟨n, hn, h⟩)

end

end Matrix
