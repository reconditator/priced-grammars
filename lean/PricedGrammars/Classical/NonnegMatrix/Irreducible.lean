/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.Reachability


/-!
# Irreducibility and the Neumann prefix

mathlib defines `Matrix.IsIrreducible` and characterizes it, for a matrix with
nonnegative entries, by `∀ i j, ∃ k > 0, 0 < (A ^ k) i j`
(`Matrix.isIrreducible_iff_exists_pow_pos`), with one exponent per pair. This file supplies a
**single** matrix good for all pairs at once, entrywise positive and commuting with `A`, as the
Perron arguments of this library use it: the **Neumann prefix** `Σ_{k<m} A^k` for one `m`. It
plays the role of the textbook device `(I + A)^{card n − 1} > 0`.

## Main definitions

* `Matrix.neumannPrefix A m` — the partial sum `Σ_{k<m} A^k`.

## Main results

* `Matrix.neumannPrefix_succ`, `Matrix.mul_neumannPrefix`,
  `Matrix.neumannPrefix_comm` — algebraic identities, valid for every real square matrix;
  in particular `A` commutes with each of its Neumann prefixes.
* `Matrix.exists_neumannPrefix_pos`, `Matrix.IsIrreducible.exists_neumannPrefix_pos` —
  **all-pairs positivity**: for `A ≥ 0` with `∀ i j, ∃ k, 0 < (A ^ k) i j` (in particular for
  an irreducible `A`), some Neumann prefix of `A` with `m > 0` is entrywise strictly positive.
* `Matrix.mulVec_pos` — a strictly positive matrix maps a nonnegative vector with a positive
  coordinate into the open cone.
* `Matrix.isIrreducible_of_le` — irreducibility transports upward along
  entrywise domination.
* `Matrix.exists_pow_apply_pos_of_isIrreducible` — no power of an irreducible
  matrix has a zero row.

## Modeling decisions

* Matrices are real and square over a finite index type; nonnegativity is pointwise
  (`∀ i j, 0 ≤ A i j`), and irreducibility is mathlib's `Matrix.IsIrreducible`, which includes
  nonnegativity.
* `Matrix.neumannPrefix A m` is the finite sum `Σ_{k<m} A^k` (with `A^0 = 1`), so it is defined
  without any convergence hypothesis.

## Scope

* The exponent `m` of `Matrix.exists_neumannPrefix_pos` is only asserted to exist; no bound on
  it (such as `card n`) is claimed here.
* No statement about the full Neumann series or the spectral radius is made in this module.

## References

R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., CUP 2013, §8.2.

## Tags

irreducible matrix, Neumann series, nonnegative matrix

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The Neumann prefix -/

/-- The **Neumann prefix** `Σ_{k<m} A^k`, the partial sum of the Neumann series. For an irreducible
`A` it is entrywise positive for some `m` (`Matrix.IsIrreducible.exists_neumannPrefix_pos`), and it
always commutes with `A`. -/
noncomputable def neumannPrefix (A : Matrix n n ℝ) (m : ℕ) : Matrix n n ℝ :=
  ∑ k ∈ Finset.range m, A ^ k

/-- The entries of a Neumann prefix are the partial sums of the entries of the
powers. -/
theorem neumannPrefix_apply (A : Matrix n n ℝ) (m : ℕ) (i j : n) :
    neumannPrefix A m i j = ∑ k ∈ Finset.range m, (A ^ k) i j := by
  simp [neumannPrefix, Matrix.sum_apply]

/-- A Neumann prefix of a nonnegative matrix is nonnegative. -/
theorem neumannPrefix_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (m : ℕ)
    (i j : n) : 0 ≤ neumannPrefix A m i j := by
  rw [neumannPrefix_apply]
  exact Finset.sum_nonneg fun k _ => Matrix.pow_apply_nonneg hA k i j

/-- The Neumann prefix acts on a vector as the sum of the actions of the powers. -/
theorem neumannPrefix_mulVec (A : Matrix n n ℝ) (m : ℕ) (x : n → ℝ) (i : n) :
    (neumannPrefix A m *ᵥ x) i = ∑ k ∈ Finset.range m, ((A ^ k) *ᵥ x) i := by
  rw [neumannPrefix, Matrix.sum_mulVec, Finset.sum_apply]

/-- Multiplying the prefix by `A` shifts the exponent range. -/
theorem mul_neumannPrefix_eq (A : Matrix n n ℝ) (m : ℕ) :
    A * neumannPrefix A m = ∑ k ∈ Finset.range m, A ^ (k + 1) := by
  rw [neumannPrefix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => (pow_succ' A k).symm

/-- `Σ_{k<m+1} A^k = 1 + A·(Σ_{k<m} A^k)`. -/
theorem neumannPrefix_succ (A : Matrix n n ℝ) (m : ℕ) :
    neumannPrefix A (m + 1) = 1 + A * neumannPrefix A m := by
  rw [mul_neumannPrefix_eq, neumannPrefix, Finset.sum_range_succ' (fun k => A ^ k) m,
    pow_zero]
  abel

/-- `A·(Σ_{k<m} A^k) = (Σ_{k<m} A^k) − 1 + A^m`: the algebraic identity behind
the Collatz–Wielandt step. -/
theorem mul_neumannPrefix (A : Matrix n n ℝ) (m : ℕ) :
    A * neumannPrefix A m = neumannPrefix A m - 1 + A ^ m := by
  have h2 : ∑ k ∈ Finset.range (m + 1), A ^ k
      = (∑ k ∈ Finset.range m, A ^ (k + 1)) + A ^ 0 := Finset.sum_range_succ' _ m
  have h3 : ∑ k ∈ Finset.range (m + 1), A ^ k = neumannPrefix A m + A ^ m := by
    rw [neumannPrefix, Finset.sum_range_succ]
  have h4 : (∑ k ∈ Finset.range m, A ^ (k + 1)) + 1 = neumannPrefix A m + A ^ m := by
    rw [← h3, h2, pow_zero]
  rw [mul_neumannPrefix_eq, eq_sub_of_add_eq h4]
  abel

/-- **`A` commutes with each of its Neumann prefixes.** -/
theorem neumannPrefix_comm (A : Matrix n n ℝ) (m : ℕ) :
    A * neumannPrefix A m = neumannPrefix A m * A := by
  rw [neumannPrefix, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [← pow_succ', ← pow_succ]

/-- The vector form of `Matrix.neumannPrefix_comm`. -/
theorem mulVec_neumannPrefix_comm (A : Matrix n n ℝ) (m : ℕ) (x : n → ℝ) :
    A *ᵥ (neumannPrefix A m *ᵥ x) = neumannPrefix A m *ᵥ (A *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, neumannPrefix_comm]

/-! ## Positivity from irreducibility -/

/-- **All-pairs positivity of a Neumann prefix.** Irreducibility supplies, for each ordered pair, an
exponent `K i j` with `0 < (A ^ K i j) i j`; taking `m` past the largest of those finitely many
exponents makes *every* entry of `Σ_{k<m} A^k` positive. Here `A` is entrywise nonnegative.

The exponent `m` is only asserted to exist; no bound on path length is used or claimed. -/
theorem exists_neumannPrefix_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hirr : ∀ i j, ∃ k, 0 < (A ^ k) i j) :
    ∃ m : ℕ, 0 < m ∧ ∀ i j, 0 < neumannPrefix A m i j := by
  classical
  choose K hK using hirr
  refine ⟨(Finset.univ.sup fun p : n × n => K p.1 p.2) + 1, Nat.succ_pos _, fun i j => ?_⟩
  rw [neumannPrefix_apply]
  refine Finset.sum_pos' (fun k _ => Matrix.pow_apply_nonneg hA k i j) ⟨K i j, ?_, hK i j⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.le_sup (f := fun p : n × n => K p.1 p.2) (Finset.mem_univ (i, j))))

/-- **All-pairs positivity, from `Matrix.IsIrreducible`.** -/
theorem IsIrreducible.exists_neumannPrefix_pos {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) :
    ∃ m : ℕ, 0 < m ∧ ∀ i j, 0 < neumannPrefix A m i j :=
  Matrix.exists_neumannPrefix_pos hirr.nonneg hirr.exists_pow_pos

omit [DecidableEq n] in
/-- A strictly positive matrix maps a nonzero vector of the nonnegative cone
into the *open* cone. -/
theorem mulVec_pos {P : Matrix n n ℝ} (hP : ∀ i j, 0 < P i j) {x : n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx₀ : ∃ j, 0 < x j) (i : n) : 0 < (P *ᵥ x) i := by
  obtain ⟨j₀, hj₀⟩ := hx₀
  rw [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hP i j).le (hx j))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hP i j₀) hj₀⟩

/-! ## Transport along entrywise domination -/

omit [Fintype n] [DecidableEq n] in
/-- **Irreducibility transports upward along entrywise domination.** The
positive pattern of `B` contains that of `A`, so every power that connected a
pair for `A` still connects it for `B`. -/
theorem isIrreducible_of_le [Finite n] {A B : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.IsIrreducible B := by
  classical
  have : Fintype n := Fintype.ofFinite n
  have hA : ∀ i j, 0 ≤ A i j := hirr.nonneg
  have hB : ∀ i j, 0 ≤ B i j := fun i j => (hA i j).trans (hAB i j)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hB]
  intro i j
  obtain ⟨k, hk0, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA).mp hirr i j
  exact ⟨k, hk0, lt_of_lt_of_le hk (pow_apply_le_of_entrywise_le hA hAB k i j)⟩

/-- **No power of an irreducible matrix has a zero row.** Every coordinate lies on a closed
walk, so no row of the matrix itself vanishes, and a nonzero row composes forward. -/
theorem exists_pow_apply_pos_of_isIrreducible {A : Matrix n n ℝ}
    (hirr : Matrix.IsIrreducible A) (R : n) (k : ℕ) : ∃ T, 0 < (A ^ k) R T := by
  have hrow : ∀ T : n, ∃ S, 0 < A T S := by
    intro T
    obtain ⟨j, hj0, hj⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr T T
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ', Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg fun S _ =>
      mul_nonneg (hirr.nonneg T S) (Matrix.pow_apply_nonneg hirr.nonneg j S T)] at hj
    obtain ⟨S, -, hS⟩ := hj
    refine ⟨S, ?_⟩
    rcases (hirr.nonneg T S).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hS
      exact absurd hS (lt_irrefl 0)
  induction k with
  | zero => exact ⟨R, by simp⟩
  | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨S, hS⟩ := hrow T
      refine ⟨S, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun T' _ =>
          mul_nonneg (Matrix.pow_apply_nonneg hirr.nonneg k R T') (hirr.nonneg T' S))
        ⟨T, Finset.mem_univ T, mul_pos hT hS⟩

end Matrix
