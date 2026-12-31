/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Matrix.Mul
public import PricedGrammars.Classical.NonnegMatrix.Reachability

/-!
# Reachability within the number of coordinates

For an entrywise nonnegative real matrix on a finite type, reachability in its digraph (a
positive entry of some power of positive exponent, `Matrix.Reachable`) is witnessed by a power
whose exponent is at most the number of coordinates. The bounded reach is built one step at a
time: the positive entries of the next power are the positive entries of the power followed by
a positive entry of the matrix.

## Main results

* `Matrix.pow_succ_apply_pos_iff` — for an entrywise nonnegative matrix, an entry of the next
  power is positive exactly when a positive entry of the power is followed by a positive entry.
* `Matrix.exists_pow_apply_pos_succ_iff` — one more step of the bounded reach: a power with
  exponent between one and `k + 1` has a positive entry `(i, j)` exactly when `A i j` is positive
  or a power with exponent between one and `k` has a positive entry `(i, l)` followed by a
  positive entry `(l, j)`.
* `Matrix.reachable_iff_exists_pow_le_card` — for an entrywise nonnegative matrix on a finite
  type, `i` reaches `j` exactly when an entry `(i, j)` of a power with exponent between one and
  the number of coordinates is positive.

## Modeling decisions

* The matrices are real, entrywise nonnegative (`∀ i j, 0 ≤ A i j`), on a finite type with
  decidable equality; reachability is `Matrix.Reachable` of
  `PricedGrammars.Classical.NonnegMatrix.Reachability`, which asks a path of positive length.

## Scope

* Only the bound by the number of coordinates is stated here; no sharper bound on the exponent
  is given.
* Matrices with negative entries are not treated here.

## Tags

nonnegative matrix, reachability, digraph, matrix power
-/

@[expose] public section

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- For an entrywise nonnegative matrix, the entry `(i, j)` of the power `m + 1` is positive
exactly when some `l` has a positive entry `(i, l)` of the power `m` and a positive entry
`(l, j)`. -/
theorem pow_succ_apply_pos_iff (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j : V) :
    0 < (A ^ (m + 1)) i j ↔ ∃ l, 0 < (A ^ m) i l ∧ 0 < A l j := by
  rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
    fun l _ ↦ mul_nonneg (pow_apply_nonneg hA m i l) (hA l j)]
  constructor
  · rintro ⟨l, -, hl⟩
    exact ⟨l, (pos_and_pos_or_neg_and_neg_of_mul_pos hl).resolve_right
      (fun h ↦ (pow_apply_nonneg hA m i l).not_gt h.1)⟩
  · rintro ⟨l, h1, h2⟩
    exact ⟨l, Finset.mem_univ l, mul_pos h1 h2⟩

/-- One more step in the bounded reach, for an entrywise nonnegative matrix `A`: a power with
exponent between one and `k + 1` has a positive entry `(i, j)` exactly when `A i j` is positive or a
power with exponent between one and `k` has a positive entry `(i, l)` followed by a positive entry
`(l, j)`. -/
theorem exists_pow_apply_pos_succ_iff (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : V) :
    (∃ m, 0 < m ∧ m ≤ k + 1 ∧ 0 < (A ^ m) i j) ↔
      0 < A i j ∨ ∃ l, (∃ m, 0 < m ∧ m ≤ k ∧ 0 < (A ^ m) i l) ∧ 0 < A l j := by
  constructor
  · rintro ⟨m, hm, hmk, h⟩
    match m, hm, hmk, h with
    | 1, _, _, h => exact Or.inl (by rwa [pow_one] at h)
    | m + 2, _, hmk, h =>
      obtain ⟨l, h1, h2⟩ := (pow_succ_apply_pos_iff hA (m + 1) i j).1 h
      exact Or.inr ⟨l, ⟨m + 1, by omega, by omega, h1⟩, h2⟩
  · rintro (h | ⟨l, ⟨m, hm, hmk, h1⟩, h2⟩)
    · exact ⟨1, one_pos, by omega, by rwa [pow_one]⟩
    · exact ⟨m + 1, by omega, by omega, (pow_succ_apply_pos_iff hA m i j).2 ⟨l, h1, h2⟩⟩

/-- **Reachability is witnessed within the number of coordinates.** For an entrywise nonnegative
matrix on a finite type, `i` reaches `j` exactly when the entry `(i, j)` of some power with
exponent between one and the number of coordinates is positive. -/
theorem reachable_iff_exists_pow_le_card (hA : ∀ i j, 0 ≤ A i j) {i j : V} :
    A.Reachable i j ↔ ∃ m, 0 < m ∧ m ≤ Fintype.card V ∧ 0 < (A ^ m) i j := by
  classical
  let P : ℕ → Finset V := fun k ↦
    Finset.univ.filter fun j ↦ ∃ m, 0 < m ∧ m ≤ k ∧ 0 < (A ^ m) i j
  have hP : ∀ k j, j ∈ P k ↔ ∃ m, 0 < m ∧ m ≤ k ∧ 0 < (A ^ m) i j := fun k j ↦ by simp [P]
  have hmono : ∀ k, P k ⊆ P (k + 1) := fun k j hj ↦ by
    obtain ⟨m, h1, h2, h3⟩ := (hP k j).1 hj
    exact (hP _ j).2 ⟨m, h1, by omega, h3⟩
  have hrec : ∀ k j, j ∈ P (k + 1) ↔ 0 < A i j ∨ ∃ l ∈ P k, 0 < A l j := fun k j ↦ by
    rw [hP, exists_pow_apply_pos_succ_iff hA]
    simp only [hP]
  have hstat : ∀ k, P k = P (k + 1) → ∀ m, P (k + m) = P k := by
    intro k hk m
    induction m with
    | zero => rfl
    | succ m ih =>
      ext j
      rw [← add_assoc, hrec, ih, hk, hrec, ← hk]
  have hex : ∃ k ≤ Fintype.card V, P k = P (k + 1) := by
    by_contra hne
    push Not at hne
    have hcard : ∀ k ≤ Fintype.card V + 1, k ≤ (P k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨hmono k, hne k (by omega)⟩)
        have := ih (by omega)
        omega
    have h1 := hcard (Fintype.card V + 1) le_rfl
    have h2 := Finset.card_le_univ (P (Fintype.card V + 1))
    omega
  obtain ⟨k, hk, hkeq⟩ := hex
  have hfix : ∀ m, P (Fintype.card V + m) = P (Fintype.card V) := fun m ↦ by
    have h1 := hstat k hkeq (Fintype.card V - k + m)
    have h2 := hstat k hkeq (Fintype.card V - k)
    rw [show k + (Fintype.card V - k + m) = Fintype.card V + m by omega] at h1
    rw [show k + (Fintype.card V - k) = Fintype.card V by omega] at h2
    rw [h1, h2]
  constructor
  · rintro ⟨m, hm, h⟩
    rw [← hP, ← hfix m, hP]
    exact ⟨m, hm, by omega, h⟩
  · rintro ⟨m, hm, -, h⟩
    exact ⟨m, hm, h⟩

end Matrix
