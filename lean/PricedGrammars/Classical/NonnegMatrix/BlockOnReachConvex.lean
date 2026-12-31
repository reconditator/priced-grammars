/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.Classical.NonnegMatrix.WalkDecomposition

/-!
# Blocks on reach-convex sets of indices

A set of indices is reach-convex when it holds every index on a walk between two of its indices.
Between indices of such a set, the powers of the block of a nonnegative matrix on the set are those
of the matrix. The indices between two given indices form such a set.

## Main definitions

* `IsReachConvex` — a set that holds every index between two of its indices.
* `between` — the indices between `R` and `S`.

## Main results

* `IsReachConvex.pow_blockOn_apply`: between two indices of a reach-convex set the powers of the
  block are those of the matrix.
* `IsReachConvex.reachable_blockOn_iff`: the same for reachability.
* `isReachConvex_between`, `isReachConvex_of_closed`: two kinds of reach-convex sets.

## Modeling decisions

* The matrix is nonnegative, so that positive entries of powers are walks.

## Scope

* Nothing is assumed about the radius of the matrix, and no law is involved.

## Tags

nonnegative matrix, reachability, block
-/

@[expose] public section

namespace Matrix

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A row of a block outside its set vanishes in every positive power. -/
theorem pow_blockOn_apply_of_notMem {A : Matrix V V ℝ} {U : Set V} {i : V} (hi : i ∉ U) {k : ℕ}
    (hk : 0 < k) (j : V) : (A.blockOn U ^ k) i j = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_eq_zero fun l _ => by rw [Matrix.blockOn_of_notMem_left hi, zero_mul]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-! ### Reach-convex sets of indices -/

/-- A set of indices is **reach-convex** when it contains every index that lies on a walk between
two of its indices. -/
def IsReachConvex (A : Matrix V V ℝ) (U : Set V) : Prop :=
  ∀ T ∈ U, ∀ X ∈ U, ∀ Y, A.Reachable T Y → A.Reachable Y X → Y ∈ U

/-- **The indices between `R` and `S`**: those that `R` reaches, or `R` itself, and that reach `S`,
or are `S` itself. -/
def between (A : Matrix V V ℝ) (R S : V) : Set V :=
  {T | (T = R ∨ A.Reachable R T) ∧ (T = S ∨ A.Reachable T S)}

/-- The indices between two indices form a reach-convex set. Here `A` has nonnegative entries. -/
theorem isReachConvex_between (hA : ∀ i j, 0 ≤ A i j) (R S : V) :
    IsReachConvex A (between A R S) := fun _ hT _ hX _ hTY hYX =>
  ⟨Or.inr (hT.1.elim (fun h => h ▸ hTY) fun h => h.trans hA hTY),
    Or.inr (hX.2.elim (fun h => h ▸ hYX) fun h => hYX.trans hA h)⟩

/-- A set of indices that no nonzero entry of the matrix leaves is reach-convex. Here `A` has
nonnegative entries. -/
theorem isReachConvex_of_closed (hA : ∀ i j, 0 ≤ A i j) {U : Set V}
    (hU : ∀ R ∈ U, ∀ S, S ∉ U → A R S = 0) : IsReachConvex A U := by
  have hpow : ∀ n, ∀ T ∈ U, ∀ Y, 0 < (A ^ n) T Y → Y ∈ U := fun n => by
    induction n with
    | zero =>
      intro T hT Y h
      rw [pow_zero, Matrix.one_apply] at h
      by_cases e : T = Y
      · exact e ▸ hT
      · rw [if_neg e] at h; exact absurd h (lt_irrefl 0)
    | succ n ih =>
      intro T hT Y h
      rw [pow_succ', Matrix.mul_apply] at h
      obtain ⟨X, -, hX⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hX
      exact ih X (by_contra fun hn => h1 (hU T hT X hn)) Y
        (lt_of_le_of_ne (Matrix.pow_apply_nonneg hA n X Y) h2.symm)
  rintro T hT X - Y ⟨n, -, hn⟩ -
  exact hpow n T hT Y hn

/-- **Between two indices of a reach-convex set the powers of the block on the set are those of the
matrix.** Here `A` has nonnegative entries. -/
theorem IsReachConvex.pow_blockOn_apply (hA : ∀ i j, 0 ≤ A i j) {U : Set V} (hU : IsReachConvex A U)
    (n : ℕ) {T X : V} (hT : T ∈ U) (hX : X ∈ U) : (A.blockOn U ^ n) T X = (A ^ n) T X := by
  induction n generalizing T with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases hY : Y ∈ U
    · rw [Matrix.blockOn_of_mem hT hY, ih hY]
    · rw [Matrix.blockOn_of_notMem_right hY, zero_mul]
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (Ne.symm hne)
      have h2' := lt_of_le_of_ne (Matrix.pow_apply_nonneg hA n Y X) h2.symm
      have hTY : A.Reachable T Y :=
        Matrix.reachable_of_apply_pos (lt_of_le_of_ne (hA T Y) h1.symm)
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [pow_zero, Matrix.one_apply] at h2'
        by_cases e : Y = X
        · exact hY (e ▸ hX)
        · rw [if_neg e] at h2'; exact absurd h2' (lt_irrefl 0)
      · exact hY (hU T hT X hX Y hTY ⟨n, hn, h2'⟩)

/-- A walk of positive length in a block starts and ends in the set. -/
theorem mem_and_mem_of_reachable_blockOn {U : Set V} {T X : V}
    (h : (A.blockOn U).Reachable T X) : T ∈ U ∧ X ∈ U := by
  obtain ⟨n, hn, hp⟩ := h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · rw [pow_succ', Matrix.mul_apply] at hp
    obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    exact by_contra fun hn => (mul_ne_zero_iff.1 hY).1 (Matrix.blockOn_of_notMem_left hn)
  · rw [pow_succ, Matrix.mul_apply] at hp
    obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    exact by_contra fun hn => (mul_ne_zero_iff.1 hY).2 (Matrix.blockOn_of_notMem_right hn)

/-- Reachability in the block on a reach-convex set is reachability between two indices of the set.
Here `A` has nonnegative entries. -/
theorem IsReachConvex.reachable_blockOn_iff (hA : ∀ i j, 0 ≤ A i j) {U : Set V}
    (hU : IsReachConvex A U)
    {T X : V} : (A.blockOn U).Reachable T X ↔ T ∈ U ∧ X ∈ U ∧ A.Reachable T X := by
  constructor
  · intro h
    obtain ⟨hT, hX⟩ := mem_and_mem_of_reachable_blockOn h
    obtain ⟨n, hn, hp⟩ := h
    exact ⟨hT, hX, n, hn, by rwa [pow_blockOn_apply hA hU n hT hX] at hp⟩
  · rintro ⟨hT, hX, n, hn, hp⟩
    exact ⟨n, hn, by rwa [pow_blockOn_apply hA hU n hT hX]⟩

/-- The entry of a power along a walk of positive entries is positive. Here `A` has nonnegative
entries. -/
theorem pow_pos_of_walk (hA : ∀ i j, 0 ≤ A i j) {w : ℕ → V} {n : ℕ}
    (hw : ∀ i < n, 0 < A (w i) (w (i + 1))) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    0 < (A ^ (j - i)) (w i) (w j) := by
  have h := Matrix.pow_apply_pos_of_walk hA hw (j - i) i (by omega)
  rwa [Nat.add_sub_cancel' hij] at h

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A positive factor does not change the indices between two indices. -/
theorem between_smul {M : Matrix V V ℝ} {c : ℝ} (hc : 0 < c) (R S : V) :
    between (c • M) R S = between M R S :=
  Set.ext fun _ => and_congr (or_congr_right (reachable_smul_iff hc))
    (or_congr_right (reachable_smul_iff hc))

end

end Matrix
