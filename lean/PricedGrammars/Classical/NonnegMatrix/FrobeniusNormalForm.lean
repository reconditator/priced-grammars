/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.BlockClass
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
import PricedGrammars.Classical.NonnegMatrix.WalkDecomposition


/-!
# The Frobenius normal form of a reducible matrix

This file supplies the decomposition of a general nonnegative real matrix (no irreducibility
assumed; compare the arbitrary strongly connected sets of
`PricedGrammars.Classical.NonnegMatrix.BlockClass`): its coordinates split into strongly
connected classes, the classes are partially ordered by reachability, and for a label compatible
with that order the matrix is **block triangular**.

## Main definitions

* `Matrix.reachFinset` — the coordinates reachable from a given one, itself included.
* `Matrix.blockRank` — the linearly ordered class label.
* `Matrix.sccClass` — the strongly connected class of a coordinate.

## Main results

* `Matrix.blockTriangular_blockRank` — **the normal form**: for `A ≥ 0`, with the
  label `blockRank A i = card n − card (reachFinset A i)` in `ℕ`, the matrix
  satisfies mathlib's `Matrix.BlockTriangular` (an entry `A i j ≠ 0` forces
  `blockRank A i ≤ blockRank A j`). The label is constant on
  strongly connected classes (`Matrix.blockRank_eq_of_mem_sccClass`), so its
  fibres are unions of classes and no class is split.
* `Matrix.isBlockClass_sccClass` — every nontrivial strongly connected class (one whose base
  coordinate satisfies `Reachable A i i`) is a `Matrix.IsBlockClass`, so its diagonal block is
  irreducible by `Matrix.IsBlockClass.isIrreducible_submatrix`.
* `Matrix.spectralRadius_eq_iSup_sccClass` — **the spectral content**: for `A ≥ 0` on a
  nonempty index type, `ρ(A)` is the supremum of `ρ` over the diagonal blocks
  `blockOn A (sccClass A x)`, and `Matrix.exists_sccClass_spectralRadius_eq` says the supremum
  is attained when `ρ(A) > 0`.

## Modeling decisions

* The strongly connected class of `i` is recorded not as a quotient but by a complete invariant,
  the reach set `reachFinset A i = {j | i = j ∨ Reachable A i j}`, `i` itself included. Two
  coordinates lie in the same class exactly when their reach sets agree
  (`Matrix.reachFinset_eq_iff`), and the reach sets shrink (weakly) along each edge
  (`Matrix.reachFinset_subset_of_apply_pos`). This avoids a `Quotient` and is itself the
  reachability order.
* The classes are not sorted into a `Fin k` index and the matrix is not reindexed:
  `Matrix.BlockTriangular` with the label `Matrix.blockRank` is the statement "block triangular
  after a reordering compatible with the label". Distinct classes may share a label value; the
  label never splits a class.
* A class consisting of a single coordinate with no loop is allowed; its block is the `1 × 1`
  zero matrix and it is not a `Matrix.IsBlockClass`.
* `ρ` is the complex spectral radius of the entrywise complexification, valued in `ℝ≥0∞`.

## Scope

* No explicit reindexing `Equiv` to a block matrix, and no ordering of the classes into a list,
  is produced.
* The label `Matrix.blockRank` need not separate distinct classes, so a diagonal block of the
  `Matrix.BlockTriangular` form (a fiber of the label) can contain several classes; the
  irreducibility statement is per class, not per fiber.
* The spectral statements concern the spectral radius only, not the rest of the spectrum.

## References

G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber.
Preuss. Akad. Wiss. (1912), 456–477.

R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, CUP 1991, §3.2.

## Tags

nonnegative matrix, Frobenius normal form, block triangular, strongly connected component

-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The reach set, as a class label -/

open scoped Classical in
/-- The **reach set** of `i`: the coordinates reachable from `i` by a walk,
together with `i` itself. Reflexivity is put in by hand because `Reachable`
demands a walk of positive length, which a coordinate with no loop does not have
to itself. -/
noncomputable def reachFinset (A : Matrix n n ℝ) (i : n) : Finset n :=
  Finset.univ.filter fun j => i = j ∨ Reachable A i j

/-- Membership in the reach set: `j` is `i` itself, or `i` reaches `j`. -/
theorem mem_reachFinset {A : Matrix n n ℝ} {i j : n} :
    j ∈ reachFinset A i ↔ i = j ∨ Reachable A i j := by
  classical
  simp [reachFinset]

/-- A coordinate belongs to its own reach set. -/
theorem self_mem_reachFinset (A : Matrix n n ℝ) (i : n) : i ∈ reachFinset A i :=
  mem_reachFinset.mpr (Or.inl rfl)

/-- **The reach sets decrease along walks.** Here `A` is entrywise nonnegative. -/
theorem reachFinset_subset_of_reachable {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i j : n}
    (h : Reachable A i j) : reachFinset A j ⊆ reachFinset A i := by
  intro v hv
  rcases mem_reachFinset.mp hv with rfl | hjv
  · exact mem_reachFinset.mpr (Or.inr h)
  · exact mem_reachFinset.mpr (Or.inr (Reachable.trans hA h hjv))

/-- The reach sets decrease along a single edge of the digraph. Here `A` is entrywise nonnegative.
-/
theorem reachFinset_subset_of_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i j : n}
    (h : 0 < A i j) : reachFinset A j ⊆ reachFinset A i :=
  reachFinset_subset_of_reachable hA (reachable_of_apply_pos h)

/-- **The reach set is a complete invariant of the strongly connected class.** Here `A` is entrywise
nonnegative. -/
theorem reachFinset_eq_iff {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i j : n} :
    reachFinset A i = reachFinset A j ↔
      (i = j ∨ Reachable A i j) ∧ (j = i ∨ Reachable A j i) := by
  constructor
  · intro h
    exact ⟨mem_reachFinset.mp (h ▸ self_mem_reachFinset A j),
      mem_reachFinset.mp (h ▸ self_mem_reachFinset A i)⟩
  · rintro ⟨hij, hji⟩
    refine Finset.Subset.antisymm ?_ ?_
    · rcases hji with rfl | h
      · exact le_rfl
      · exact reachFinset_subset_of_reachable hA h
    · rcases hij with rfl | h
      · exact le_rfl
      · exact reachFinset_subset_of_reachable hA h

/-! ## The block rank, and the normal form -/

/-- The **block rank** of `i`: the number of coordinates outside the reach set of `i`. For `A`
entrywise nonnegative it does not decrease along an edge (`Matrix.blockRank_le_of_apply_pos`) — a
coordinate sees everything its successors see — so it is a linearly ordered label for which the
matrix is block triangular. -/
noncomputable def blockRank (A : Matrix n n ℝ) (i : n) : ℕ :=
  Fintype.card n - (reachFinset A i).card

/-- The block rank does not decrease along an edge `i → j`, because the reach set of `j` is
contained in that of `i`. Here `A` is entrywise nonnegative. -/
theorem blockRank_le_of_apply_pos {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i j : n}
    (h : 0 < A i j) : blockRank A i ≤ blockRank A j := by
  have hsub := Finset.card_le_card (reachFinset_subset_of_apply_pos hA h)
  have hle : (reachFinset A i).card ≤ Fintype.card n := Finset.card_le_univ _
  simp only [blockRank]
  omega

/-- **The Frobenius normal form.** A nonnegative matrix is block triangular for
the block rank: no nonzero entry runs from a coordinate of larger rank to one of smaller
rank. This is mathlib's `Matrix.BlockTriangular`, so mathlib's results on block-triangular
matrices apply. -/
theorem blockTriangular_blockRank {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    A.BlockTriangular (blockRank A) := by
  intro i j hij
  by_contra hne
  exact absurd (blockRank_le_of_apply_pos hA (lt_of_le_of_ne (hA i j) (Ne.symm hne)))
    (not_le.mpr hij)

/-- Sharpness of `Matrix.blockTriangular_blockRank`: the direction of the label is
forced. For the single edge `0 → 1` the reversed order fails, because the entry
runs from the class of larger reversed label to the class of smaller one. -/
example : ¬ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular ![1, 0] := by
  intro h
  have h01 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := h (by norm_num)
  norm_num at h01

/-! ## The strongly connected classes -/

/-- The **strongly connected class** of `i`: the coordinates with the same reach set, which for `A`
entrywise nonnegative is exactly mutual reachability (`Matrix.reachFinset_eq_iff`). -/
def sccClass (A : Matrix n n ℝ) (i : n) : Set n := {j | reachFinset A j = reachFinset A i}

/-- Membership in a strongly connected class is equality of reach sets. -/
theorem mem_sccClass {A : Matrix n n ℝ} {i j : n} :
    j ∈ sccClass A i ↔ reachFinset A j = reachFinset A i := Iff.rfl

/-- A coordinate belongs to its own strongly connected class. -/
theorem self_mem_sccClass (A : Matrix n n ℝ) (i : n) : i ∈ sccClass A i := rfl

/-- The block rank is constant on a strongly connected class, so the fibres of
`Matrix.blockRank` are unions of classes and the normal form splits no class. -/
theorem blockRank_eq_of_mem_sccClass {A : Matrix n n ℝ} {i j : n} (h : j ∈ sccClass A i) :
    blockRank A j = blockRank A i := by
  simp only [blockRank, mem_sccClass.mp h]

/-- **Any two coordinates of a nontrivial class are joined by a walk.** The hypothesis
`Reachable A i i` rules out the one degenerate case: a class that is a single coordinate carrying no
loop, whose block is the `1 × 1` zero matrix. Here `A` is entrywise nonnegative. -/
theorem reachable_of_mem_sccClass {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i : n}
    (hi : Reachable A i i) {x y : n} (hx : x ∈ sccClass A i) (hy : y ∈ sccClass A i) :
    Reachable A x y := by
  have hxi : reachFinset A x = reachFinset A i := mem_sccClass.mp hx
  have hyi : reachFinset A y = reachFinset A i := mem_sccClass.mp hy
  have hxy : reachFinset A x = reachFinset A y := hxi.trans hyi.symm
  rcases (reachFinset_eq_iff hA).mp hxy with ⟨hl, -⟩
  rcases hl with rfl | h
  · -- `x = y`: the loop at `i` is transported to `x`
    rcases (reachFinset_eq_iff hA).mp hxi with ⟨h1, h2⟩
    rcases h1 with rfl | hxi'
    · exact hi
    · rcases h2 with h3 | hix
      · exact h3 ▸ hxi'
      · exact Reachable.trans hA hxi' hix
  · exact h

/-- **Every nontrivial strongly connected class is a block class.** The walk joining two of its
coordinates never leaves the class: an intermediate coordinate is reached from the start and reaches
the end, hence has the same reach set. Here `A` is entrywise nonnegative. -/
theorem isBlockClass_sccClass {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {i : n}
    (hi : Reachable A i i) : IsBlockClass A (sccClass A i) := by
  classical
  refine ⟨⟨i, self_mem_sccClass A i⟩, fun x hx y hy => ?_⟩
  obtain ⟨k, hk0, hk⟩ := reachable_of_mem_sccClass hA hi hx hy
  obtain ⟨w, hw0, hwk, hwarc⟩ := exists_walk hA k x y hk
  -- every coordinate of the walk lies in the class
  have hmem : ∀ t, t ≤ k → w t ∈ sccClass A i := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact hw0 ▸ hx
    rcases eq_or_lt_of_le ht with rfl | htk
    · exact hwk ▸ hy
    · have h1 := pow_apply_pos_of_walk hA hwarc t 0 (by omega)
      have h2 := pow_apply_pos_of_walk hA hwarc (k - t) t (by omega)
      rw [Nat.zero_add, hw0] at h1
      rw [show t + (k - t) = k from by omega, hwk] at h2
      have hxw : Reachable A x (w t) := ⟨t, by omega, h1⟩
      have hwy : Reachable A (w t) y := ⟨k - t, by omega, h2⟩
      have hyx : Reachable A y x := reachable_of_mem_sccClass hA hi hy hx
      have hwx : Reachable A (w t) x := Reachable.trans hA hwy hyx
      have : reachFinset A (w t) = reachFinset A x :=
        Finset.Subset.antisymm (reachFinset_subset_of_reachable hA hxw)
          (reachFinset_subset_of_reachable hA hwx)
      exact mem_sccClass.mpr (this.trans (mem_sccClass.mp hx))
  -- so the same walk is a walk of the block
  have harc : ∀ t, t < k → 0 < blockOn A (sccClass A i) (w t) (w (t + 1)) := by
    intro t ht
    rw [blockOn_of_mem (hmem t (by omega)) (hmem (t + 1) (by omega))]
    exact hwarc t ht
  have := pow_apply_pos_of_walk (blockOn_nonneg hA _) harc k 0 (by omega)
  rw [Nat.zero_add, hw0] at this
  exact ⟨k, hk0, by rwa [hwk] at this⟩

/-! ## The spectral radius of the normal form -/

/-- A walk of a block is a walk of the matrix. Here `A` is entrywise nonnegative. -/
theorem reachable_of_reachable_blockOn {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (S : Set n)
    {i j : n} (h : Reachable (blockOn A S) i j) : Reachable A i j := by
  obtain ⟨k, hk0, hk⟩ := h
  exact ⟨k, hk0, lt_of_lt_of_le hk
    (Matrix.pow_apply_le_of_entrywise_le (blockOn_nonneg hA S) (blockOn_le hA S) k i j)⟩

/-- **A block class sits inside a strongly connected class**, and that class is itself a block
class. Here `A` is entrywise nonnegative. -/
theorem IsBlockClass.exists_sccClass {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {C : Set n} (hC : IsBlockClass A C) :
    ∃ x : n, IsBlockClass A (sccClass A x) ∧ C ⊆ sccClass A x := by
  obtain ⟨x, hx⟩ := hC.nonempty
  have hxx : Reachable A x x := reachable_of_reachable_blockOn hA C (hC.connected x hx x hx)
  refine ⟨x, isBlockClass_sccClass hA hxx, fun y hy => ?_⟩
  have h1 : Reachable A x y := reachable_of_reachable_blockOn hA C (hC.connected x hx y hy)
  have h2 : Reachable A y x := reachable_of_reachable_blockOn hA C (hC.connected y hy x hx)
  exact mem_sccClass.mpr
    (Finset.Subset.antisymm (reachFinset_subset_of_reachable hA h1)
      (reachFinset_subset_of_reachable hA h2))

/-- **The spectral radius is attained on a diagonal block of the normal form.** Here `A` is
entrywise nonnegative and `ρ(A) > 0`. -/
theorem exists_sccClass_spectralRadius_eq [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hpos : 0 < spectralRadius ℂ (A.map Complex.ofReal)) :
    ∃ x : n, spectralRadius ℂ ((blockOn A (sccClass A x)).map Complex.ofReal)
      = spectralRadius ℂ (A.map Complex.ofReal) := by
  obtain ⟨C, hC, hCeq⟩ := exists_isBlockClass_spectralRadius_eq hA hpos
  obtain ⟨x, -, hCx⟩ := IsBlockClass.exists_sccClass hA hC
  refine ⟨x, le_antisymm (spectralRadius_blockOn_le hA _) ?_⟩
  rw [← hCeq]
  exact spectralRadius_le_of_entrywise_le (blockOn_nonneg hA C)
    fun p q => blockOn_mono hA hCx p q

/-- **The spectral radius of the normal form.** `ρ(A)` is the supremum of the
spectral radii of the diagonal blocks `blockOn A (sccClass A x)` — the classical statement
that the spectral radius of a reducible nonnegative matrix is that of one of its diagonal
blocks. -/
theorem spectralRadius_eq_iSup_sccClass [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal)
      = ⨆ x : n, spectralRadius ℂ ((blockOn A (sccClass A x)).map Complex.ofReal) := by
  refine le_antisymm ?_ (iSup_le fun x => spectralRadius_blockOn_le hA _)
  by_cases hz : spectralRadius ℂ (A.map Complex.ofReal) = 0
  · rw [hz]; simp
  · obtain ⟨x, hx⟩ := exists_sccClass_spectralRadius_eq hA (pos_iff_ne_zero.mpr hz)
    exact hx ▸ le_iSup (fun x : n =>
      spectralRadius ℂ ((blockOn A (sccClass A x)).map Complex.ofReal)) x

end Matrix
