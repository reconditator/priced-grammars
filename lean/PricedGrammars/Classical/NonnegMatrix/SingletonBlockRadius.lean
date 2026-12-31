/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The spectral radius of a singleton principal block

A small tool for computing block radii on concrete nonnegative matrices: the principal block
of a nonnegative square matrix on a single index has spectral radius equal to that diagonal
entry. With it, the radius of every singleton class block of a concrete matrix reduces to an
entry of the matrix. The powers of a singleton block are the powers of its diagonal entry.

## Main results

* `spectralRadius_blockOn_singleton` — for any entrywise nonnegative square matrix `A` over a
  nonempty finite type and any index `i`, the spectral radius of `Matrix.blockOn A {i}` is
  `ENNReal.ofReal (A i i)`.
* `Matrix.blockOn_singleton_pow_apply` — the row of the singleton block `Matrix.blockOn M {R}`
  raised to the power `k` is `M R R ^ k` at `R` and `0` elsewhere.

## Modeling decisions

* The matrix is real, and for the radius entrywise nonnegative; its spectral radius is that of its
  complex image, valued in `ℝ≥0∞`.
* Blocks are principal blocks padded with zeros (`Matrix.blockOn`), so the block shares the
  index type of the matrix.
* The proof pairs a Collatz–Wielandt upper certificate (the constant vector) with the
  diagonal lower bound.

## Scope

* Only singleton blocks are treated; blocks on classes with more than one index are not.
* No concrete matrix is evaluated in this module.

## References

G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber. Preuss. Akad.
Wiss. (1912), 456–477.

## Tags

reducible matrix, principal block, spectral radius, Collatz-Wielandt
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix

open Set

namespace Matrix

section Reducible

open Matrix

/-- **Every element of `Fin 3` is `0`, `1` or `2`**, as an explicit case split that keeps the
numerals. -/
lemma _root_.Fin.fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide

/-! ### Singleton block radii -/

/-- **The spectral radius of a singleton principal block is its diagonal entry**, for a nonnegative
matrix. The block has exactly one possibly-nonzero entry, so the constant vector is a
Collatz–Wielandt upper certificate and the diagonal bound is the matching lower one. -/
lemma spectralRadius_blockOn_singleton {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : V) :
    spectralRadius ℂ ((blockOn A ({i} : Set V)).map Complex.ofReal)
      = ENNReal.ofReal (A i i) := by
  have hnn : ∀ a b, 0 ≤ blockOn A ({i} : Set V) a b := blockOn_nonneg hA _
  have hii : blockOn A ({i} : Set V) i i = A i i :=
    blockOn_of_mem (Set.mem_singleton i) (Set.mem_singleton i)
  refine le_antisymm ?_ ?_
  · refine Matrix.spectralRadius_le_of_mulVec_le (v := fun _ => (1 : ℝ)) hnn (fun _ => one_pos)
      (hA i i) fun a => ?_
    rw [Matrix.mulVec_apply_eq_sum, mul_one]
    by_cases ha : a = i
    · subst ha
      refine le_of_eq ?_
      rw [Finset.sum_eq_single a (fun b _ hb => ?_) (fun hb => absurd (Finset.mem_univ a) hb)]
      · rw [hii, mul_one]
      · rw [blockOn_of_notMem_right (fun hc => hb (Set.mem_singleton_iff.mp hc)), zero_mul]
    · refine le_of_eq_of_le ?_ (hA i i)
      exact Finset.sum_eq_zero fun b _ => by
        rw [blockOn_of_notMem_left (fun hc => ha (Set.mem_singleton_iff.mp hc)), zero_mul]
  · have := Matrix.le_spectralRadius_apply_diag hnn i
    rwa [hii] at this

open scoped NNReal Topology in
/-- The powers of a one-point block are the powers of its single entry. -/
theorem blockOn_singleton_pow_apply {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (R : V) (k : ℕ) (j : V) : (M.blockOn {R} ^ k) R j = if j = R then M R R ^ k else (0 : ℝ) := by
  induction k with
  | zero =>
      rw [pow_zero, Matrix.one_apply, pow_zero]
      by_cases hj : j = R
      · rw [if_pos hj, if_pos hj.symm]
      · rw [if_neg hj, if_neg fun h => hj h.symm]
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_eq_single R _ (fun h => absurd (Finset.mem_univ R) h)]
      · rw [Matrix.blockOn_of_mem (show R ∈ ({R} : Set V) from rfl)
          (show R ∈ ({R} : Set V) from rfl), ih, pow_succ']
        by_cases hj : j = R
        · rw [if_pos hj, if_pos hj]
        · rw [if_neg hj, if_neg hj, mul_zero]
      · intro T _ hT
        rw [Matrix.blockOn_of_notMem_right
          (show T ∉ ({R} : Set V) from hT), zero_mul]

end Reducible

end Matrix
