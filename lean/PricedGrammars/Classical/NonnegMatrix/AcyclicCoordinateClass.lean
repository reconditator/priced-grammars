/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm
public import PricedGrammars.Classical.NonnegMatrix.Reachability

/-!
# The strongly connected class of a coordinate off every cycle

For an entrywise-nonnegative real matrix on a finite type, this module describes the strongly
connected class (`Matrix.sccClass`, the diagonal block of the Frobenius normal form of
`PricedGrammars.Classical.NonnegMatrix.FrobeniusNormalForm`) of a coordinate that lies on no
cycle, and the zero-padded block on it.

## Main results

* `sccClass_eq_singleton_of_not_reaches`, `blockOn_singleton_eq_zero` — for a
  nonnegative matrix, a coordinate that does not reach itself has the singleton class, and
  the block on that singleton is zero.

## Modeling decisions

* The matrix is an arbitrary `Matrix V V ℝ` on a finite type; nonnegativity is an explicit
  hypothesis on each result.
* Reachability, the zero-padded principal block and strong connectivity are the objects of
  `Reachability` and `FrobeniusNormalForm` (`Matrix.Reachable`, `Matrix.blockOn`,
  `Matrix.sccClass`); the results are stated in them.

## Scope

* The class of a coordinate off every cycle only. The radius of the whole matrix as the supremum
  of the classes' block radii is `Matrix.spectralRadius_eq_iSup_sccClass`, in `FrobeniusNormalForm`.

## References

G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber. Preuss. Akad.
Wiss. (1912), 456–477.

R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, CUP 1991, §3.2.

## Tags

nonnegative matrix, strongly connected component, condensation, Frobenius normal form
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Matrix

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### A class off every cycle -/

/-- For an entrywise nonnegative matrix, a class with no cycle through its base point is the
singleton on that point. -/
theorem sccClass_eq_singleton_of_not_reaches {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {i : V} (h : ¬ Matrix.Reachable M i i) :
    sccClass M i = {i} := by
  ext x
  constructor
  · intro hx
    rcases (Matrix.reachFinset_eq_iff hM).mp (Matrix.mem_sccClass.mp hx) with ⟨h1, h2⟩
    rcases h1 with rfl | hxi
    · rfl
    · rcases h2 with h3 | hix
      · exact h3.symm
      · exact absurd (Matrix.Reachable.trans hM hix hxi) h
  · rintro rfl
    exact self_mem_sccClass M x

/-- For a nonnegative matrix, the block on a singleton lying on no cycle is the zero matrix. -/
theorem blockOn_singleton_eq_zero {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {i : V}
    (h : ¬ Matrix.Reachable M i i) : blockOn M ({i} : Set V) = 0 := by
  ext x y
  by_cases hx : x ∈ ({i} : Set V)
  · by_cases hy : y ∈ ({i} : Set V)
    · simp only [Set.mem_singleton_iff] at hx hy
      subst hx; subst hy
      rw [blockOn_of_mem (Set.mem_singleton _) (Set.mem_singleton _)]
      by_contra hne
      exact h (Matrix.reachable_of_apply_pos (lt_of_le_of_ne (hM _ _) (Ne.symm hne)))
    · rw [blockOn_of_notMem_right hy]; rfl
  · rw [blockOn_of_notMem_left hx]; rfl

end Matrix
