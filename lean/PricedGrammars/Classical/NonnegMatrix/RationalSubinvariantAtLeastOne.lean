/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.RationalSubinvariantCertificates

/-!
# A rational subinvariant vector at least one on a class of radius at most one

Let `M` be a square matrix with nonnegative rational entries and `C` a class of `M` (nonempty,
each index reaching each through positive entries, maximal) whose component radius is at most
one. Then the linear system `y ≥ 1` on `C`, `∑_{j ∈ C} M i j * y j ≤ y i` at every `i ∈ C` has a
rational solution.

## Main results

* `Matrix.exists_rat_ge_one_subinvariant_of_isClass` — for `M` with nonnegative rational entries
  and a class `C` of its real cast with `componentRadius C ≤ 1`, there is `y : n → ℚ` with
  `1 ≤ y i` and `∑_{j ∈ C} M i j * y j ≤ y i` at every `i ∈ C`.

## Modeling decisions

* The class and its radius are read on the real cast `M.map Rat.cast`, as in
  `Matrix.exists_rat_subinvariant_of_isClass`, whose positive vector is divided by its least
  value on `C`.
* The vector is a function on all indices; only its values on `C` are constrained.

## Scope

* Only the class's own block is read: the entries from `C` to indices outside `C` are not part of
  the inequality.
* The case of a set that is not a class, or of component radius above one, is not treated here.
-/

@[expose] public section

open scoped BigOperators

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A class of component radius at most one carries a rational subinvariant vector at least
one.** For a matrix with nonnegative rational entries and a class `C` of its real cast with
component radius at most one, some rational vector is at least one on `C` and satisfies
`∑_{j ∈ C} M i j * y j ≤ y i` at every `i ∈ C`. -/
theorem exists_rat_ge_one_subinvariant_of_isClass (M : Matrix n n ℚ) (hM : ∀ i j, 0 ≤ M i j)
    {C : Finset n} (hC : (M.map (Rat.cast : ℚ → ℝ)).IsClass ↑C)
    (hρ : (M.map (Rat.cast : ℚ → ℝ)).componentRadius C ≤ 1) :
    ∃ y : n → ℚ, (∀ i ∈ C, 1 ≤ y i) ∧ ∀ i ∈ C, ∑ j ∈ C, M i j * y j ≤ y i := by
  obtain ⟨w, hwpos, hwsub⟩ := M.exists_rat_subinvariant_of_isClass hM hC hρ
  have hne : C.Nonempty := by
    obtain ⟨i, hi⟩ := hC.nonempty
    exact ⟨i, hi⟩
  set c := C.inf' hne w with hc
  have hcpos : 0 < c := by
    obtain ⟨i, hi, hci⟩ := C.exists_mem_eq_inf' hne w
    rw [hc, hci]
    exact hwpos i hi
  refine ⟨fun i => w i / c, fun i hi => ?_, fun i hi => ?_⟩
  · rw [le_div_iff₀ hcpos, one_mul]
    exact C.inf'_le w hi
  · simp_rw [mul_div_assoc', ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hwsub i hi) hcpos.le

end Matrix
