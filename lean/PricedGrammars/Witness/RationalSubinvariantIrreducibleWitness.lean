/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Classical.NonnegMatrix.RationalSubinvariantCertificates

/-!
# Irreducibility is needed for a positive rational subinvariant vector at radius one

A nonnegative irreducible rational matrix `N` whose real spectral radius is at most one has a
positive rational vector `u` with `N u ≤ u` (`Matrix.exists_rat_pos_mulVec_le_of_isIrreducible`).
This module shows that irreducibility cannot be dropped: the rational matrix `[[1, 1], [0, 1]]` is
nonnegative, its real spectral radius is exactly one, and no positive vector `u` (rational) has
`N u ≤ u` — the first row would need `u₀ + u₁ ≤ u₀`. In particular the matrix is not irreducible.

## Main results

* `Matrix.isIrreducible_needed_for_rat_subinvariant` — for `N = [[1, 1], [0, 1]]` over `ℚ`: every
  entry is nonnegative, the real spectral radius of its cast to `ℝ` is `1`, the cast is not
  irreducible, and there is no `u : Fin 2 → ℚ` with `0 < u i` and `(N u) i ≤ u i` at both indices.

## Modeling decisions

* The matrix is written as the literal `!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ`, cast to `ℝ` by
  `Matrix.map` exactly as in `Matrix.exists_rat_pos_mulVec_le_of_isIrreducible`; the index type
  `Fin 2` is nonempty, as that theorem requires.
* The radius is computed from the library's certificates: at most one by the level certificate
  `Matrix.realRadius_ratCast_le_one_iff_exists_level`, at least one because a radius below one would
  give a positive `v` with `N v < v` (`Matrix.realRadius_lt_iff_exists_pos_mulVec_lt`), false at the
  second row. The failure of irreducibility is read off the theorem it witnesses.
* The same matrix over `ℝ`, with the complex spectral radius and vectors at least one, is
  `Matrix.reducible_critical_not_exists_subinvariant`; this module states it in the rational
  coordinates and with the real spectral radius of the theorem it witnesses.

## Scope

This module is a witness: one hand-built `2 × 2` rational matrix; nothing here is a result about
every nonnegative matrix. It shows that irreducibility is needed in
`Matrix.exists_rat_pos_mulVec_le_of_isIrreducible` with every other hypothesis of that theorem in
place; it does not treat the per-class or level forms of the certificate, which carry no
irreducibility hypothesis.

## Tags

witness, nonnegative matrix, irreducible, subinvariant vector, spectral radius, rational certificate
-/

@[expose] public section

noncomputable section

namespace Matrix

/-- **Irreducibility is needed for a positive rational subinvariant vector at radius one.** The
rational matrix `N = [[1, 1], [0, 1]]` is nonnegative, its real spectral radius is `1`, it is not
irreducible, and no positive rational vector `u` has `N u ≤ u`. -/
theorem isIrreducible_needed_for_rat_subinvariant :
    (∀ i j, 0 ≤ (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) i j) ∧
      ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map ((↑) : ℚ → ℝ)).realRadius = 1 ∧
      ¬ ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).map ((↑) : ℚ → ℝ)).IsIrreducible ∧
      ¬ ∃ u : Fin 2 → ℚ, (∀ i, 0 < u i) ∧
        ∀ i, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).mulVec u i ≤ u i := by
  set N : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1] with hNdef
  have hN : ∀ i j, 0 ≤ N i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hNdef]
  have hNR : ∀ i j, 0 ≤ N.map ((↑) : ℚ → ℝ) i j := fun i j => by
    simpa using hN i j
  have hnou : ¬ ∃ u : Fin 2 → ℚ, (∀ i, 0 < u i) ∧ ∀ i, N.mulVec u i ≤ u i := by
    rintro ⟨u, hu, h⟩
    have h0 := h 0
    simp [hNdef, mulVec, dotProduct, Fin.sum_univ_two] at h0
    linarith [hu 1]
  have hle : (N.map ((↑) : ℚ → ℝ)).realRadius ≤ 1 := by
    refine (realRadius_ratCast_le_one_iff_exists_level N hN).2
      ⟨fun _ => 1, ![1, 0], fun _ => one_pos, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> rw [Finset.sum_filter, Fin.sum_univ_two] <;> simp [hNdef]
  have hge : 1 ≤ (N.map ((↑) : ℚ → ℝ)).realRadius := by
    by_contra hlt
    obtain ⟨v, hv, hvlt⟩ :=
      (realRadius_lt_iff_exists_pos_mulVec_lt hNR one_pos).1 (not_le.1 hlt)
    have h1 := hvlt 1
    simp [hNdef, mulVec, dotProduct, Fin.sum_univ_two] at h1
  exact ⟨hN, le_antisymm hle hge,
    fun hirr => hnou (exists_rat_pos_mulVec_le_of_isIrreducible N hN hirr hle), hnou⟩

end Matrix

end
