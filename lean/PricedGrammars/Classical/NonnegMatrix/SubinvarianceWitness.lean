/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import PricedGrammars.Classical.NonnegMatrix.LinearCertificates
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The subinvariance certificate fails at a reducible matrix of spectral radius one

For an irreducible nonnegative matrix `A`, `ρ(A) ≤ 1` holds iff some `y ≥ 𝟙` has `A y ≤ y`
(`Matrix.spectralRadius_le_one_iff_exists_subinvariant`); sufficiency holds for every nonnegative
matrix. The necessity needs irreducibility: the Jordan block `[[1, 1], [0, 1]]` is nonnegative, not
irreducible, has spectral radius exactly one, and admits no such `y` (the first row would force
`y₀ + y₁ ≤ y₀`).

## Main results

* `Matrix.reducible_critical_not_exists_subinvariant` — the matrix `[[1, 1], [0, 1]]` is
  nonnegative and not irreducible, its spectral radius is `1`, and no `y ≥ 𝟙` has `A y ≤ y`.

## Modeling decisions

* The spectral radius is Mathlib's `spectralRadius ℂ (A.map Complex.ofReal)`, in `ℝ≥0∞`, as in
  `Matrix.spectralRadius_le_one_iff_exists_subinvariant`; the two bounds come from the diagonal
  entry and from the vectors `(1/ε, 1)`, which give `A v ≤ (1 + ε) v`.

## Scope

One matrix: it shows that the irreducibility hypothesis of the subinvariance certificate cannot be
dropped. A per-class form of the certificate at a reducible matrix is not stated.

## Tags

witness, nonnegative matrix, spectral radius, subinvariant vector, reducible matrix, Jordan block
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace Matrix

/-- **The subinvariance certificate fails at a reducible critical matrix.** The matrix
`[[1, 1], [0, 1]]` is nonnegative and not irreducible, its spectral radius is `1`, and the system
`{y ≥ 𝟙, A y ≤ y}` has no solution. -/
theorem reducible_critical_not_exists_subinvariant :
    (∀ i j, 0 ≤ !![(1 : ℝ), 1; 0, 1] i j) ∧ ¬ (!![(1 : ℝ), 1; 0, 1]).IsIrreducible ∧
      spectralRadius ℂ ((!![(1 : ℝ), 1; 0, 1]).map Complex.ofReal) = 1 ∧
      ¬ ∃ y : Fin 2 → ℝ, (∀ i, 1 ≤ y i) ∧ ∀ i, (!![(1 : ℝ), 1; 0, 1]).mulVec y i ≤ y i := by
  have hA : ∀ i j, 0 ≤ !![(1 : ℝ), 1; 0, 1] i j := fun i j => by
    fin_cases i <;> fin_cases j <;> simp
  have hno : ¬ ∃ y : Fin 2 → ℝ, (∀ i, 1 ≤ y i) ∧
      ∀ i, (!![(1 : ℝ), 1; 0, 1]).mulVec y i ≤ y i := by
    rintro ⟨y, hy1, hy⟩
    have h0 := hy 0
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
    linarith [hy1 1]
  have hle : spectralRadius ℂ ((!![(1 : ℝ), 1; 0, 1]).map Complex.ofReal) ≤ 1 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    have h := spectralRadius_le_of_mulVec_le (A := !![(1 : ℝ), 1; 0, 1]) (v := ![1 / ε, 1])
      (c := 1 + ε) hA (fun i => by fin_cases i <;> simp [hε']) (by positivity) fun i => by
        fin_cases i
        · simp [mulVec, dotProduct, Fin.sum_univ_two]
          field_simp
          linarith
        · simp [mulVec, dotProduct, Fin.sum_univ_two]
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add zero_le_one hε'.le, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  have hge : 1 ≤ spectralRadius ℂ ((!![(1 : ℝ), 1; 0, 1]).map Complex.ofReal) := by
    simpa using le_spectralRadius_apply_diag hA 0
  exact ⟨hA, fun hirr => hno ((spectralRadius_le_one_iff_exists_subinvariant hA hirr).1 hle),
    le_antisymm hle hge, hno⟩

end Matrix
