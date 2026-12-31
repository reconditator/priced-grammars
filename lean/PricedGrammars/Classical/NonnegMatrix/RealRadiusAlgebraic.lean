/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.PerronDirection

/-!
# The spectral radius of a nonnegative matrix is algebraic over the field of its entries

For an entrywise-nonnegative real matrix `M` the spectral radius `ρ(M)` is an eigenvalue with a
nonnegative eigenvector (Perron), so `det(ρ(M)·1 − M) = 0`: the spectral radius is a root of the
characteristic polynomial. When the entries of `M` come from a ring `F` mapped into `ℝ`, that
polynomial has its coefficients in `F` and is monic, so `ρ(M)` is algebraic over `F`; at
rational entries it is an algebraic number.

## Main results

* `Matrix.isAlgebraic_realRadius` — for `M ≥ 0` entrywise with every entry in the image of a
  nontrivial commutative ring `F` with an algebra map into `ℝ`, `ρ(M)` is algebraic over `F`.
* `Matrix.isAlgebraic_realRadius_of_rat` — for `M ≥ 0` entrywise with rational entries, `ρ(M)`
  is algebraic over `ℚ`.

## Modeling decisions

* **The spectral radius** is the library's `Matrix.realRadius`, the real spectral radius of a
  real matrix; the eigenvector comes from `Matrix.exists_mem_stdSimplex_mulVec_eq_realRadius_mul`.
* **Entries in `F`** means `∃ a : F, M i j = algebraMap F ℝ a` for every entry; a subfield `K`
  of `ℝ` is the case `F = K`, and rational entries are the case `F = ℚ`, written as
  `∃ q : ℚ, M i j = q`.

## Scope

* Entrywise nonnegativity is asked: it is what makes `ρ(M)` an eigenvalue; for a general real
  matrix nothing is claimed here.
* Only algebraicity is stated: no bound on the degree is claimed, and the minimal polynomial is not
  identified.

## Tags

spectral radius, Perron root, characteristic polynomial, algebraic number
-/

@[expose] public section

open Matrix Polynomial

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The spectral radius is algebraic over the ring of the entries.** For an entrywise-nonnegative
real matrix whose entries all come from a nontrivial commutative ring `F` with an algebra map into
`ℝ`, the spectral radius is a root of the characteristic polynomial over `F`, so it is algebraic
over `F`. -/
theorem isAlgebraic_realRadius {F : Type*} [CommRing F] [Nontrivial F] [Algebra F ℝ]
    {M : Matrix V V ℝ} (hM0 : ∀ i j, 0 ≤ M i j) (hMF : ∀ i j, ∃ a : F, M i j = algebraMap F ℝ a) :
    IsAlgebraic F M.realRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [realRadius_eq_zero_of_isEmpty]; exact isAlgebraic_zero
  choose MF hMF using hMF
  obtain ⟨v, hv, hMv⟩ := exists_mem_stdSimplex_mulVec_eq_realRadius_mul hM0
  have hv0 : v ≠ 0 := by
    intro h; have := hv.2; simp [h] at this
  have hker : (scalar V M.realRadius - M) *ᵥ v = 0 := by
    funext i; simp [sub_mulVec, hMv i]
  have hdet : (scalar V M.realRadius - M).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hker⟩
  have hmap : (Matrix.of MF).map (algebraMap F ℝ) = M := by ext a b; simp [hMF a b]
  refine ⟨(Matrix.of MF).charpoly, (charpoly_monic _).ne_zero, ?_⟩
  rw [← Polynomial.eval_map_algebraMap, ← charpoly_map, hmap, eval_charpoly, hdet]

/-- **The spectral radius of a nonnegative rational matrix is an algebraic number.** -/
theorem isAlgebraic_realRadius_of_rat {M : Matrix V V ℝ} (hM0 : ∀ i j, 0 ≤ M i j)
    (hMq : ∀ i j, ∃ q : ℚ, M i j = q) : IsAlgebraic ℚ M.realRadius :=
  isAlgebraic_realRadius hM0 fun i j ↦ by
    obtain ⟨q, hq⟩ := hMq i j
    exact ⟨q, by rw [hq, eq_ratCast]⟩

end Matrix
