/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import PricedGrammars.Classical.NonnegMatrix.AffineNeumann
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Linear certificates for the spectral radius of a nonnegative matrix

For an entrywise nonnegative square matrix `A` over a finite index set, two linear feasibility
systems decide where its spectral radius `ρ(A)` lies relative to one: the *gap system*
`{y ≥ 0, y − A y ≥ 𝟙}` is feasible exactly when `ρ(A) < 1`, and, when `A` is irreducible, the
*subinvariance system* `{y ≥ 𝟙, A y ≤ y}` is feasible exactly when `ρ(A) ≤ 1`.

## Main results

* `Matrix.spectralRadius_lt_one_iff_exists_gap` — `ρ(A) < 1` iff the gap system is feasible, for
  every nonnegative `A` on a nonempty finite index set.
* `Matrix.spectralRadius_le_one_of_exists_subinvariant` — a feasible subinvariance system gives
  `ρ(A) ≤ 1`, for every nonnegative `A`.
* `Matrix.spectralRadius_le_one_iff_exists_subinvariant` — the converse at an irreducible `A`.

## Modeling decisions

* The spectral radius is Mathlib's `spectralRadius ℂ (A.map Complex.ofReal)`, in `ℝ≥0∞`.
* The two systems are written coordinatewise on the whole index set.

## Scope

* At a reducible `A` the subinvariance system need not be feasible at `ρ(A) = 1`
  (`Matrix.reducible_critical_not_exists_subinvariant`, the matrix `[[1, 1], [0, 1]]`); the
  per-class form is not stated here.

## Tags

nonnegative matrix, spectral radius, Collatz–Wielandt, linear feasibility, certificate
-/

@[expose] public section

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ}

/-- **The gap certificate**: a nonnegative matrix has spectral radius below one iff
`{y ≥ 0, y − A y ≥ 𝟙}` is feasible. -/
theorem spectralRadius_lt_one_iff_exists_gap (hA : ∀ i j, 0 ≤ A i j) :
    spectralRadius ℂ (A.map Complex.ofReal) < 1 ↔
      ∃ y : n → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ i, 1 ≤ y i - A.mulVec y i := by
  constructor
  · intro h
    obtain ⟨v, hv0, hv⟩ := (spectralRadius_lt_one_iff_exists_affine hA).1 h
    exact ⟨v, hv0, fun i => by rw [hv i]; linarith [hv i]⟩
  · rintro ⟨y, hy0, hy⟩
    exact spectralRadius_lt_one_of_affine_le (d := fun _ => 1) hA (fun _ => zero_le_one)
      (fun _ => Or.inr le_rfl) (fun i h => absurd h one_ne_zero) hy0
      fun i => by simp only [Pi.add_apply]; linarith [hy i]

/-- **The subinvariance certificate is sufficient**: if `{y ≥ 𝟙, A y ≤ y}` is feasible, the
nonnegative matrix `A` has spectral radius at most one. -/
theorem spectralRadius_le_one_of_exists_subinvariant (hA : ∀ i j, 0 ≤ A i j)
    (h : ∃ y : n → ℝ, (∀ i, 1 ≤ y i) ∧ ∀ i, A.mulVec y i ≤ y i) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ 1 := by
  obtain ⟨y, hy1, hy⟩ := h
  simpa using spectralRadius_le_of_mulVec_le hA (fun i => lt_of_lt_of_le one_pos (hy1 i))
    zero_le_one fun i => by rw [one_mul]; exact hy i

/-- **The subinvariance certificate at an irreducible matrix**: an irreducible nonnegative matrix
has spectral radius at most one iff `{y ≥ 𝟙, A y ≤ y}` is feasible. -/
theorem spectralRadius_le_one_iff_exists_subinvariant (hA : ∀ i j, 0 ≤ A i j)
    (hirr : A.IsIrreducible) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ 1 ↔
      ∃ y : n → ℝ, (∀ i, 1 ≤ y i) ∧ ∀ i, A.mulVec y i ≤ y i := by
  refine ⟨fun h => ?_, spectralRadius_le_one_of_exists_subinvariant hA⟩
  obtain ⟨z, r, hz, hr, hAz, hρ⟩ := exists_perron hirr
  rw [hρ, ENNReal.ofReal_le_one] at h
  set m := Finset.univ.inf' Finset.univ_nonempty z with hm
  have hm0 : 0 < m := (Finset.lt_inf'_iff _).2 fun i _ => hz i
  refine ⟨fun i => z i / m, fun i => (one_le_div hm0).2 (Finset.inf'_le _ (Finset.mem_univ i)),
    fun i => ?_⟩
  have : A.mulVec (fun i => z i / m) = fun i => A.mulVec z i / m := by
    ext i
    simp [mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [this]
  change A.mulVec z i / m ≤ z i / m
  rw [hAz i]
  exact div_le_div_of_nonneg_right (by nlinarith [hz i]) hm0.le

end Matrix
