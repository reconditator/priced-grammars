/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Classical.NonnegMatrix.Subinvariance

/-!
# A nonnegative eigenvector bounds the radius below; the gap of an affine supersolution

Two facts on a nonnegative square matrix `M` over a finite index type, both read through the real
spectral radius `ρ(M)` (`Matrix.realRadius`).

* A nonnegative NONZERO vector `v` with `c·v ≤ M v` at a scale `c ≥ 0` gives `c ≤ ρ(M)`. The
  Collatz–Wielandt bound `Matrix.le_realRadius_of_le_mulVec` asks for a strictly positive `v`; here
  `v` may vanish on some coordinates, which is the case of a reducible matrix.
* The gap of an affine supersolution: if `d + M y ≤ s·y` with `y ≥ 0`, `d ≥ c > 0` at every
  coordinate and `y ≤ B` at every coordinate, then `c ≤ (s − ρ(M))·B`. As `s − ρ(M)` closes, every
  such `y` leaves every bound; no Perron vector of `M` enters.

## Main results

* `Matrix.le_realRadius_of_smul_le_mulVec_of_nonneg`: `M ≥ 0`, `v ≥ 0`, `v ≠ 0`, `0 ≤ c` and
  `c·v ≤ M v` give `c ≤ ρ(M)`.
* `Matrix.le_sub_realRadius_mul_of_add_mulVec_le`: `M ≥ 0`, a nonempty index type, `0 < c ≤ d`,
  `0 ≤ y ≤ B` and `d + M y ≤ s·y` give `c ≤ (s − ρ(M))·B`.

## Modeling decisions

Vectors are functions `V → ℝ`, inequalities between them coordinatewise. The radius is
`Matrix.realRadius`, the spectral radius of the complexified matrix, read as a real number. The
first result is proved on the transpose, where the left bound
`Matrix.le_spectralRadius_of_le_vecMul` allows a nonnegative vector with one positive coordinate.

## Scope

Both results are one-sided bounds: no equality case is characterised here, and the second result
gives no rate at which a supersolution grows beyond the bound `c / (s − ρ(M))`.
-/

@[expose] public section

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A nonnegative nonzero subeigenvector bounds the radius below**: for a nonnegative matrix `M`,
a nonnegative vector `v ≠ 0` and `0 ≤ c` with `c·v ≤ M v` at every coordinate, `c ≤ ρ(M)`. -/
theorem le_realRadius_of_smul_le_mulVec_of_nonneg {M : Matrix V V ℝ} {v : V → ℝ} {c : ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) (hc : 0 ≤ c)
    (h : ∀ i, c * v i ≤ M.mulVec v i) : c ≤ M.realRadius := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra hne
    exact hv0 (funext fun i => not_not.1 fun hi => hne ⟨i, hi⟩)
  have hpos : 0 < v i₀ := lt_of_le_of_ne (hv i₀) (Ne.symm hi₀)
  have hT : ENNReal.ofReal c ≤ spectralRadius ℂ (Mᵀ.map Complex.ofReal) :=
    le_spectralRadius_of_le_vecMul (A := Mᵀ) (fun i j => hM j i) hv hpos hc
      (fun j => by rw [vecMul_transpose]; exact h j)
  rw [transpose_map, spectralRadius_transpose] at hT
  by_contra hlt
  have hle := (realRadius_le_iff_spectralRadius_le M (realRadius_nonneg M)).1 le_rfl
  have := (ENNReal.ofReal_le_ofReal_iff (realRadius_nonneg M)).1 (hT.trans hle)
  linarith

/-- **The gap of an affine supersolution**: for a nonnegative matrix `M` on a nonempty index type,
`0 < c ≤ d`, `0 ≤ y ≤ B` and `d + M y ≤ s·y` at every coordinate, `c ≤ (s − ρ(M))·B`. -/
theorem le_sub_realRadius_mul_of_add_mulVec_le [Nonempty V] {M : Matrix V V ℝ} {d y : V → ℝ}
    {s c B : ℝ} (hM : ∀ i j, 0 ≤ M i j) (hc : 0 < c) (hd : ∀ i, c ≤ d i) (hy : ∀ i, 0 ≤ y i)
    (hyB : ∀ i, y i ≤ B) (h : ∀ i, d i + M.mulVec y i ≤ s * y i) :
    c ≤ (s - M.realRadius) * B := by
  have hMy : ∀ i, 0 ≤ M.mulVec y i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hy j)
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hsy : 0 < s * y i₀ := by linarith [hd i₀, hMy i₀, h i₀]
  have hy0 : 0 < y i₀ := by
    rcases (hy i₀).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hsy; exact absurd hsy (lt_irrefl 0)
  have hs : 0 < s := pos_of_mul_pos_left hsy hy0.le
  have hρs : M.realRadius < s :=
    realRadius_lt_of_add_mulVec_le hM hs (fun i => hc.trans_le (hd i)) hy h
  by_contra hlt
  rw [not_le] at hlt
  set ε := s - M.realRadius with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hdε : ∀ i, 0 < d i - ε * y i := fun i => by
    have : ε * y i ≤ ε * B := mul_le_mul_of_nonneg_left (hyB i) hε0.le
    linarith [hd i]
  have hρ : 0 < M.realRadius := by
    have h1 := h i₀
    have : 0 < M.realRadius * y i₀ := by
      have := hdε i₀
      have := hMy i₀
      nlinarith
    exact pos_of_mul_pos_left this hy0.le
  have := realRadius_lt_of_add_mulVec_le hM hρ hdε hy fun i => by
    have := h i
    have : s * y i = M.realRadius * y i + ε * y i := by rw [hε]; ring
    linarith
  exact lt_irrefl _ this

end Matrix
