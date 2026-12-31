/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.RationalNeumannSolve
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# Rational certificates for a spectral radius below one, and for its failure

For a square matrix `M` of nonnegative rationals, read as a real matrix, both "the spectral
radius is below one" and its negation are witnessed by a rational vector. Below one is
witnessed by a rational solution of `y = 1 + M y` that is positive at every coordinate. Not
below one is witnessed by a nonzero rational `w = M w`, or by a rational solution of
`y = 1 + M y` with a coordinate at most `0`. Equivalently, the radius is below one exactly when
`1 - M` is invertible over `ℚ` and `(1 - M)⁻¹ 1` is positive at every coordinate.

## Main results

All results are for a matrix `M : Matrix n n ℚ` with nonnegative entries, over a finite index
type `n`; the spectral radius is that of `M` read in `ℂ` through `ℝ`.

* `Matrix.spectralRadius_ratCast_lt_one_iff_exists_pos` — the radius is below one iff some
  rational `y`, positive at every coordinate, solves `y = 1 + M y`.
* `Matrix.not_spectralRadius_ratCast_lt_one_of_cert` — a nonzero rational `w = M w`, or a
  rational solution of `y = 1 + M y` with a coordinate at most `0`, shows the radius is not
  below one.
* `Matrix.cert_of_not_spectralRadius_ratCast_lt_one` — when the radius is not below one, one
  of these two rational certificates exists.
* `Matrix.not_spectralRadius_ratCast_lt_one_iff` — the two directions together.
* `Matrix.spectralRadius_ratCast_lt_one_iff_det_ne_zero` — the radius is below one iff
  `det (1 - M) ≠ 0` over `ℚ` and `(1 - M)⁻¹ 1` is positive at every coordinate.

## Modeling decisions

* The matrix is rational, `Matrix n n ℚ`; its spectral radius is the one the library uses for
  a real matrix, `spectralRadius ℂ ((M.map (↑)).map Complex.ofReal)`, with `M.map (↑)` the
  entrywise cast to `ℝ`. The certificates are rational vectors `n → ℚ`.
* The equation `y = 1 + M y` is written with `1` the constant vector and `M.mulVec` the
  product; the kernel certificate is written `w = M w` with `w ≠ 0`.
* Nonnegativity of the entries is a hypothesis of every statement on the spectral radius; the safe
  side rests on `Matrix.spectralRadius_lt_one_iff_exists_rat_affine` at the source `1`, the not-safe
  side on `Matrix.eq_neumannSolve_of_spectralRadius_lt_one` (uniqueness of solutions below one) and
  on the rational kernel and inverse of `1 - M`.

## Scope

* Only matrices of rationals are treated; nothing here is stated for real entries.
* The certificates are existential: no bound on the size of a certificate's numerators and
  denominators is stated, and no algorithm is defined in this module.
* The certificates of "not below one" are signed vectors; no nonnegative eigenvector at a
  radius at least one is constructed here.

## Tags

spectral radius, rational certificate, nonnegative matrix, Neumann series
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The product of a rational matrix and a rational vector, cast to `ℝ` entrywise, is the cast
of the rational product. -/
theorem map_ratCast_mulVec (M : Matrix n n ℚ) (v : n → ℚ) :
    (M.map ((↑) : ℚ → ℝ)).mulVec (fun j ↦ (v j : ℝ)) = fun i ↦ ((M.mulVec v i : ℚ) : ℝ) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- **Below one, by a positive rational solution.** A matrix of nonnegative rationals has
spectral radius below one exactly when some rational vector, positive at every coordinate,
solves `y = 1 + M y`. -/
theorem spectralRadius_ratCast_lt_one_iff_exists_pos (M : Matrix n n ℚ)
    (hM : ∀ i j, 0 ≤ M i j) :
    spectralRadius ℂ ((M.map ((↑) : ℚ → ℝ)).map Complex.ofReal) < 1 ↔
      ∃ y : n → ℚ, (∀ i, 0 < y i) ∧ y = 1 + M.mulVec y := by
  rw [Matrix.spectralRadius_lt_one_iff_exists_rat_affine (M := M.map ((↑) : ℚ → ℝ))
    (d := fun _ ↦ (1 : ℝ)) (fun i j ↦ by simp [hM i j]) (fun i j ↦ ⟨M i j, rfl⟩)
    (fun _ ↦ ⟨1, by simp⟩) (fun _ ↦ one_pos)]
  constructor
  · rintro ⟨y, hy, hyy⟩
    refine ⟨y, hy, funext fun i ↦ ?_⟩
    have := hyy i
    rw [map_ratCast_mulVec] at this
    simp only [Pi.add_apply, Pi.one_apply]
    beta_reduce at this
    exact_mod_cast this
  · rintro ⟨y, hy, hyy⟩
    refine ⟨y, hy, fun i ↦ ?_⟩
    rw [map_ratCast_mulVec]
    have := congrFun hyy i
    simp only [Pi.add_apply, Pi.one_apply] at this
    beta_reduce
    exact_mod_cast this

/-- **Not below one, by a rational certificate.** For a matrix of nonnegative rationals, a
nonzero rational `w = M w`, or a rational solution of `y = 1 + M y` with a coordinate at most
`0`, shows that the spectral radius is not below one. -/
theorem not_spectralRadius_ratCast_lt_one_of_cert (M : Matrix n n ℚ) (hM : ∀ i j, 0 ≤ M i j)
    (h : (∃ w : n → ℚ, w ≠ 0 ∧ w = M.mulVec w) ∨
      (∃ y : n → ℚ, y = 1 + M.mulVec y ∧ ∃ i, y i ≤ 0)) :
    ¬ spectralRadius ℂ ((M.map ((↑) : ℚ → ℝ)).map Complex.ofReal) < 1 := by
  intro hρ
  have hMr : ∀ i j, 0 ≤ M.map ((↑) : ℚ → ℝ) i j := fun i j ↦ by simp [hM i j]
  rcases h with ⟨w, hw0, hw⟩ | ⟨y, hy, i, hi⟩
  · have hwr : (fun j ↦ (w j : ℝ)) =
        (0 : n → ℝ) + (M.map ((↑) : ℚ → ℝ)).mulVec (fun j ↦ (w j : ℝ)) := by
      rw [map_ratCast_mulVec, zero_add]
      funext i
      exact_mod_cast congrFun hw i
    have h1 := Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ hwr
    have h0 : (0 : n → ℝ) = (0 : n → ℝ) + (M.map ((↑) : ℚ → ℝ)).mulVec 0 := by simp
    have h2 := Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ h0
    apply hw0
    funext j
    have := congrFun (h1.trans h2.symm) j
    simp only [Pi.zero_apply] at this ⊢
    exact_mod_cast this
  · obtain ⟨v, hv0, hv, -⟩ := Matrix.exists_affine_of_spectralRadius_lt_one
      (d := fun _ ↦ (1 : ℝ)) hMr hρ (fun _ ↦ zero_le_one)
    have hyr : (fun j ↦ (y j : ℝ)) =
        (fun _ ↦ (1 : ℝ)) + (M.map ((↑) : ℚ → ℝ)).mulVec (fun j ↦ (y j : ℝ)) := by
      rw [map_ratCast_mulVec]
      funext k
      have := congrFun hy k
      simp only [Pi.add_apply, Pi.one_apply] at this ⊢
      exact_mod_cast this
    have e := (Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ hyr).trans
      (Matrix.eq_neumannSolve_of_spectralRadius_lt_one hρ hv).symm
    have hvi : 1 ≤ v i := by
      have : v i = 1 + (M.map ((↑) : ℚ → ℝ)).mulVec v i := congrFun hv i
      have hm : 0 ≤ (M.map ((↑) : ℚ → ℝ)).mulVec v i :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hMr i j) (hv0 j)
      linarith
    have := congrFun e i
    have : (1 : ℝ) ≤ (y i : ℝ) := this ▸ hvi
    have : (y i : ℝ) ≤ 0 := by exact_mod_cast hi
    linarith

/-- The rational solution `(1 - M)⁻¹ 1` of `y = 1 + M y`, when `1 - M` is invertible over
`ℚ`. -/
theorem nonsing_inv_mulVec_one_eq (M : Matrix n n ℚ) (hd : (1 - M).det ≠ 0) :
    (1 - M)⁻¹.mulVec 1 = 1 + M.mulVec ((1 - M)⁻¹.mulVec 1) := by
  have hinv : (1 - M) * (1 - M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)
  have h1 : (1 - M).mulVec ((1 - M)⁻¹.mulVec 1) = 1 := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h1

/-- When `1 - M` is singular over `ℚ`, a nonzero rational vector solves `w = M w`. -/
theorem exists_ne_zero_eq_mulVec_of_det_eq_zero (M : Matrix n n ℚ) (hd : (1 - M).det = 0) :
    ∃ w : n → ℚ, w ≠ 0 ∧ w = M.mulVec w := by
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  refine ⟨w, hw0, ?_⟩
  rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw

/-- **The rational certificates of "not below one" are complete.** When a matrix of
nonnegative rationals does not have spectral radius below one, there is a nonzero rational
`w = M w`, or a rational solution of `y = 1 + M y` with a coordinate at most `0`. -/
theorem cert_of_not_spectralRadius_ratCast_lt_one (M : Matrix n n ℚ) (hM : ∀ i j, 0 ≤ M i j)
    (h : ¬ spectralRadius ℂ ((M.map ((↑) : ℚ → ℝ)).map Complex.ofReal) < 1) :
    (∃ w : n → ℚ, w ≠ 0 ∧ w = M.mulVec w) ∨
      (∃ y : n → ℚ, y = 1 + M.mulVec y ∧ ∃ i, y i ≤ 0) := by
  rw [spectralRadius_ratCast_lt_one_iff_exists_pos M hM] at h
  by_cases hd : (1 - M).det = 0
  · exact Or.inl (exists_ne_zero_eq_mulVec_of_det_eq_zero M hd)
  · refine Or.inr ⟨_, nonsing_inv_mulVec_one_eq M hd, ?_⟩
    by_contra hneg
    push Not at hneg
    exact h ⟨_, hneg, nonsing_inv_mulVec_one_eq M hd⟩

/-- **Not below one exactly when a rational certificate exists.** A matrix of nonnegative
rationals fails to have spectral radius below one exactly when there is a nonzero rational
`w = M w`, or a rational solution of `y = 1 + M y` with a coordinate at most `0`. -/
theorem not_spectralRadius_ratCast_lt_one_iff (M : Matrix n n ℚ) (hM : ∀ i j, 0 ≤ M i j) :
    ¬ spectralRadius ℂ ((M.map ((↑) : ℚ → ℝ)).map Complex.ofReal) < 1 ↔
      (∃ w : n → ℚ, w ≠ 0 ∧ w = M.mulVec w) ∨
        (∃ y : n → ℚ, y = 1 + M.mulVec y ∧ ∃ i, y i ≤ 0) :=
  ⟨cert_of_not_spectralRadius_ratCast_lt_one M hM, not_spectralRadius_ratCast_lt_one_of_cert M hM⟩

/-- **Below one, by the determinant and the solution.** A matrix of nonnegative rationals has
spectral radius below one exactly when `1 - M` is invertible over `ℚ` and the rational vector
`(1 - M)⁻¹ 1` is positive at every coordinate. -/
theorem spectralRadius_ratCast_lt_one_iff_det_ne_zero (M : Matrix n n ℚ)
    (hM : ∀ i j, 0 ≤ M i j) :
    spectralRadius ℂ ((M.map ((↑) : ℚ → ℝ)).map Complex.ofReal) < 1 ↔
      (1 - M).det ≠ 0 ∧ ∀ i, 0 < ((1 - M)⁻¹.mulVec 1) i := by
  constructor
  · intro hρ
    have hd : (1 - M).det ≠ 0 := fun hd ↦ not_spectralRadius_ratCast_lt_one_of_cert M hM
      (Or.inl (exists_ne_zero_eq_mulVec_of_det_eq_zero M hd)) hρ
    refine ⟨hd, fun i ↦ ?_⟩
    by_contra hle
    push Not at hle
    exact not_spectralRadius_ratCast_lt_one_of_cert M hM
      (Or.inr ⟨_, nonsing_inv_mulVec_one_eq M hd, i, hle⟩) hρ
  · rintro ⟨hd, hpos⟩
    exact (spectralRadius_ratCast_lt_one_iff_exists_pos M hM).2
      ⟨_, hpos, nonsing_inv_mulVec_one_eq M hd⟩

end Matrix
