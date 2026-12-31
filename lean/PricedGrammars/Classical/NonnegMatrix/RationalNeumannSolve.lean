/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.Analysis.FinitePositiveLowerBound
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate

/-!
# The Neumann solve at rational data is rational

For a real matrix `M` of spectral radius below one whose entries are rational numbers, and a
rational source vector `d`, the solution `Σ_k M^k·d` of the affine system `y = d + M·y` is a
rational vector: it is the unique solution of a square linear system with rational coefficients
and nonzero determinant, and that system is solved over `ℚ`. For an entrywise-nonnegative
rational matrix and a strictly positive rational source the spectral radius is below one exactly
when the affine system has a strictly positive RATIONAL solution, so the test is one linear solve
over `ℚ`.

## Main results

* `Matrix.exists_ratCast_eq_neumannSolve` — under `ρ(M) < 1`, with `M` and `d` rational
  entrywise, every coordinate of `neumannSolve M d` is a rational number.
* `Matrix.spectralRadius_lt_one_iff_exists_rat_affine` — for `M` entrywise nonnegative and
  rational, and `d` rational and strictly positive at every coordinate, `ρ(M) < 1` if and only if
  `y = d + M·y` has a solution `y : V → ℚ` strictly positive at every coordinate.

## Modeling decisions

* **Rational means the value of a rational number.** A real number `x` is rational when
  `∃ q : ℚ, x = q`; a matrix or a vector is rational when every entry is. No predicate is
  defined for it; the rational field inside `ℝ` is `(algebraMap ℚ ℝ).fieldRange` in the proofs.
* **Subcriticality** is `spectralRadius ℂ (M.map Complex.ofReal) < 1`, as throughout the folder.
* **A solution over `ℚ`.** The second result asks for a vector of rationals and reads the
  equation after the cast to `ℝ`, so a positive answer is a finite certificate checkable by
  rational arithmetic.

## Scope

* Finite index types only. Nothing is said about the size (the number of digits) of the rational
  solution, and no decision procedure is formalised: the statements say what is rational, not
  what is computable.
* The first result needs `ρ(M) < 1`; at `ρ(M) ≥ 1`
  nothing is claimed. The second result needs `M ≥ 0` and `d > 0` at every coordinate; with a
  source vanishing somewhere the equivalence is not claimed.

## Tags

Neumann series, rational matrix, affine certificate, spectral radius
-/

@[expose] public section

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The Neumann solve at rational data is rational.** For a real matrix `M` of spectral radius
below one with rational entries and a rational vector `d`, every coordinate of the solution
`Σ_k M^k·d` of `y = d + M·y` is a rational number: the system is solved over `ℚ`, where `1 − M`
is invertible because its determinant is the (nonzero) real one. -/
theorem exists_ratCast_eq_neumannSolve {M : Matrix V V ℝ} {d : V → ℝ}
    (hM : spectralRadius ℂ (M.map Complex.ofReal) < 1) (hMq : ∀ i j, ∃ q : ℚ, M i j = q)
    (hd : ∀ i, ∃ q : ℚ, d i = q) (i : V) : ∃ q : ℚ, M.neumannSolve d i = q := by
  choose Mq hMq using hMq
  choose dq hdq using hd
  set f : ℚ →+* ℝ := Rat.castHom ℝ
  have hMmap : (Matrix.of Mq).map f = M := by
    ext a b; simp [f, hMq a b]
  have hdmap : f ∘ dq = d := by
    funext a; simp [f, hdq a]
  set A : Matrix V V ℚ := 1 - Matrix.of Mq
  have hAmap : A.map f = 1 - M := by
    rw [← hMmap]; simp [A, Matrix.map_sub, Matrix.map_one]
  have hdetR : IsUnit (1 - M).det :=
    isUnit_det_one_sub_of_realRadius_lt_one ((realRadius_lt_one_iff M).2 hM)
  have hdet : IsUnit A.det := by
    have h1 : f A.det = (1 - M).det := by
      rw [RingHom.map_det]; exact congrArg det hAmap
    have h2 : A.det ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact hdetR.ne_zero h1.symm
    exact isUnit_iff_ne_zero.2 h2
  set yq : V → ℚ := A⁻¹ *ᵥ dq
  have hAy : A *ᵥ yq = dq := by
    simp only [yq, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  clear_value yq
  have hyq : yq = dq + Matrix.of Mq *ᵥ yq := by
    have : (1 - Matrix.of Mq) *ᵥ yq = dq := hAy
    rw [sub_mulVec, one_mulVec] at this
    rw [← this]; abel
  have hy : f ∘ yq = d + M *ᵥ (f ∘ yq) := by
    funext a
    have h1 := congrArg f (congrFun hyq a)
    have h2 : f ((Matrix.of Mq *ᵥ yq) a) = (M *ᵥ (f ∘ yq)) a := by
      rw [RingHom.map_mulVec, hMmap]
    simp only [Pi.add_apply, map_add, h2] at h1
    simpa [← hdmap] using h1
  refine ⟨yq i, ?_⟩
  rw [← eq_neumannSolve_of_spectralRadius_lt_one hM hy]
  simp [f]

/-- **Subcriticality at rational data is one rational linear solve.** For an entrywise-nonnegative
matrix `M` with rational entries and a rational source `d` strictly positive at every coordinate,
`ρ(M) < 1` holds if and only if the affine system `y = d + M·y` has a solution `y` with rational
coordinates, strictly positive at every coordinate. -/
theorem spectralRadius_lt_one_iff_exists_rat_affine {M : Matrix V V ℝ} {d : V → ℝ}
    (hM0 : ∀ i j, 0 ≤ M i j) (hMq : ∀ i j, ∃ q : ℚ, M i j = q) (hdq : ∀ i, ∃ q : ℚ, d i = q)
    (hd : ∀ i, 0 < d i) :
    spectralRadius ℂ (M.map Complex.ofReal) < 1 ↔
      ∃ y : V → ℚ, (∀ i, 0 < y i) ∧ ∀ i, (y i : ℝ) = d i + (M *ᵥ fun j => (y j : ℝ)) i := by
  constructor
  · intro hM
    choose y hy using exists_ratCast_eq_neumannSolve hM hMq hdq
    obtain ⟨z, hz0, hz, -⟩ := exists_affine_of_spectralRadius_lt_one hM0 hM fun j => (hd j).le
    have hzE : z = M.neumannSolve d := eq_neumannSolve_of_spectralRadius_lt_one hM hz
    have hyfun : (fun j => (y j : ℝ)) = M.neumannSolve d := by
      funext j; exact (hy j).symm
    have hE := neumannSolve_affine hM d
    refine ⟨y, fun i => ?_, fun i => ?_⟩
    · have hpos : (0 : ℝ) < y i := by
        rw [← hy i, hE, ← hzE]
        have : 0 ≤ (M *ᵥ z) i := by
          simp only [mulVec, dotProduct]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hM0 i j) (hz0 j)
        simp only [Pi.add_apply]
        linarith [hd i]
      exact_mod_cast hpos
    · rw [hyfun, ← hy i]
      exact congrFun hE i
  · rintro ⟨y, hy0, hy⟩
    obtain ⟨c, hc0, hcd⟩ := Finite.exists_pos_le_of_forall_pos hd
    have hR : M.realRadius < 1 :=
      realRadius_lt_one_of_affine_le (z := fun j => (y j : ℝ)) hM0 hc0 hcd
        (fun i => by exact_mod_cast (hy0 i).le) (fun i => (hy i).symm.le)
    exact (realRadius_lt_one_iff M).1 hR

end Matrix
