/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.RealRadius

/-!
# The Neumann solve stays in every subfield that holds the data

For a real matrix `M` of spectral radius below one and a source vector `d`, the solution
`Σ_k M^k·d` of the affine system `y = d + M·y` has every coordinate in each subfield `K` of `ℝ`
that contains the entries of `M` and of `d`: the square linear system `(1 − M)·y = d` has its
coefficients in `K` and a nonzero determinant, so it is solved inside `K`.

## Main results

* `Matrix.neumannSolve_mem` — under `ρ(M) < 1`, for every subfield `K` of `ℝ` holding every
  entry of `M` and of `d`, every coordinate of `neumannSolve M d` lies in `K`.

## Modeling decisions

* **A subfield of `ℝ`** is Mathlib's `Subfield ℝ`; the rational numbers are the case
  `K = (algebraMap ℚ ℝ).fieldRange`, so `Matrix.exists_ratCast_eq_neumannSolve` is the case
  of rational data, and the real algebraic numbers `(algebraicClosure ℚ ℝ).toSubfield` give
  algebraic data in, algebraic solution out. A field `F` with a map into `ℝ` enters through the
  range of that map.
* **Subcriticality** is `spectralRadius ℂ (M.map Complex.ofReal) < 1`, as throughout the folder;
  no sign condition on `M` or `d` is asked.

## Scope

* Finite index types only; the statement says in which field the solution lies, not how it is
  computed nor how large its description is.
* At `ρ(M) ≥ 1` nothing is claimed here.

## Tags

Neumann series, subfield, field of definition, affine system
-/

@[expose] public section

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The Neumann solve lies in the field of the data.** For a real matrix `M` of spectral radius
below one and a vector `d`, every coordinate of the solution `Σ_k M^k·d` of `y = d + M·y` lies in
every subfield of `ℝ` that contains the entries of `M` and of `d`; the system is solved inside
the subfield, where `1 − M` is invertible because its determinant is the nonzero real one. -/
theorem neumannSolve_mem (K : Subfield ℝ) {M : Matrix V V ℝ} {d : V → ℝ}
    (hM : spectralRadius ℂ (M.map Complex.ofReal) < 1) (hMK : ∀ i j, M i j ∈ K)
    (hd : ∀ i, d i ∈ K) (i : V) : M.neumannSolve d i ∈ K := by
  set f : K →+* ℝ := K.subtype
  set Mq : Matrix V V K := Matrix.of fun a b ↦ ⟨M a b, hMK a b⟩
  set dq : V → K := fun a ↦ ⟨d a, hd a⟩
  have hMmap : Mq.map f = M := by ext a b; rfl
  have hdmap : f ∘ dq = d := by funext a; rfl
  set A : Matrix V V K := 1 - Mq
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
  set yq : V → K := A⁻¹ *ᵥ dq
  have hAy : A *ᵥ yq = dq := by
    simp only [yq, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  clear_value yq
  have hyq : yq = dq + Mq *ᵥ yq := by
    have : (1 - Mq) *ᵥ yq = dq := hAy
    rw [sub_mulVec, one_mulVec] at this
    rw [← this]; abel
  have hy : f ∘ yq = d + M *ᵥ (f ∘ yq) := by
    funext a
    have h1 := congrArg f (congrFun hyq a)
    have h2 : f ((Mq *ᵥ yq) a) = (M *ᵥ (f ∘ yq)) a := by
      rw [RingHom.map_mulVec, hMmap]
    simp only [Pi.add_apply, map_add, h2] at h1
    simpa [← hdmap] using h1
  rw [← eq_neumannSolve_of_spectralRadius_lt_one hM hy]
  exact (yq i).2

end Matrix
