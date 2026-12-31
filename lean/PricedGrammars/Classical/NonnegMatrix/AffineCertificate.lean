/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Basic
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import PricedGrammars.Classical.NonnegMatrix.SpectralRadius

/-!
# The affine certificate at spectral radius below one

An affine certificate for a real matrix `M` and a real vector `d` is a solution `x` of
`x = d + M·x`. This file shows that spectral radius below one alone yields the certificate: the
Neumann series `Σ_k M^k·d` converges coordinatewise, solves the affine system, and is its only
solution.

## Main results

* `Matrix.summable_pow_mulVec_of_spectralRadius_lt_one` — under `ρ(M) < 1`, each coordinate of
  the vector Neumann series `Σ_k (M^k·d) i` is summable, for every real `d`.
* `neumannSolve_affine` — under `ρ(M) < 1`, the Neumann series `neumannSolve M d` solves
  `E = d + M·E`, for every real `d`.
* `eq_neumannSolve_of_spectralRadius_lt_one` — under `ρ(M) < 1`, every solution of
  `y = d + M·y` is the Neumann series (no sign condition).
* `hasSum_neumannSolve` — under `ρ(M) < 1`, the coordinate `E i` of the solution is the sum
  `Σ_k (M^k·d) i`.
* `Matrix.exists_nonneg_eq_mulVec_on_of_blockOn_lt_one` — for a nonnegative `M` and a set of
  indices whose block has radius below one, `κ = M κ` on the set has a nonnegative solution with
  `κ` given, nonnegative, outside it.

The sign statements live beside the Gelfand bound: `Matrix.exists_affine_of_spectralRadius_lt_one`
(an entrywise-nonnegative matrix and a nonnegative `d` give a nonnegative, unique solution) and
`Matrix.spectralRadius_lt_one_iff_exists_affine` (an entrywise-nonnegative matrix on a nonempty
index type is subcritical if and only if it admits a nonnegative certificate at `d = 1`), in
`PricedGrammars.Classical.NonnegMatrix.SpectralRadius`.

## Modeling decisions

* **Matrices only.** The results are about a real matrix `M` indexed by a finite type `V`;
  subcriticality is read as `spectralRadius ℂ (M.map Complex.ofReal) < 1`, the spectral radius
  of the complexified matrix. On a set of indices it is that of `Matrix.blockOn M L`.
* **Source vectors are real**, and a certificate is an equation between functions `V → ℝ`
  (`E = d + M·E`), with the solution named as `neumannSolve M d`.

## Scope

Every result here assumes a spectral radius below one, of `M` or of its block on a set, and claims
nothing at radius one or above. Of the results on the whole of `M`, none asserts nonnegativity of
the solution: the sign statement, which needs `M` and `d` entrywise nonnegative, is the cited one in
`PricedGrammars.Classical.NonnegMatrix.SpectralRadius`. The block statement asks `M` entrywise
nonnegative and claims no uniqueness. Nothing is claimed for infinite index sets, and nothing here
derives a radius below one.

## Implementation notes

Everything follows from the Gelfand bound in
`PricedGrammars.Classical.NonnegMatrix.SpectralRadius`: `ρ(M) < 1` makes every entry
of the powers summable (`Matrix.summable_pow_apply_of_spectralRadius_lt_one`, which is
Gelfand's `limsup` bound against a geometric), and entrywise summability is exactly the
hypothesis of the Neumann solution `neumannSolve`. No Perron–Frobenius theory, no eigenvector,
and no irreducibility.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013, ch. 5
  (the Neumann series).
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  ch. 6 (M-matrices).

## Tags

spectral radius, Neumann series, affine certificate, nonnegative matrix
-/

@[expose] public section

open scoped BigOperators Topology ENNReal NNReal

open Matrix Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {M : Matrix V V ℝ} {d : V → ℝ}

/-! ### Summability, from the spectral radius alone -/

/-- The vector Neumann series converges coordinatewise. Here `M` has spectral radius below one. -/
theorem summable_pow_mulVec_of_spectralRadius_lt_one (hM : spectralRadius ℂ (M.map Complex.ofReal)
    < 1)
    (d : V → ℝ) (i : V) : Summable fun k => ((M ^ k) *ᵥ d) i :=
  Matrix.summable_pow_mulVec_of_summable_apply
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one hM) d i

/-! ### The solution and its sign -/

/-- **The certificate, explicitly.** For a matrix of spectral radius below one and any real
vector `d`, the Neumann series solves the affine system. -/
theorem neumannSolve_affine (hM : spectralRadius ℂ (M.map Complex.ofReal) < 1)
    (d : V → ℝ) : neumannSolve M d = d + M *ᵥ neumannSolve M d :=
  neumannSolve_eq (Matrix.summable_pow_apply_of_spectralRadius_lt_one hM) d

/-- **The certificate is unique.** Under `ρ(M) < 1` every solution of the
affine system is the Neumann series, so "the" certificate is well defined and
no sign condition is needed to determine it. -/
theorem eq_neumannSolve_of_spectralRadius_lt_one
    (hM : spectralRadius ℂ (M.map Complex.ofReal) < 1) {y : V → ℝ}
    (hy : y = d + M *ᵥ y) : y = neumannSolve M d :=
  eq_neumannSolve (Matrix.summable_pow_apply_of_spectralRadius_lt_one hM) hy

/-- The Neumann series is read coordinatewise: `E i = Σ_k (M^k·d) i`. Here `M` has spectral radius
below one. -/
theorem hasSum_neumannSolve (hM : spectralRadius ℂ (M.map Complex.ofReal) < 1)
    (d : V → ℝ) (i : V) :
    HasSum (fun k => ((M ^ k) *ᵥ d) i) (neumannSolve M d i) :=
  (Matrix.summable_pow_mulVec_of_spectralRadius_lt_one hM d i).hasSum

/-! ### The equation on a block of radius below one -/

/-- **Solving `κ = M κ` on a subcritical block.** For a nonnegative matrix `M`, a set `L` of
indices whose block has spectral radius below one and a vector `lam` nonnegative outside `L`, there
is a nonnegative `κ` equal to `lam` outside `L` with `(M κ)_R = κ R` at every `R ∈ L`. -/
theorem exists_nonneg_eq_mulVec_on_of_blockOn_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) {L : Set V}
    (hρ : spectralRadius ℂ ((Matrix.blockOn M L).map Complex.ofReal) < 1) {lam : V → ℝ}
    (hlam : ∀ S, S ∉ L → 0 ≤ lam S) :
    ∃ κ : V → ℝ, (∀ S, 0 ≤ κ S) ∧ (∀ S, S ∉ L → κ S = lam S) ∧ ∀ R ∈ L, (M *ᵥ κ) R = κ R := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : V → ℝ, ∀ R, β R = ∑ S, if S ∈ L then 0 else M R S * lam S :=
    ⟨_, fun _ => rfl⟩
  have hβ0 : ∀ R, 0 ≤ β R := fun R => by
    rw [hβ]
    refine Finset.sum_nonneg fun S _ => ?_
    split_ifs with hS
    · exact le_rfl
    · exact mul_nonneg (hM R S) (hlam S hS)
  obtain ⟨ν, hν⟩ : ∃ ν : V → ℝ, ν = Matrix.neumannSolve (Matrix.blockOn M L) β := ⟨_, rfl⟩
  have hν0 : ∀ R, 0 ≤ ν R := fun R => by
    rw [hν]; exact Matrix.neumannSolve_nonneg (Matrix.blockOn_nonneg hM L) hβ0 R
  have hνe : ν = β + Matrix.blockOn M L *ᵥ ν := by
    rw [hν]; exact Matrix.neumannSolve_affine hρ β
  obtain ⟨κ, hκd⟩ : ∃ κ : V → ℝ, ∀ S, κ S = if S ∈ L then ν S else lam S := ⟨_, fun _ => rfl⟩
  refine ⟨κ, fun S => ?_, fun S hS => by rw [hκd, if_neg hS], fun R hR => ?_⟩
  · rw [hκd]; split_ifs with hS
    · exact hν0 S
    · exact hlam S hS
  rw [hκd, if_pos hR]
  have h1 := congrFun hνe R
  rw [Pi.add_apply, hβ] at h1
  rw [h1]
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ L
  · rw [hκd, if_pos hS, if_pos hS, Matrix.blockOn_of_mem hR hS, zero_add]
  · rw [hκd, if_neg hS, if_neg hS, Matrix.blockOn_of_notMem_right hS, zero_mul, add_zero]

end Matrix
