/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.Reachability
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import PricedGrammars.Classical.NonnegMatrix.Basic

/-!
# Lumping a matrix along a map of indices: the spectrum is contained, the radius is kept

Let `ψ : V → W` be a map of finite index sets and `P = (1 : Matrix W W R).submatrix ψ id` its
fiber-indicator matrix (`P i b = 1` when `ψ i = b`, else `0`). A square matrix `M'` on `W` is a
*lumping* of a square matrix `M` on `V` along `ψ` when `M * P = P * M'`: for every fine index
`i` and coarse index `b`, the mass of row `i` of `M` on the fiber over `b` is `M' (ψ i) b`. In
graph language the fibres form an equitable partition with quotient matrix `M'`; in Markov chain
language the chain is lumpable with lumped kernel `M'`.

## Main results

* `Matrix.mul_one_submatrix_apply`, `Matrix.one_submatrix_mul_apply` — the two sides of the lumping
  equation, entrywise.
* `Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul` — from `A * P = P * B`, `A ^ k * P = P * B ^ k`.
* `Matrix.lumping_blockOn` — the block on the preimage of a set of coarse indices lumps to the
  block on that set.
* `Matrix.mem_spectrum_iff_exists_mulVec_eq_smul` — over a field, the spectrum of a matrix is
  its set of eigenvalues.
* `Matrix.spectrum_subset_of_lumping` — **the spectrum of a lumping is contained in the spectrum
  of the matrix**, over any field, when `ψ` is onto.
* `Matrix.spectralRadius_eq_of_lumping` — **lumping keeps the spectral radius** of a nonnegative
  real matrix, when `ψ` is onto.
* `Matrix.spectralRadius_blockOn_preimage_eq_of_lumping` — the same, block by block.

## Modeling decisions

* The lumping equation is `M * P = P * M'` with `P` written as `(1 : Matrix W W R).submatrix ψ id`,
  so that no new object is introduced; on rows this is the column-summed form
  `M' (ψ i) b = ∑ j with ψ j = b, M i j`, and `ψ` onto is needed for it to determine every row
  of `M'`.
* Spectral radii are taken over `ℂ` of the entrywise complexification `M.map Complex.ofReal`,
  and compared through Gelfand's formula for the `L∞` operator norm.

## Scope

* The spectrum statement is an inclusion; no equality is claimed, and the characteristic-polynomial
  divisibility that sharpens it is not proved.
* The radius identity needs `M` nonnegative (so the `L∞` norm of a power is its largest row sum,
  which lumping keeps) and `ψ` onto (a coarse row that is no image row is unconstrained).
* Nothing is claimed about eigenvectors beyond the lift `v ↦ P *ᵥ v` used in the proof.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), §2.3 (equitable
  partitions and interlacing quotients).
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer (2001), §9.3.
* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand (1960), §6.3.

## Tags

lumpable, equitable partition, quotient matrix, spectral radius, spectrum
-/

@[expose] public section

open scoped Matrix.Norms.Operator NNReal
open Filter

namespace Matrix

variable {V W : Type*} [Fintype V] [DecidableEq W]

section Algebra

variable {R : Type*} [CommSemiring R]

/-- The right side of the lumping equation: `(M * P) i b` is the mass of row `i` on the fiber
of `ψ` over `b`. -/
theorem mul_one_submatrix_apply (ψ : V → W) (M : Matrix V V R) (i : V) (b : W) :
    (M * (1 : Matrix W W R).submatrix ψ id) i b =
      ∑ j ∈ Finset.univ.filter (fun j => ψ j = b), M i j := by
  simp only [mul_apply, submatrix_apply, id, one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]

omit [Fintype V] in
/-- The left side of the lumping equation: `(P * N) i b` is the entry of `N` at `(ψ i, b)`. -/
theorem one_submatrix_mul_apply [Fintype W] (ψ : V → W) (N : Matrix W W R) (i : V) (b : W) :
    ((1 : Matrix W W R).submatrix ψ id * N) i b = N (ψ i) b := by
  simp [mul_apply, one_apply]

/-- **Intertwining passes to powers**: if `A * P = P * B`, then `A ^ k * P = P * B ^ k`. -/
theorem pow_mul_eq_mul_pow_of_mul_eq_mul [DecidableEq V] [Fintype W] {A : Matrix V V R}
    {B : Matrix W W R} {P : Matrix V W R} (h : A * P = P * B) (k : ℕ) :
    A ^ k * P = P * B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc,
      ← pow_succ']

end Algebra

section Spectrum

variable {K : Type*} [Field K]

/-- Over a field, `c` lies in the spectrum of a square matrix exactly when it is an eigenvalue. -/
theorem mem_spectrum_iff_exists_mulVec_eq_smul [DecidableEq V] (A : Matrix V V K) (c : K) :
    c ∈ spectrum K A ↔ ∃ v ≠ 0, A *ᵥ v = c • v := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- **The spectrum of a lumping is contained in the spectrum of the matrix.** If `ψ` is onto and
`M * P = P * M'`, every eigenvalue of `M'` is an eigenvalue of `M`: an eigenvector `v` of `M'`
lifts to the eigenvector `P *ᵥ v` of `M`. -/
theorem spectrum_subset_of_lumping [DecidableEq V] [Fintype W] {ψ : V → W}
    (hψ : Function.Surjective ψ) {M : Matrix V V K} {M' : Matrix W W K}
    (h : M * (1 : Matrix W W K).submatrix ψ id = (1 : Matrix W W K).submatrix ψ id * M') :
    spectrum K M' ⊆ spectrum K M := by
  intro c hc
  obtain ⟨v, hv, hMv⟩ := (mem_spectrum_iff_exists_mulVec_eq_smul M' c).1 hc
  refine (mem_spectrum_iff_exists_mulVec_eq_smul M c).2 ⟨(1 : Matrix W W K).submatrix ψ id *ᵥ v,
    ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hv
    obtain ⟨i, rfl⟩ := hψ b
    intro h0
    apply hb
    simpa [mulVec, dotProduct, one_apply] using congrFun h0 i
  · rw [mulVec_mulVec, h, ← mulVec_mulVec, hMv, mulVec_smul]

end Spectrum

section Radius

variable [DecidableEq V] [Fintype W] {ψ : V → W}

omit [DecidableEq V] in
/-- **Blocks lump**: if `M * P = P * M'`, the block of `M` on the preimage of a set `C` of coarse
indices lumps to the block of `M'` on `C`. -/
theorem lumping_blockOn {M : Matrix V V ℝ} {M' : Matrix W W ℝ}
    (h : M * (1 : Matrix W W ℝ).submatrix ψ id = (1 : Matrix W W ℝ).submatrix ψ id * M')
    (C : Set W) :
    M.blockOn (ψ ⁻¹' C) * (1 : Matrix W W ℝ).submatrix ψ id =
      (1 : Matrix W W ℝ).submatrix ψ id * M'.blockOn C := by
  have hrow : ∀ i b, M' (ψ i) b = ∑ j ∈ Finset.univ.filter (fun j => ψ j = b), M i j := by
    intro i b
    have := congrFun (congrFun h i) b
    rw [mul_one_submatrix_apply, one_submatrix_mul_apply] at this
    exact this.symm
  ext i b
  rw [mul_one_submatrix_apply, one_submatrix_mul_apply]
  by_cases hi : ψ i ∈ C
  · by_cases hb : b ∈ C
    · rw [blockOn_of_mem hi hb, hrow i b]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ∈ ψ ⁻¹' C := by
        rw [Set.mem_preimage, (Finset.mem_filter.mp hj).2]
        exact hb
      exact blockOn_of_mem (show i ∈ ψ ⁻¹' C from hi) hj'
    · rw [blockOn_of_notMem_right hb]
      refine Finset.sum_eq_zero fun j hj => blockOn_of_notMem_right ?_
      rw [Set.mem_preimage, (Finset.mem_filter.mp hj).2]
      exact hb
  · rw [blockOn_of_notMem_left hi]
    exact Finset.sum_eq_zero fun j _ =>
      blockOn_of_notMem_left (show i ∉ ψ ⁻¹' C from hi)

/-- **Lumping keeps the spectral radius.** If `ψ` is onto, `M` is nonnegative and
`M * P = P * M'`, then `M` and `M'` have the same spectral radius. -/
theorem spectralRadius_eq_of_lumping (hψ : Function.Surjective ψ) {M : Matrix V V ℝ}
    {M' : Matrix W W ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (h : M * (1 : Matrix W W ℝ).submatrix ψ id = (1 : Matrix W W ℝ).submatrix ψ id * M') :
    spectralRadius ℂ (M.map Complex.ofReal) = spectralRadius ℂ (M'.map Complex.ofReal) := by
  have hnorm : ∀ k : ℕ, ‖(M.map Complex.ofReal) ^ k‖₊ = ‖(M'.map Complex.ofReal) ^ k‖₊ := by
    intro k
    rw [map_ofReal_pow, map_ofReal_pow, linfty_opNNNorm_map_ofReal,
      linfty_opNNNorm_map_ofReal, linfty_opNNNorm_def, linfty_opNNNorm_def]
    have hk : ∀ i b, (M' ^ k) (ψ i) b =
        ∑ j ∈ Finset.univ.filter (fun j => ψ j = b), (M ^ k) i j := by
      intro i b
      have := congrFun (congrFun (pow_mul_eq_mul_pow_of_mul_eq_mul h k) i) b
      rw [mul_one_submatrix_apply, one_submatrix_mul_apply] at this
      exact this.symm
    have hMk := pow_apply_nonneg hM k
    have hM'k : ∀ (i : V) (b : W), 0 ≤ (M' ^ k) (ψ i) b := fun i b => by
      rw [hk i b]
      exact Finset.sum_nonneg fun j _ => hMk i j
    have hrow : ∀ i : V, ∑ j, ‖(M ^ k) i j‖₊ = ∑ b, ‖(M' ^ k) (ψ i) b‖₊ := by
      intro i
      apply NNReal.eq
      push_cast
      simp_rw [Real.norm_of_nonneg (hMk i _), Real.norm_of_nonneg (hM'k i _), hk i]
      exact (Finset.sum_fiberwise Finset.univ ψ (fun j => (M ^ k) i j)).symm
    have hsup : ∀ f : W → ℝ≥0, Finset.univ.sup f = Finset.univ.sup (f ∘ ψ) := fun f => by
      rw [← Finset.sup_image, Finset.image_univ_of_surjective hψ]
    rw [hsup]
    exact congrArg Finset.univ.sup (funext hrow)
  have t₁ := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (M.map Complex.ofReal)
  have t₂ := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (M'.map Complex.ofReal)
  simp only [← hnorm] at t₂
  exact tendsto_nhds_unique t₁ t₂

/-- **Lumping keeps the spectral radius, block by block.** If `ψ` is onto, `M` is nonnegative and
`M * P = P * M'`, the block of `M` on the preimage of a set `C` of coarse indices has the spectral
radius of the block of `M'` on `C`. -/
theorem spectralRadius_blockOn_preimage_eq_of_lumping (hψ : Function.Surjective ψ)
    {M : Matrix V V ℝ} {M' : Matrix W W ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (h : M * (1 : Matrix W W ℝ).submatrix ψ id = (1 : Matrix W W ℝ).submatrix ψ id * M')
    (C : Set W) :
    spectralRadius ℂ ((M.blockOn (ψ ⁻¹' C)).map Complex.ofReal) =
      spectralRadius ℂ ((M'.blockOn C).map Complex.ofReal) :=
  spectralRadius_eq_of_lumping hψ (blockOn_nonneg hM _) (lumping_blockOn h C)

end Radius

end Matrix
