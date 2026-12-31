/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import PricedGrammars.Classical.NonnegMatrix.Basic
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity

/-!
# Continuity of the spectral radius of real matrices

The spectral radius of a real square matrix, read through its complexification, is continuous in
the matrix; cutting a principal block is continuous; and two sequences of real matrices that stay
in a fixed entrywise box and approach each other have real spectral radii that approach each
other. These are the continuity facts a statement about the root of a one-parameter family of
matrices rests on.

## Main results

* `lipschitzWith_map_ofReal` — complexification is an isometry for the `L∞` operator norm,
  hence `1`-Lipschitz.
* `continuous_spectralRadius_real`, `continuous_toReal_spectralRadius_real` — on a nonempty
  index type, the spectral radius of a **real** matrix is continuous in the matrix.
* `Matrix.continuous_blockOn` — cutting a principal block is continuous.
* `Matrix.tendsto_realRadius_sub_of_entries` — two sequences of real matrices
  eventually in a fixed entrywise box `[0, B]`, with entrywise difference tending to zero, have
  real spectral radii whose difference tends to zero.

## Modeling decisions

* **Matrices only.** The statements are about real square matrices on a finite
  index type (nonempty where the spectral radius is read): single matrices
  (`lipschitzWith_map_ofReal`, `continuous_spectralRadius_real`,
  `Matrix.continuous_blockOn`) or `ℕ`-indexed sequences of entrywise bounded matrices
  (`Matrix.tendsto_realRadius_sub_of_entries`).

## Scope

Continuity only, with no modulus: no monotonicity of the spectral radius along a family, no limit
at a critical endpoint and no rate is stated. The band statement needs both sequences eventually
in one fixed entrywise box.

## Implementation notes

### Why no irreducibility is needed

`Matrix.continuous_spectralRadius_matrix` is proved for an arbitrary square
complex matrix, with neither irreducibility nor nonnegativity — the two halves are Gelfand's
formula and a root-separation bound on the characteristic polynomial. This file transfers it
along `A ↦ A.map ofReal`, which is an isometry. So continuity of the spectral radius along a
family of real matrices needs only entrywise continuity of the family.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013
  (continuity of the eigenvalues of a matrix).

## Tags

spectral radius, continuity, matrix family, principal block
-/

@[expose] public section

open scoped BigOperators Topology Matrix.Norms.Operator ENNReal NNReal

open Matrix Filter

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The spectral radius of a real matrix is continuous in the matrix -/

/-- The entrywise complexification is an isometry for the `L∞` operator norm,
hence `1`-Lipschitz — and in particular continuous. -/
theorem lipschitzWith_map_ofReal :
    LipschitzWith 1 fun A : Matrix V V ℝ => A.map Complex.ofReal := by
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  have hsub : A.map Complex.ofReal - B.map Complex.ofReal = (A - B).map Complex.ofReal := by
    ext i j
    simp [Matrix.map_apply, Matrix.sub_apply]
  have hnorm : ‖(A - B).map Complex.ofReal‖₊ = ‖A - B‖₊ := Matrix.linfty_opNNNorm_map_ofReal (A - B)
  have hreal : ‖(A - B).map Complex.ofReal‖ = ‖A - B‖ := by
    rw [← coe_nnnorm, ← coe_nnnorm, hnorm]
  rw [dist_eq_norm, dist_eq_norm, hsub]
  simpa using hreal.le

/-- **Continuity of the spectral radius, on real matrices.** No nonnegativity, no
irreducibility, no reducibility restriction: the underlying statement is
`continuous_spectralRadius_matrix`, and complexification is an isometry. -/
theorem continuous_spectralRadius_real [Nonempty V] :
    Continuous fun A : Matrix V V ℝ => spectralRadius ℂ (A.map Complex.ofReal) :=
  (continuous_spectralRadius_matrix (V := V)).comp lipschitzWith_map_ofReal.continuous

/-- **Continuity of the spectral radius of real matrices, read as a real number.** -/
theorem continuous_toReal_spectralRadius_real [Nonempty V] :
    Continuous fun A : Matrix V V ℝ => (spectralRadius ℂ (A.map Complex.ofReal)).toReal :=
  (continuous_toReal_spectralRadius (V := V)).comp lipschitzWith_map_ofReal.continuous

open scoped BigOperators ENNReal in
open Matrix in
/-- **Cutting a principal block is continuous.** -/
theorem continuous_blockOn {V : Type*} (C : Finset V) :
    Continuous fun A : Matrix V V ℝ ↦ A.blockOn (C : Set V) := by
  refine continuous_matrix fun i j => ?_
  by_cases hi : i ∈ (C : Set V)
  · by_cases hj : j ∈ (C : Set V)
    · simp only [Matrix.blockOn_of_mem hi hj]
      exact continuous_apply_apply i j
    · simp only [Matrix.blockOn_of_notMem_right hj]
      exact continuous_const
  · simp only [Matrix.blockOn_of_notMem_left hi]
    exact continuous_const

open scoped Uniformity in
/-- **Uniform closing of a spectral band.** If two sequences of real matrices stay eventually in
a fixed entrywise box `[0, B]` and their entrywise difference tends to zero, the difference of
their real spectral radii tends to zero. -/
theorem tendsto_realRadius_sub_of_entries {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {X Y : ℕ → Matrix V V ℝ} (B : V → V → ℝ)
    (hX : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (i j : V), X n i j ∈ Set.Icc (0 : ℝ) (B i j))
    (hY : ∀ᶠ (n : ℕ) in Filter.atTop, ∀ (i j : V), Y n i j ∈ Set.Icc (0 : ℝ) (B i j))
    (hXY : ∀ (i j : V), Filter.Tendsto (fun n ↦ X n i j - Y n i j) Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun n ↦ Matrix.realRadius (X n) -
    Matrix.realRadius (Y n)) Filter.atTop (nhds (0 : ℝ)) := by
  set K : Set (Matrix V V ℝ) := Set.univ.pi fun i => Set.univ.pi fun j => Set.Icc 0 (B i j)
  have hK : IsCompact K := isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc
  have hf : Continuous fun A : Matrix V V ℝ => realRadius A :=
    Matrix.continuous_toReal_spectralRadius_real
  have huc : UniformContinuousOn (fun A : Matrix V V ℝ => realRadius A) K :=
    hK.uniformContinuousOn_of_continuous hf.continuousOn
  have hunif : Tendsto (fun n => (X n, Y n)) atTop (𝓤 (Matrix V V ℝ)) := by
    change Tendsto _ _ (𝓤 (V → V → ℝ))
    rw [Pi.uniformity]
    refine tendsto_iInf.2 fun i => tendsto_comap_iff.2 ?_
    change Tendsto (fun n => (X n i, Y n i)) atTop (𝓤 (V → ℝ))
    rw [Pi.uniformity]
    refine tendsto_iInf.2 fun j => tendsto_comap_iff.2 ?_
    refine tendsto_uniformity_iff_dist_tendsto_zero.2 ?_
    simpa [Real.dist_eq] using (hXY i j).abs
  have hpair : Tendsto (fun n => (X n, Y n)) atTop (𝓤 (Matrix V V ℝ) ⊓ 𝓟 (K ×ˢ K)) := by
    refine tendsto_inf.2 ⟨hunif, tendsto_principal.2 ?_⟩
    filter_upwards [hX, hY] with n hn hn'
    exact ⟨fun i _ j _ => hn i j, fun i _ j _ => hn' i j⟩
  have hcomp := Tendsto.comp huc hpair
  have hdist := tendsto_uniformity_iff_dist_tendsto_zero.1 hcomp
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  simpa [Real.dist_eq, Function.comp_def] using hdist

end Matrix
