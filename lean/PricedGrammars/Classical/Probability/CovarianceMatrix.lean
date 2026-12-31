/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

/-!
# Covariance matrices, the matrix Cauchy–Schwarz inequality and the information inequality

For finite families `X : ι → Ω → ℝ` and `Y : κ → Ω → ℝ` of square-integrable real random
variables, write `Cov(X)` for the covariance matrix and `Cov(X, Y)` for the cross-covariance
matrix. This file proves the matrix Cauchy–Schwarz inequality

  `Cov(X, Y) Cov(Y)⁻¹ Cov(Y, X) ⪯ Cov(X)` (Loewner order),

with equality exactly when `X − E[X] = Cov(X, Y) Cov(Y)⁻¹ (Y − E[Y])` almost surely, and its
information-inequality corollary: when `Cov(X, Y) = 1`, `Cov(Y)⁻¹ ⪯ Cov(X)`.

For independent vectors it also proves that sample means are tight at the scale `1/√n`, and that
suitably weighted sums of them converge in probability.

## Main definitions

* `ProbabilityTheory.crossCovMatrix X Y μ` — the matrix of `cov[X i, Y j; μ]`.
* `ProbabilityTheory.covMatrix X μ` — the covariance matrix, `crossCovMatrix X X μ`.
* `ProbabilityTheory.vecLp X ω` — the family `X` read as one `EuclideanSpace ℝ ι`-valued random
  vector.

## Main results

* `ProbabilityTheory.transpose_crossCovMatrix` — `Cov(X, Y)ᵀ = Cov(Y, X)`.
* `ProbabilityTheory.posSemidef_covMatrix` — a covariance matrix of square-integrable variables
  is positive semidefinite (finite measure).
* `ProbabilityTheory.crossCovMatrix_mulVec_left`, `ProbabilityTheory.crossCovMatrix_mulVec_right`
  — the linear rule `Cov(AX, Y) = A Cov(X, Y)`, `Cov(X, BY) = Cov(X, Y) Bᵀ`.
* `ProbabilityTheory.covMatrix_eq_zero_iff` — `Cov(X) = 0` iff every `X i` is almost surely
  equal to its mean (probability measure).
* `ProbabilityTheory.covMatrix_residual_eq` — the residual `R = X − Cov(X, Y) Cov(Y)⁻¹ Y` has
  `Cov(R) = Cov(X) − Cov(X, Y) Cov(Y)⁻¹ Cov(X, Y)ᵀ`.
* `ProbabilityTheory.posSemidef_covMatrix_sub_crossCovMatrix` — **matrix Cauchy–Schwarz**.
* `ProbabilityTheory.covMatrix_eq_crossCovMatrix_iff` — its equality case.
* `ProbabilityTheory.posSemidef_covMatrix_sub_inv`, `ProbabilityTheory.covMatrix_eq_inv_iff` —
  **the information inequality** `Cov(X, Y) = 1 ⇒ Cov(Y)⁻¹ ⪯ Cov(X)`, and its equality case
  `X − E[X] = Cov(Y)⁻¹ (Y − E[Y])` almost surely.
* `ProbabilityTheory.covMatrix_sub_inv_eq` — for centred square-integrable `ψ`, `ℓ` with
  `𝔼[ψ ℓᵀ] = Id`, `Cov(ψ) − 𝔼[ℓ ℓᵀ]⁻¹` is the covariance matrix of `ψ − 𝔼[ℓ ℓᵀ]⁻¹ℓ`, a reading of
  `ProbabilityTheory.covMatrix_residual_eq`.
* `ProbabilityTheory.variance_fun_sum_mul` — `Var(Σ a_i X_i) = Σ_{i,j} a_i a_j cov[X i, X j]`.
* `ProbabilityTheory.variance_inner_vecLp` — the variance of a projection `⟪vecLp X, a⟫` is the
  quadratic form `aᵀ Cov(X) a`; `ProbabilityTheory.integral_vecLp` — the vector reading integrates
  coordinatewise.
* `ProbabilityTheory.meas_le_sqrt_mul_norm_sampleMean_sub` — Chebyshev tightness of the sample
  means of pairwise independent vectors with common coordinate means and variances.
* `ProbabilityTheory.tendstoInMeasure_sum_mul_of_tendsto_sqrt_mul` — a weighted sum of such
  vectors converges in probability under conditions on the weights.

## Modeling decisions

* Families are indexed functions `ι → Ω → ℝ` with `ι`, `κ` finite; a linear image `A X` is the
  family `fun i ω ↦ (A *ᵥ fun j ↦ X j ω) i`.
* The Loewner statements are written as `(B - A).PosSemidef`, which is by definition `A ≤ B`
  under Mathlib's scoped matrix order instances.
* `Cov(Y)⁻¹` is Mathlib's matrix inverse, which is `0` when `Cov(Y)` is singular. The residual
  identity and the inequality need no invertibility hypothesis: when `Cov(Y)` is singular the
  identity reads `Cov(R) = Cov(X)` and the inequality `Cov(X) ⪰ 0`; the equality case then reads
  `X = E[X]` almost surely.

## Scope

* Real-valued variables only; no complex or Hilbert-space-valued version.
* The inequality is the covariance form. No parametric Cramér–Rao bound (a score of a
  differentiable family of laws, an unbiased estimator) is stated: the information inequality is
  stated for any `Y` with `Cov(X, Y) = 1`, and identifying `Y` with a score is not done here
  (local asymptotic normality is in
  `PricedGrammars.Classical.Probability.HajekConvolution`).
* `posSemidef_covMatrix` and the matrix Cauchy–Schwarz inequality
  `posSemidef_covMatrix_sub_crossCovMatrix` need only a finite measure; the information
  inequality `posSemidef_covMatrix_sub_inv`, the equality cases and the zero-covariance criterion
  are stated for a probability measure.

## References

* A. Tripathi, *A matrix extension of the Cauchy–Schwarz inequality*, Economics Letters 63
  (1999), 1–3.
* E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer (1998), §2.6.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), ch. 8.

## Tags

covariance matrix, cross-covariance, Cauchy–Schwarz, Loewner order, information inequality
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

/-- The quadratic form of a square matrix, written as a double sum. -/
theorem Matrix.dotProduct_mulVec_self_eq_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (x : ι → ℝ) : x ⬝ᵥ M.mulVec x = ∑ i : ι, ∑ j : ι, x i * x j * M i j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

namespace ProbabilityTheory

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Definitions

/-- The cross-covariance matrix `Cov(X, Y)` of two families of real random variables: its
`(i, j)` entry is `cov[X i, Y j; μ]`. -/
noncomputable def crossCovMatrix (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (μ : Measure Ω) :
    Matrix ι κ ℝ :=
  Matrix.of fun i j => cov[X i, Y j; μ]

/-- The covariance matrix `Cov(X)` of a family of real random variables: its `(i, j)` entry is
`cov[X i, X j; μ]`. -/
noncomputable def covMatrix (X : ι → Ω → ℝ) (μ : Measure Ω) : Matrix ι ι ℝ :=
  crossCovMatrix X X μ

@[simp]
lemma crossCovMatrix_apply (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) (i : ι) (j : κ) :
    crossCovMatrix X Y μ i j = cov[X i, Y j; μ] := rfl

@[simp]
lemma covMatrix_apply (X : ι → Ω → ℝ) (i j : ι) : covMatrix X μ i j = cov[X i, X j; μ] := rfl

/-- **The transpose of a cross-covariance matrix** swaps the two families: `Cov(X, Y)ᵀ = Cov(Y, X)`.
-/
lemma transpose_crossCovMatrix (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) :
    (crossCovMatrix X Y μ)ᵀ = crossCovMatrix Y X μ := by
  ext i j
  exact covariance_comm _ _

lemma transpose_covMatrix (X : ι → Ω → ℝ) : (covMatrix X μ)ᵀ = covMatrix X μ :=
  transpose_crossCovMatrix X X

lemma isHermitian_covMatrix (X : ι → Ω → ℝ) : (covMatrix X μ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_covMatrix]

end Definitions

section FiniteMeasure

variable [IsFiniteMeasure μ] {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}

/-- **A covariance matrix is positive semidefinite**: its quadratic form at `a` is the variance of
`∑ i, a i * X i`. Here `μ` is a finite measure and every `X i` is square integrable. -/
theorem posSemidef_covMatrix [Finite ι] (hX : ∀ i, MemLp (X i) 2 μ) :
    (covMatrix X μ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_covMatrix X, fun a => ?_⟩
  have hY : ∀ i, MemLp (fun ω => a i * X i ω) 2 μ := fun i => (hX i).const_mul (a i)
  have hvar := variance_nonneg (fun ω => ∑ i, a i * X i ω) μ
  rw [← covariance_self (memLp_finsetSum _ fun i _ => hY i).aemeasurable,
    covariance_fun_sum_fun_sum hY hY] at hvar
  simp only [covariance_const_mul_left, covariance_const_mul_right] at hvar
  simp only [star_trivial, dotProduct, Matrix.mulVec, covMatrix_apply, Finset.mul_sum]
  refine hvar.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

omit [IsFiniteMeasure μ] in
/-- A linear image of square-integrable variables is square integrable. -/
lemma memLp_mulVec [Fintype ι] {ι' : Type*} (A : Matrix ι' ι ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (i : ι') :
    MemLp (fun ω => (A *ᵥ fun j => X j ω) i) 2 μ :=
  memLp_finsetSum _ fun j _ => (hX j).const_mul (A i j)

/-- **The linear rule on the left**: `Cov(AX, Y) = A Cov(X, Y)`. Here `μ` is a finite measure and
every `X i` and `Y j` is square integrable. -/
lemma crossCovMatrix_mulVec_left [Fintype ι] {ι' : Type*} (A : Matrix ι' ι ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) :
    crossCovMatrix (fun i ω => (A *ᵥ fun j => X j ω) i) Y μ = A * crossCovMatrix X Y μ := by
  ext i k
  simp only [crossCovMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_left (fun j => (hX j).const_mul (A i j)) (hY k)]
  simp only [covariance_const_mul_left]

/-- **The linear rule on the right**: `Cov(X, BY) = Cov(X, Y) Bᵀ`. Here `μ` is a finite measure and
every `X i` and `Y j` is square integrable. -/
lemma crossCovMatrix_mulVec_right [Fintype κ] {κ' : Type*} (B : Matrix κ' κ ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) :
    crossCovMatrix X (fun k ω => (B *ᵥ fun l => Y l ω) k) μ = crossCovMatrix X Y μ * Bᵀ := by
  rw [← Matrix.transpose_transpose (crossCovMatrix X _ μ), transpose_crossCovMatrix,
    crossCovMatrix_mulVec_left B hY hX, Matrix.transpose_mul, transpose_crossCovMatrix]

/-- Subtraction on the left: `Cov(X − X', Y) = Cov(X, Y) − Cov(X', Y)`. Here `μ` is a finite measure
and every `X i`, `X' i` and `Y j` is square integrable. -/
lemma crossCovMatrix_sub_left {X' : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hX' : ∀ i, MemLp (X' i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) :
    crossCovMatrix (X - X') Y μ = crossCovMatrix X Y μ - crossCovMatrix X' Y μ := by
  ext i j
  exact covariance_sub_left (hX i) (hX' i) (hY j)

/-- Subtraction on the right: `Cov(X, Y − Y') = Cov(X, Y) − Cov(X, Y')`. -/
lemma crossCovMatrix_sub_right {Y' : κ → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hY : ∀ j, MemLp (Y j) 2 μ) (hY' : ∀ j, MemLp (Y' j) 2 μ) :
    crossCovMatrix X (Y - Y') μ = crossCovMatrix X Y μ - crossCovMatrix X Y' μ := by
  ext i j
  exact covariance_sub_right (hX i) (hY j) (hY' j)

variable [Fintype κ] [DecidableEq κ]

/-- **The residual identity.** The residual `R = X − Cov(X, Y) Cov(Y)⁻¹ Y` of the linear regression
of `X` on `Y` has covariance matrix `Cov(X) − Cov(X, Y) Cov(Y)⁻¹ Cov(X, Y)ᵀ`. Here `μ` is a finite
measure and every `X i` and `Y j` is square integrable. -/
theorem covMatrix_residual_eq (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) :
    covMatrix (X - fun i ω => ((crossCovMatrix X Y μ * (covMatrix Y μ)⁻¹) *ᵥ fun j => Y j ω) i) μ
      = covMatrix X μ
        - crossCovMatrix X Y μ * (covMatrix Y μ)⁻¹ * (crossCovMatrix X Y μ)ᵀ := by
  set B := crossCovMatrix X Y μ
  set C := covMatrix Y μ
  set K := B * C⁻¹
  have hZ := memLp_mulVec K hY
  have hR : ∀ i, MemLp ((X - fun i ω => (K *ᵥ fun j => Y j ω) i) i) 2 μ :=
    fun i => (hX i).sub (hZ i)
  have hCt : C⁻¹ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, transpose_covMatrix]
  have hCC : C⁻¹ * C * C⁻¹ = C⁻¹ := by
    by_cases hC : IsUnit C.det
    · rw [Matrix.nonsing_inv_mul C hC, Matrix.one_mul]
    · simp [Matrix.nonsing_inv_apply_not_isUnit C hC]
  have hKt : Kᵀ = C⁻¹ * Bᵀ := by rw [Matrix.transpose_mul, hCt]
  rw [covMatrix, crossCovMatrix_sub_left hX hZ hR, crossCovMatrix_sub_right hX hX hZ,
    crossCovMatrix_sub_right hZ hX hZ, crossCovMatrix_mulVec_right K hX hY,
    crossCovMatrix_mulVec_left K hY hX, crossCovMatrix_mulVec_right K hZ hY,
    crossCovMatrix_mulVec_left K hY hY, ← covMatrix, ← covMatrix, ← transpose_crossCovMatrix X Y]
  change covMatrix X μ - B * Kᵀ - (K * Bᵀ - K * C * Kᵀ) = covMatrix X μ - K * Bᵀ
  have hCC' : C⁻¹ * (C * C⁻¹) = C⁻¹ := by rw [← Matrix.mul_assoc, hCC]
  have h1 : B * (C⁻¹ * Bᵀ) = K * Bᵀ := (Matrix.mul_assoc _ _ _).symm
  have h2 : K * C * (C⁻¹ * Bᵀ) = K * Bᵀ := by
    simp only [K, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C, ← Matrix.mul_assoc C⁻¹, hCC']
  rw [hKt, h1, h2]
  abel

/-- **The matrix Cauchy–Schwarz inequality.** For square-integrable families `X` and `Y` under a
finite measure, `Cov(X, Y) Cov(Y)⁻¹ Cov(X, Y)ᵀ ⪯ Cov(X)` in the Loewner order. -/
theorem posSemidef_covMatrix_sub_crossCovMatrix [Finite ι] (hX : ∀ i, MemLp (X i) 2 μ)
    (hY : ∀ j, MemLp (Y j) 2 μ) :
    (covMatrix X μ
      - crossCovMatrix X Y μ * (covMatrix Y μ)⁻¹ * (crossCovMatrix X Y μ)ᵀ).PosSemidef := by
  rw [← covMatrix_residual_eq hX hY]
  exact posSemidef_covMatrix fun i => (hX i).sub (memLp_mulVec _ hY i)

end FiniteMeasure

section ProbabilityMeasure

variable [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}

/-- **A covariance matrix vanishes exactly when every variable is almost surely constant**, equal to
its mean. Here `μ` is a probability law and every `X i` is square integrable. -/
theorem covMatrix_eq_zero_iff [Finite ι] (hX : ∀ i, MemLp (X i) 2 μ) :
    covMatrix X μ = 0 ↔ ∀ᵐ ω ∂μ, ∀ i, X i ω = μ[X i] := by
  rw [ae_all_iff]
  constructor
  · intro h0 i
    have hv : Var[X i; μ] = 0 := by
      rw [← covariance_self (hX i).aemeasurable, ← covMatrix_apply, h0, Matrix.zero_apply]
    have hev : evariance (X i) μ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 hv with h | h
      · exact h
      · exact absurd h (hX i).evariance_ne_top
    exact (evariance_eq_zero_iff (hX i).aemeasurable).1 hev
  · intro h
    ext i j
    rw [covMatrix_apply, Matrix.zero_apply, covariance]
    have hz : (fun ω => (X i ω - μ[X i]) * (X j ω - μ[X j])) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [h i] with ω hω
      simp [hω]
    rw [integral_congr_ae hz, integral_zero]

variable [Fintype κ] [DecidableEq κ]

/-- **The equality case of the matrix Cauchy–Schwarz inequality.**
`Cov(X) = Cov(X, Y) Cov(Y)⁻¹ Cov(X, Y)ᵀ` exactly when `X − E[X] = Cov(X, Y) Cov(Y)⁻¹ (Y − E[Y])`
almost surely. Here `μ` is a probability law and every `X i` and `Y j` is square integrable. -/
theorem covMatrix_eq_crossCovMatrix_iff [Finite ι] (hX : ∀ i, MemLp (X i) 2 μ)
    (hY : ∀ j, MemLp (Y j) 2 μ) :
    covMatrix X μ = crossCovMatrix X Y μ * (covMatrix Y μ)⁻¹ * (crossCovMatrix X Y μ)ᵀ ↔
      ∀ᵐ ω ∂μ, (fun i => X i ω - μ[X i]) =
        (crossCovMatrix X Y μ * (covMatrix Y μ)⁻¹) *ᵥ fun j => Y j ω - μ[Y j] := by
  set K := crossCovMatrix X Y μ * (covMatrix Y μ)⁻¹
  have hR : ∀ i, MemLp ((X - fun i ω => (K *ᵥ fun j => Y j ω) i) i) 2 μ :=
    fun i => (hX i).sub (memLp_mulVec K hY i)
  have hmean : ∀ i, μ[(X - fun i ω => (K *ᵥ fun j => Y j ω) i) i] =
      μ[X i] - (K *ᵥ fun j => μ[Y j]) i := by
    intro i
    change ∫ ω, X i ω - ∑ j, K i j * Y j ω ∂μ = _
    rw [integral_sub ((hX i).integrable one_le_two)
      (integrable_finsetSum _ fun j _ => ((hY j).integrable one_le_two).const_mul _),
      integral_finsetSum _ fun j _ => ((hY j).integrable one_le_two).const_mul _]
    simp only [integral_const_mul]
    rfl
  rw [← sub_eq_zero, ← covMatrix_residual_eq hX hY, covMatrix_eq_zero_iff hR]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω => ?_)
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  have hsub : (fun j => Y j ω - μ[Y j]) = (fun j => Y j ω) - fun j => μ[Y j] := rfl
  rw [hmean, hsub, Matrix.mulVec_sub]
  change X i ω - (K *ᵥ fun j => Y j ω) i = _ ↔ _
  simp only [Pi.sub_apply]
  constructor <;> intro h <;> linarith

variable [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {Y : ι → Ω → ℝ}

/-- **The information inequality.** If `Cov(X, Y) = 1`, then `Cov(Y)⁻¹ ⪯ Cov(X)` in the Loewner
order. Here `μ` is a probability law and every `X i` and `Y j` is square integrable. -/
theorem posSemidef_covMatrix_sub_inv (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ)
    (h : crossCovMatrix X Y μ = 1) : (covMatrix X μ - (covMatrix Y μ)⁻¹).PosSemidef := by
  simpa [h] using posSemidef_covMatrix_sub_crossCovMatrix hX hY

/-- **The equality case of the information inequality.** If `Cov(X, Y) = 1`, then
`Cov(X) = Cov(Y)⁻¹` exactly when `X − E[X] = Cov(Y)⁻¹ (Y − E[Y])` almost surely. Here `μ` is a
probability law and every `X i` and `Y j` is square integrable. -/
theorem covMatrix_eq_inv_iff (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ)
    (h : crossCovMatrix X Y μ = 1) :
    covMatrix X μ = (covMatrix Y μ)⁻¹ ↔
      ∀ᵐ ω ∂μ, (fun i => X i ω - μ[X i]) = (covMatrix Y μ)⁻¹ *ᵥ fun j => Y j ω - μ[Y j] := by
  simpa [h] using covMatrix_eq_crossCovMatrix_iff hX hY

end ProbabilityMeasure

section VectorReading

variable [IsFiniteMeasure μ] {X : ι → Ω → ℝ}

/-- **The variance of a linear combination** is the quadratic form of the covariance matrix:
`Var(Σ a_i X_i) = Σ_{i,j} a_i a_j cov[X i, X j]`. Here the measure is finite and every `X i` is
square integrable. -/
theorem variance_fun_sum_mul [Fintype ι] (hX : ∀ i, MemLp (X i) 2 μ) (a : ι → ℝ) :
    Var[fun ω => ∑ i : ι, a i * X i ω; μ]
      = ∑ i : ι, ∑ j : ι, a i * a j * cov[X i, X j; μ] := by
  have hY : ∀ i, MemLp (fun ω => a i * X i ω) 2 μ := fun i => (hX i).const_mul (a i)
  have hfun : (fun ω => ∑ i : ι, a i * X i ω) = ∑ i : ι, fun ω => a i * X i ω := by
    funext ω; rw [Finset.sum_apply]
  rw [hfun, variance_sum hY]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : (fun ω => a i * X i ω) = a i • X i := by funext ω; simp [Pi.smul_apply]
  have h2 : (fun ω => a j * X j ω) = a j • X j := by funext ω; simp [Pi.smul_apply]
  rw [h1, h2, covariance_smul_left, covariance_smul_right, ← mul_assoc]

/-- A family of real random variables, read as one `EuclideanSpace ℝ ι`-valued random vector. -/
noncomputable def vecLp (X : ι → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => X i ω

omit [IsFiniteMeasure μ] in
/-- The `i`-th coordinate of the vector reading is the `i`-th variable. -/
@[simp] theorem ofLp_vecLp (X : ι → Ω → ℝ) (ω : Ω) (i : ι) :
    WithLp.ofLp (vecLp X ω) i = X i ω := rfl

omit [IsFiniteMeasure μ] in
/-- The one-dimensional projections of the vector reading. -/
theorem inner_vecLp [Fintype ι] (X : ι → Ω → ℝ) (ω : Ω) (a : EuclideanSpace ℝ ι) :
    (inner ℝ (vecLp X ω) a : ℝ) = ∑ i : ι, WithLp.ofLp a i * X i ω := by
  simp [vecLp, PiLp.inner_apply, mul_comm]

/-- **The projection variance of the vector reading** is the quadratic form of the covariance
matrix: `Var⟪vecLp X, a⟫ = aᵀ Cov(X) a`. Here the measure is finite and every `X i` is square
integrable. -/
theorem variance_inner_vecLp [Fintype ι] (hX : ∀ i, MemLp (X i) 2 μ)
    (a : EuclideanSpace ℝ ι) :
    Var[fun ω => (inner ℝ (vecLp X ω) a : ℝ); μ]
      = WithLp.ofLp a ⬝ᵥ (covMatrix X μ).mulVec (WithLp.ofLp a) := by
  rw [Matrix.dotProduct_mulVec_self_eq_sum]
  simp only [covMatrix_apply]
  rw [← variance_fun_sum_mul hX (WithLp.ofLp a)]
  exact congrArg (fun f => Var[f; μ]) (funext fun ω => inner_vecLp X ω a)

omit [IsFiniteMeasure μ] in
/-- The vector reading of integrable variables under a finite measure integrates coordinatewise. -/
theorem integral_vecLp [Fintype ι] (hX : ∀ i, Integrable (X i) μ) :
    ∫ ω, vecLp X ω ∂μ = WithLp.toLp 2 fun i => ∫ ω, X i ω ∂μ := by
  classical
  have hexp : ∀ ω : Ω, vecLp X ω
      = ∑ i : ι, X i ω • (EuclideanSpace.single i (1 : ℝ)) := by
    intro ω
    refine PiLp.ext fun j => ?_
    simp [vecLp, EuclideanSpace.single, Pi.single_apply]
  have hint : Integrable (vecLp X) μ :=
    (integrable_finsetSum _ fun i _ =>
      (hX i).smul_const (EuclideanSpace.single i (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun ω => (hexp ω).symm)
  refine PiLp.ext fun j => ?_
  rw [WithLp.ofLp_toLp]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint).symm

end VectorReading

end ProbabilityTheory

/-! ### The information identity -/

namespace ProbabilityTheory

open ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι]

/-- **The information identity.** For vectors `ψ` and `ℓ`, centred and square integrable under a
probability measure, with `𝔼[ψ ℓᵀ] = Id` and `I = 𝔼[ℓ ℓᵀ]`, `Cov(ψ) − I⁻¹` is the covariance matrix
of `ψ − I⁻¹ℓ`; where `I` is singular, `I⁻¹` is read as `0`. -/
theorem covMatrix_sub_inv_eq {ψ ℓ : Ω → ι → ℝ} (hψ : ∀ a, MemLp (fun t => ψ t a) 2 μ)
    (hℓ : ∀ a, MemLp (fun t => ℓ t a) 2 μ) (hψ0 : ∀ a, ∫ t, ψ t a ∂μ = 0)
    (hℓ0 : ∀ a, ∫ t, ℓ t a ∂μ = 0)
    (hreg : ∀ a b, ∫ t, ψ t a * ℓ t b ∂μ = if a = b then 1 else 0) :
    (Matrix.of fun a b => cov[fun t => ψ t a, fun t => ψ t b; μ]) -
        (Matrix.of fun a b => ∫ t, ℓ t a * ℓ t b ∂μ)⁻¹ =
      covMatrix (fun a t =>
        ψ t a - ((Matrix.of fun a b => ∫ t, ℓ t a * ℓ t b ∂μ)⁻¹ *ᵥ ℓ t) a) μ := by
  set I : Matrix ι ι ℝ := Matrix.of fun a b => ∫ t, ℓ t a * ℓ t b ∂μ
  have hB : crossCovMatrix (fun a t => ψ t a) (fun a t => ℓ t a) μ = 1 := by
    ext a b
    rw [crossCovMatrix_apply, covariance_eq_sub (hψ a) (hℓ b), hψ0 a, zero_mul, sub_zero,
      Matrix.one_apply]
    exact hreg a b
  have hC : covMatrix (fun a t => ℓ t a) μ = I := by
    ext a b
    rw [covMatrix_apply, covariance_eq_sub (hℓ a) (hℓ b), hℓ0 a, zero_mul, sub_zero]
    rfl
  have h := covMatrix_residual_eq hψ hℓ
  rw [hB, hC, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
  exact h.symm

end ProbabilityTheory

/-! ### Sample means of independent vectors -/

namespace ProbabilityTheory

open Filter Topology
open scoped BigOperators

/-- **Chebyshev tightness of sample means.** For square-integrable vectors `X_i` with a common mean
`z` and common coordinate variances `σ`, pairwise independent in every coordinate, the scaled
deviation of the sample mean of the first `n` draws satisfies `P(√n‖X̄_n − z‖ ≥ K) ≤ Σ_j σ_j / K²`.
Here `P` is a probability measure and `K > 0`. -/
theorem meas_le_sqrt_mul_norm_sampleMean_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} [Fintype ι] [IsProbabilityMeasure P]
    {X : ℕ → Ω → ι → ℝ} {z σ : ι → ℝ} (hmem : ∀ i j, MemLp (fun ω => X i ω j) 2 P)
    (hmean : ∀ i j, ∫ ω, X i ω j ∂P = z j)
    (hvar : ∀ i j, variance (fun ω => X i ω j) P = σ j)
    (hind : ∀ j, Pairwise fun i i' => IndepFun (fun ω => X i ω j) (fun ω => X i' ω j) P)
    (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) :
    P {ω | K ≤ Real.sqrt n * ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω) - z‖} ≤
      ENNReal.ofReal ((∑ j, σ j) / K ^ 2) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  set S : ι → Ω → ℝ := fun j => ∑ i ∈ Finset.range n, fun ω => X i ω j with hS
  have hSapp : ∀ j ω, S j ω = ∑ i ∈ Finset.range n, X i ω j := fun j ω => by
    simp only [hS, Finset.sum_apply]
  have hSmem : ∀ j, MemLp (S j) 2 P := fun j => memLp_finsetSum' _ fun i _ => hmem i j
  have hSmean : ∀ j, ∫ ω, S j ω ∂P = n * z j := fun j => by
    simp only [hSapp]
    rw [integral_finsetSum _ fun i _ => (hmem i j).integrable one_le_two]
    simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hSvar : ∀ j, variance (S j) P = n * σ j := fun j => by
    rw [hS, IndepFun.variance_sum (fun i _ => hmem i j)
      (fun i _ i' _ hii' => hind j hii')]
    simp only [hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub : {ω | K ≤ Real.sqrt n * ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω) - z‖} ⊆
      ⋃ j, {ω | K * Real.sqrt n ≤ |S j ω - ∫ ω', S j ω' ∂P|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hcoord : ∀ j, ‖((n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω) - z) j‖ < K / Real.sqrt n := by
      intro j
      have h := hnot j
      rw [hSmean, hSapp] at h
      rw [Real.norm_eq_abs, lt_div_iff₀ hsn]
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω j - z j =
          (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω j - n * z j) := by
        field_simp
      rw [this, abs_mul, abs_of_pos (inv_pos.2 hnr)]
      calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, X i ω j - n * z j| * Real.sqrt n
          < (n : ℝ)⁻¹ * (K * Real.sqrt n) * Real.sqrt n := by
            gcongr
        _ = K := by field_simp; exact Real.sq_sqrt hnr.le
    have hnorm : ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω) - z‖ < K / Real.sqrt n :=
      (pi_norm_lt_iff (div_pos hK hsn)).2 hcoord
    have : Real.sqrt n * ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω) - z‖ < K := by
      rw [lt_div_iff₀ hsn] at hnorm
      linarith
    linarith
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hbound : ∀ j, P {ω | K * Real.sqrt n ≤ |S j ω - ∫ ω', S j ω' ∂P|} ≤
      ENNReal.ofReal (σ j / K ^ 2) := by
    intro j
    refine (meas_ge_le_variance_div_sq (hSmem j) (mul_pos hK hsn)).trans ?_
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hSvar, mul_pow, Real.sq_sqrt hnr.le]
    field_simp
  refine (Finset.sum_le_sum fun j _ => hbound j).trans (le_of_eq ?_)
  have hσ : ∀ j, 0 ≤ σ j / K ^ 2 := fun j => by
    rw [← hvar 0 j]
    exact div_nonneg (variance_nonneg _ _) (by positivity)
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hσ j, Finset.sum_div]

/-- **A weighted sum of independent vectors converges in probability.** Let `X_i` be random vectors
with square-integrable coordinates, pairwise independent in each coordinate, with common means
`μ a` and common variances, and let the weights `w n a` satisfy `n·Σ_a μ(a)·w_n(a) → c` and
`√n·w_n(a) → 0` for each `a`. Then `Σ_a (Σ_{i<n} X_i(a))·w_n(a) → c` in probability. -/
theorem tendstoInMeasure_sum_mul_of_tendsto_sqrt_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {X : ℕ → Ω → ι → ℝ}
    {μ v : ι → ℝ} (hmemP : ∀ i a, MemLp (fun ω => X i ω a) 2 P)
    (hmeanP : ∀ i a, ∫ ω, X i ω a ∂P = μ a)
    (hvarP : ∀ i a, variance (fun ω => X i ω a) P = v a)
    (hindP : ∀ a, Pairwise fun i i' => IndepFun (fun ω => X i ω a) (fun ω => X i' ω a) P)
    {w : ℕ → ι → ℝ} {c : ℝ}
    (hdet : Tendsto (fun n : ℕ => (n : ℝ) * ∑ a, μ a * w n a) atTop (𝓝 c))
    (hslope : ∀ a, Tendsto (fun n : ℕ => Real.sqrt n * w n a) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => ∑ a, (∑ i ∈ Finset.range n, X i ω a) * w n a)
      atTop (fun _ => c) := by
  have htight := meas_le_sqrt_mul_norm_sampleMean_sub hmemP hmeanP hvarP hindP
  -- assembly
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with hδt | hδt
  · exact ⟨0, fun n _ => hδt ▸ le_top⟩
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
  set C := ∑ j, v j with hC
  set K : ℝ := Real.sqrt ((|C| + 1) / δ.toReal) with hK
  have hKpos : 0 < K := Real.sqrt_pos.2 (div_pos (by positivity) hδr)
  have hKsq : K ^ 2 = (|C| + 1) / δ.toReal := Real.sq_sqrt (div_pos (by positivity) hδr).le
  have hCK : ENNReal.ofReal (C / K ^ 2) ≤ δ := by
    have hle : C / K ^ 2 ≤ δ.toReal := by
      rw [hKsq, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self C, abs_nonneg C]
    calc ENNReal.ofReal (C / K ^ 2) ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal hle
      _ = δ := ENNReal.ofReal_toReal hδt
  have hA : ∀ᶠ n : ℕ in atTop, |(n : ℝ) * ∑ a, μ a * (w n a) - c| < ε / 2 := by
    have := (Metric.tendsto_nhds.1 hdet) (ε / 2) (by positivity)
    simpa [Real.dist_eq] using this
  have hB : ∀ᶠ n : ℕ in atTop,
      K * ∑ a, |Real.sqrt n * (w n a)| < ε / 2 := by
    have hlim : Tendsto (fun n : ℕ => K * ∑ a, |Real.sqrt n * (w n a)|)
        atTop (𝓝 (K * ∑ _a : ι, |(0 : ℝ)|)) :=
      (tendsto_finsetSum _ fun a _ => (hslope a).abs).const_mul K
    simp only [abs_zero, Finset.sum_const_zero, mul_zero] at hlim
    exact hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := (hA.and (hB.and (eventually_gt_atTop 0))).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hAn, hBn, hpos⟩ := hN n hn
  refine le_trans (measure_mono fun ω hω => ?_) ((htight n hpos K hKpos).trans hCK)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  set Y : ι → ℝ := (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, X i ω) with hY
  have hNY : ∀ a, ∑ i ∈ Finset.range n, X i ω a = n * Y a := by
    intro a
    simp only [hY, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hnr.ne', one_mul]
  have hdec : ∑ a, (∑ i ∈ Finset.range n, X i ω a) * w n a
      = (n : ℝ) * ∑ a, μ a * (w n a)
        + ∑ a, (Real.sqrt n * (Y a - μ a)) * (Real.sqrt n * (w n a)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hNY a]
    have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnr.le
    linear_combination (Y a - μ a) * (w n a) * this.symm
  rw [hdec] at hω
  have hrand : |∑ a, (Real.sqrt n * (Y a - μ a)) * (Real.sqrt n * (w n a))|
      < ε / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hBn)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_mul, abs_of_pos hsn]
    have h1 : |Y a - μ a| ≤ ‖Y - μ‖ := by
      have := norm_le_pi_norm (Y - μ) a
      simpa [Real.norm_eq_abs] using this
    exact (mul_le_mul_of_nonneg_left h1 hsn.le).trans hlt.le
  have : ‖(n : ℝ) * ∑ a, μ a * (w n a)
      + ∑ a, (Real.sqrt n * (Y a - μ a)) * (Real.sqrt n * (w n a)) - c‖
      < ε := by
    rw [Real.norm_eq_abs]
    have e := abs_add_le ((n : ℝ) * ∑ a, μ a * (w n a) - c)
      (∑ a, (Real.sqrt n * (Y a - μ a)) * (Real.sqrt n * (w n a)))
    have e2 : (n : ℝ) * ∑ a, μ a * (w n a)
        + ∑ a, (Real.sqrt n * (Y a - μ a)) * (Real.sqrt n * (w n a)) - c
        = ((n : ℝ) * ∑ a, μ a * (w n a) - c)
          + ∑ a, (Real.sqrt n * (Y a - μ a)) * (Real.sqrt n * (w n a)) := by
      ring
    rw [e2]
    linarith
  exact absurd hω (not_le.2 this)

end ProbabilityTheory
