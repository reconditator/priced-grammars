/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.LinearAlgebra.PseudoInverse
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.LinearAlgebra.Matrix.DotProduct
import PricedGrammars.Classical.LinearAlgebra.DotProductNorm
import PricedGrammars.Estimation.GaugeFixedIteration
import PricedGrammars.Estimation.MomentMapDerivative

/-!
# The minimum-norm Gauss–Newton step

The Moore–Penrose pseudo-inverse `A⁺` of a real matrix and its minimum-norm and least-squares
properties are in `PricedGrammars.Classical.LinearAlgebra.PseudoInverse`. In share-logit
coordinates the pseudo-inverse of the residual Jacobian `J_res = ∂Γ̄/∂η` gives the
minimum-norm Gauss–Newton step `η ↦ η − α·J_res⁺ e_η` (residual `e_η = Γ̄(η) − Γ̄^tgt`, gain `α`)
and its iteration. The step is defined at every share-logit vector, with no rank assumption on
`J_res`.

## Main definitions

* `Skeleton.minNormGaussNewtonDirection` — `−J_res⁺ e_η`.
* `Skeleton.minNormGaussNewtonStep` — `η + α·(−J_res⁺ e_η)`, gain `α`.
* `Skeleton.minNormGaussNewtonIter` — the fixed-gain iteration of the step.

## Main results

* `Skeleton.isGaugeFixed_minNormGaussNewtonDirection` — the direction is gauge-fixed.
* `Skeleton.minNormGaussNewtonIter_of_solvedChargeResidual_eq_zero` — a start with zero
  residual is a fixed point.
* `Skeleton.abs_dotProduct_matrixPseudoInverse_le` — a vector near the kernel is nearly
  orthogonal to every minimum-norm solution.

## Modeling decisions

* **Inner products.** The pseudo-inverse `MoorePenrose.matrixPseudoInverse` is the one for
  the flat dot products of `n → ℝ` and `m → ℝ`; on logits it is the pseudo-inverse for which the
  gauge projector is orthogonal.
* **The minimum-norm step.** `minNormGaussNewtonDirection` is `−J_res⁺ e_η` with the
  `residualJacobian` (JUNK VALUE of the Jacobian: the zero matrix where the moment map is not
  differentiable, and then the direction is `0`) and the `solvedChargeResidual`. Nothing
  about the rank of `J_res` is assumed by the definition. The direction lies on the gauge-fixed
  slice (logits summing to zero at every rule, one representative per gauge orbit) because it is
  orthogonal to the kernel of `J_res`, which contains the gauge directions: the columns of
  `J_res` sum to zero at every rule (`sum_residualJacobian`).
* **Gain.** The step carries a gain `α`; gain one is the undamped minimum-norm Gauss–Newton
  step. There is no damping: the damped steps are the Levenberg–Marquardt steps, whose
  normal matrix is invertible at every positive damping.
* **Pricing coordinates.** The step moves share logits only; the shares are read through the
  `softmaxShare` and the moment map carries out the from-zero solve at the new shares. No
  probability row is an argument or a result.

## Scope

For the Gauss–Newton step only the definitions and two structural facts are
proved: the direction is gauge-fixed under the column-sum hypothesis, and a start with zero
residual is a fixed point. Nothing here proves that the iteration stays on the gauge-fixed slice,
gauge equivariance, agreement with a normal-equation step under full column rank, that the
linearised system is consistent near a solution, that the rank of `J_res` is locally constant,
or that the iteration converges, at any rate.

## Tags

pseudo-inverse, minimum-norm solution, Gauss–Newton, share logits, gauge
-/

@[expose] public section

open scoped Matrix

open Matrix

namespace PricedGrammars

/-! ### The minimum-norm Gauss–Newton step in share logits -/

namespace Skeleton

section Step

variable {V : Type*} [Fintype V] (G : Skeleton V) [DecidableEq (Σ R : V, G.Production R)]

/-- **The minimum-norm Gauss–Newton direction** at logits `η` for the target `E*`:
`−J_res⁺·e_η`, the pseudo-inverse of the residual Jacobian `J_res = ∂Γ̄/∂η` (flat dot products on
logits and on rules) applied to the residual `e_η = Γ̄(η) − E*`, read back in the logit space.
Where the linearised system `J_res·Δ = −e_η` has a solution this is its minimum-norm solution.
JUNK VALUE: `0` where the moment map is not differentiable at `η` (the Jacobian is then the zero
matrix). -/
noncomputable def minNormGaussNewtonDirection (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun) :
    G.ProdFun :=
  -Sigma.curry (MoorePenrose.matrixPseudoInverse (G.residualJacobian γ η) *ᵥ
    G.solvedChargeResidual γ Estar η)

/-- Unfolding the minimum-norm Gauss–Newton direction. -/
lemma minNormGaussNewtonDirection_eq (γ : G.ProdFun) (Estar : V → ℝ) (η : G.ProdFun) :
    G.minNormGaussNewtonDirection γ Estar η =
      -Sigma.curry (MoorePenrose.matrixPseudoInverse (G.residualJacobian γ η) *ᵥ
        G.solvedChargeResidual γ Estar η) := rfl

/-- **The minimum-norm Gauss–Newton step** from logits `η` with gain `α`: `η + α·(−J_res⁺·e_η)`,
`J_res⁺` the pseudo-inverse of the residual Jacobian and `e_η` the residual. Gain one is the
undamped step `η − J_res⁺·e_η`. -/
noncomputable def minNormGaussNewtonStep (γ : G.ProdFun) (Estar : V → ℝ) (α : ℝ)
    (η : G.ProdFun) : G.ProdFun :=
  η + α • G.minNormGaussNewtonDirection γ Estar η

/-- Unfolding the minimum-norm Gauss–Newton step. -/
lemma minNormGaussNewtonStep_eq (γ : G.ProdFun) (Estar : V → ℝ) (α : ℝ) (η : G.ProdFun) :
    G.minNormGaussNewtonStep γ Estar α η = η + α • G.minNormGaussNewtonDirection γ Estar η :=
  rfl

/-- **The minimum-norm Gauss–Newton iteration** from `η₀` with gain `α`:
`η_{t+1} = η_t − α·J_res(η_t)⁺·e_{η_t}`, `J_res(η_t)⁺` the pseudo-inverse of the residual Jacobian
and `e_{η_t}` the residual at `η_t`. -/
noncomputable def minNormGaussNewtonIter (γ : G.ProdFun) (Estar : V → ℝ) (α : ℝ)
    (η₀ : G.ProdFun) : ℕ → G.ProdFun
  | 0 => η₀
  | t + 1 => G.minNormGaussNewtonStep γ Estar α (minNormGaussNewtonIter γ Estar α η₀ t)

/-- The minimum-norm iteration starts at `η₀`. -/
@[simp]
lemma minNormGaussNewtonIter_zero (γ : G.ProdFun) (Estar : V → ℝ) (α : ℝ) (η₀ : G.ProdFun) :
    G.minNormGaussNewtonIter γ Estar α η₀ 0 = η₀ := rfl

/-- One round of the minimum-norm iteration. -/
lemma minNormGaussNewtonIter_succ (γ : G.ProdFun) (Estar : V → ℝ) (α : ℝ) (η₀ : G.ProdFun)
    (t : ℕ) :
    G.minNormGaussNewtonIter γ Estar α η₀ (t + 1) =
      G.minNormGaussNewtonStep γ Estar α (G.minNormGaussNewtonIter γ Estar α η₀ t) := rfl

/-- **Zero residual is a fixed point** of the minimum-norm step. -/
theorem minNormGaussNewtonStep_of_solvedChargeResidual_eq_zero (γ : G.ProdFun) (Estar : V → ℝ)
    (α : ℝ) {η : G.ProdFun} (h : G.solvedChargeResidual γ Estar η = 0) :
    G.minNormGaussNewtonStep γ Estar α η = η := by
  rw [minNormGaussNewtonStep_eq, minNormGaussNewtonDirection_eq, h, mulVec_zero]
  funext R p
  simp

/-- **A start with zero residual is a fixed point** of the minimum-norm iteration: every iterate
is the start. -/
theorem minNormGaussNewtonIter_of_solvedChargeResidual_eq_zero (γ : G.ProdFun) (Estar : V → ℝ)
    (α : ℝ) {η₀ : G.ProdFun} (h : G.solvedChargeResidual γ Estar η₀ = 0) (t : ℕ) :
    G.minNormGaussNewtonIter γ Estar α η₀ t = η₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [minNormGaussNewtonIter_succ, ih,
        minNormGaussNewtonStep_of_solvedChargeResidual_eq_zero G γ
      Estar α h]

end Step

section GaugeSlice

variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq (Σ R : V, G.Production R)]

/-- **The direction is gauge-fixed** at every charge and all logits: its entries sum to zero at
every rule, the gauge directions being in the kernel of the residual Jacobian. -/
theorem isGaugeFixed_minNormGaussNewtonDirection (γ : G.ProdFun) (Estar : V → ℝ)
    (η : G.ProdFun) :
    G.IsGaugeFixed (G.minNormGaussNewtonDirection γ Estar η) := by
  classical
  set z := MoorePenrose.matrixPseudoInverse (G.residualJacobian γ η) *ᵥ
    G.solvedChargeResidual γ Estar η
  have hz : G.gaugeProjector *ᵥ z = 0 := by
    have h0 : z ⬝ᵥ (G.gaugeProjector *ᵥ z) = 0 :=
      MoorePenrose.matrixPseudoInverse_mulVec_dotProduct_eq_zero _ _
        (mulVec_gaugeProjector_mulVec_eq_zero _ (sum_residualJacobian γ η) z)
    rw [dotProduct_gaugeProjector_mulVec] at h0
    exact dotProduct_self_eq_zero.mp h0
  have hfix := (gaugeProjector_mulVec_eq_zero_iff G z).mp hz
  intro R
  rw [minNormGaussNewtonDirection_eq]
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero]
  exact hfix R

open Filter Topology in
open scoped BigOperators in
/-- **A vector near the kernel is nearly orthogonal to every minimum-norm solution.** If the vector
`k'` is killed by the matrix `J'` and a vector `k` has `(k − k')·(k − k') ≤ δ²·(k·k)` with `δ ≥ 0`,
then `|k·J'⁺ b| ≤ δ·‖k‖₂·‖J'⁺ b‖₂` for every `b`, `J'⁺` the pseudo-inverse. -/
theorem abs_dotProduct_matrixPseudoInverse_le {m : Type*} {n : Type*} [Fintype m] [Fintype n]
    {J' : Matrix m n ℝ} {k k' : n → ℝ} (hk' : J'.mulVec k' = (0 : m → ℝ)) {δ : ℝ} (hδ : (0 : ℝ) ≤ δ)
    (hkk : (k - k') ⬝ᵥ (k - k') ≤ δ ^ (2 : ℕ) * k ⬝ᵥ k) (b : m → ℝ) : |k ⬝ᵥ
    (MoorePenrose.matrixPseudoInverse J').mulVec b| ≤ δ * ‖WithLp.toLp
    (2 : ENNReal) k‖ * ‖WithLp.toLp (2 : ENNReal)
    ((MoorePenrose.matrixPseudoInverse J').mulVec b)‖ := by
  set s := MoorePenrose.matrixPseudoInverse J' *ᵥ b with hs
  have h0 : k' ⬝ᵥ s = 0 := by
    rw [dotProduct_comm]
    exact MoorePenrose.matrixPseudoInverse_mulVec_dotProduct_eq_zero J' b hk'
  have hsplit : k ⬝ᵥ s = (k - k') ⬝ᵥ s := by rw [sub_dotProduct, h0, sub_zero]
  have hlen : ‖WithLp.toLp 2 (k - k')‖ ≤ δ * ‖WithLp.toLp 2 k‖ := by
    have := norm_toLp_le_of_dotProduct_le hkk
    rwa [Real.sqrt_sq hδ] at this
  rw [hsplit]
  exact (EuclideanSpace.abs_dotProduct_le_norm_toLp_mul _ _).trans
    (mul_le_mul_of_nonneg_right hlen (norm_nonneg _))

end GaugeSlice

end Skeleton

end PricedGrammars
