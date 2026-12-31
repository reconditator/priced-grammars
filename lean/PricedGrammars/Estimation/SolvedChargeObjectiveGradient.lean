/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Analysis.Calculus.ContDiff.Operations
import PricedGrammars.Estimation.LogitChartAnalytic
import PricedGrammars.Estimation.MomentMapDerivative

/-!
# The moment-fit objective: its gradient is one adjoint solve, and its Hessian

The moment-fit objective `Obj(η) = ½·Σ_R e_η(R)²`, with residual `e_η = Γ̄(η) − Γ̄^tgt`, measures
how far the solved charges at the softmax shares of the logits `η` are from a solved-charge
target `Γ̄^tgt`. This module computes its first and second derivatives in flat coordinates.

* **The gradient.** Wherever the solved charges are differentiable in the logits, `Obj` is
  differentiable and its gradient is the transpose of the residual Jacobian applied to the
  solved-charge residual, `∇Obj = J_resᵀ·e_η`. At a positive charge on a productive skeleton,
  the column of the residual Jacobian at a production `p` of a rule `R` is the resolvent
  column of `R` times the logit source, so the gradient entry at `p` is the logit source times one
  adjoint solve: `(∇Obj)_p = P(p|R)·(Γ̄(p) − Γ̄(R))·((I − Jᵀ)⁻¹·e_η)(R)`.
* **The Hessian.** Wherever the solved charges are twice continuously differentiable in the logits,
  `∇²Obj = J_resᵀ·J_res + Σ_R e_η(R)·∇²Γ̄(R)`: the Gauss–Newton matrix of the residual Jacobian plus
  the residual-weighted Hessians of the solved charges. At an admissible grammar, on either arm, the
  solved charges are smooth in the logits (`Skeleton.contDiff_momentMap_cutIf`), so the formula
  holds at every logit vector.

## Main results

The gradient:

* `Skeleton.hasFDerivAt_solvedChargeObjective` — the moment-fit objective is
  differentiable wherever the solved charges are, with the residual-weighted derivative of the
  solved charges as derivative.
* `Skeleton.objectiveGradient_eq_transpose_mulVec` — `∇Obj = J_resᵀ·e_η` wherever the solved
  charges are differentiable.
* `Skeleton.objectiveGradient_apply_eq_adjointSolve` — the entry at `p` is the logit source
  times the adjoint solve, at a positive charge on a productive skeleton.
* `Skeleton.cutIf_objectiveGradient` — both statements on either arm of an admissible
  grammar.

The Hessian:

* `Skeleton.objectiveHessian_eq` — the Hessian formula, for a `C²` moment map.
* `Skeleton.cutIf_objectiveHessian` — the moment map is `C²` and the formula holds
  at every logit vector, on either arm of an admissible grammar.

## Modeling decisions

* **The objective is the least-squares objective** of the solved charges, so its derivative is
  the chain rule for that objective, fed with the coordinates of the derivative of the solved
  charges; differentiating once more is the product rule for that derivative, fed with the second
  derivatives of the coordinates of the solved charges.
* **Pricing coordinates.** The objects are solved charges, their residual against the target,
  their derivatives, and the solver Jacobian at the solved charges; the pricing output enters
  only through the logit source.

## Scope

First and second derivatives only. The solved-charge target plays no role in the identities (they
hold for every target vector); no statement is made about descent, stationary points or the size of
the gradient. Nothing here bounds the curvature term or compares it with the Gauss–Newton term, and
nothing is said about the sign or the conditioning of either matrix.

## Tags

moment fit, objective, gradient, adjoint solve, Hessian, Gauss–Newton, logits, solved charge
-/

@[expose] public section
section ObjectiveGradient

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-- **The moment-fit objective is differentiable** wherever the solved charges are: its derivative
is the residual-weighted sum `Σ_R e_η(R)·DΓ̄_R(η)` of the derivatives of the coordinates of the
solved charges, with `e_η` the solved-charge residual at the logits `η` against any target. -/
theorem hasFDerivAt_solvedChargeObjective {γ η : H.ProdFun} (Estar : V → ℝ)
    (hD : DifferentiableAt ℝ (H.momentMap γ) η) :
    HasFDerivAt (H.solvedChargeObjective γ Estar)
      (LeastSquares.objectiveDiff (fun R η' => H.momentMap γ η' R) Estar
        (fun R θ => (ContinuousLinearMap.proj R).comp (fderiv ℝ (H.momentMap γ) θ)) η) η :=
  LeastSquares.hasFDerivAt_objective (Efun := fun R η' => H.momentMap γ η' R) Estar
    fun R => hasFDerivAt_pi'.1 hD.hasFDerivAt R

variable [DecidableEq (Σ R : V, H.Production R)]

/-- **The gradient formula** `∇Obj = J_resᵀ·e_η`: wherever the solved charges are differentiable
in the logits, the gradient of the moment-fit objective in flat coordinates is the transpose of
the residual Jacobian applied to the solved-charge residual. -/
theorem objectiveGradient_eq_transpose_mulVec {γ η : H.ProdFun} (Estar : V → ℝ)
    (hD : DifferentiableAt ℝ (H.momentMap γ) η) :
    H.objectiveGradient γ Estar η =
      (H.residualJacobian γ η)ᵀ *ᵥ H.solvedChargeResidual γ Estar η := by
  funext a
  rw [objectiveGradient_apply, (hasFDerivAt_solvedChargeObjective Estar hD).fderiv]
  simp only [LeastSquares.objectiveDiff, LeastSquares.residual, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mulVec, dotProduct,
    transpose_apply, residualJacobian_apply, solvedChargeResidual_apply]
  exact Finset.sum_congr rfl fun R _ => mul_comm _ _

/-- **One adjoint solve.** At a positive charge on a productive skeleton, the gradient entry of the
moment-fit objective at a production `p` of a rule `R` is the logit source times the adjoint solve
against the solved-charge residual: `(∇Obj)_p = P(p|R)·(Γ̄(p) − Γ̄(R))·((I − Jᵀ)⁻¹·e_η)(R)`. Here
`P(p|R)·(Γ̄(p) − Γ̄(R))` is the logit source and `J` the solver Jacobian, both at the softmax shares
of the logits `η`, and `e_η` is the solved-charge residual. -/
theorem objectiveGradient_apply_eq_adjointSolve [DecidableEq V]
    (hG : H.Productive) {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (Estar : V → ℝ)
    (η : H.ProdFun) (R : V) (p : H.Production R) :
    H.objectiveGradient γ Estar η ⟨R, p⟩ =
      H.logitSource γ (H.softmaxShare η) R p *
        ((1 - (H.solverJacobian γ (H.softmaxShare η))ᵀ)⁻¹
            *ᵥ H.solvedChargeResidual γ Estar η) R := by
  rw [objectiveGradient_eq_transpose_mulVec Estar (differentiableAt_momentMap hG hγ η)]
  have hT : (1 - (H.solverJacobian γ (H.softmaxShare η))ᵀ)⁻¹ =
      ((1 - H.solverJacobian γ (H.softmaxShare η))⁻¹)ᵀ := by
    rw [transpose_nonsing_inv, transpose_sub, transpose_one]
  rw [hT]
  simp only [mulVec, dotProduct, transpose_apply,
    residualJacobian_apply_eq_mul hG hγ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- **The gradient of the moment-fit objective at an admissible grammar**, on either arm (the priced
skeleton `G.cutIf cut`), at every solved-charge target and logit vector: `∇Obj = J_resᵀ·e_η`, and
the entry at a production `p` of a rule `R` is `P(p|R)·(Γ̄(p) − Γ̄(R))·((I − Jᵀ)⁻¹·e_η)(R)`. Here
`J_res` is the residual Jacobian and `e_η` the solved-charge residual at the logits `η`, and
`P(p|R)·(Γ̄(p) − Γ̄(R))` is the logit source and `J` the solver Jacobian at their softmax shares. -/
theorem cutIf_objectiveGradient [DecidableEq V] {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (Estar : V → ℝ) (η : G.ProdFun) :
    (G.cutIf cut).objectiveGradient γ Estar η =
      ((G.cutIf cut).residualJacobian γ η)ᵀ *ᵥ
        (G.cutIf cut).solvedChargeResidual γ Estar η ∧
    ∀ R (p : G.Production R), (G.cutIf cut).objectiveGradient γ Estar η ⟨R, p⟩ =
      (G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p *
        ((1 - ((G.cutIf cut).solverJacobian γ
            ((G.cutIf cut).softmaxShare η))ᵀ)⁻¹ *ᵥ
          (G.cutIf cut).solvedChargeResidual γ Estar η) R := by
  have hG := G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  exact ⟨objectiveGradient_eq_transpose_mulVec Estar (differentiableAt_momentMap hG hγ η),
    fun R p => objectiveGradient_apply_eq_adjointSolve hG hγ Estar η R p⟩

end Skeleton

end PricedGrammars

end ObjectiveGradient

section ObjectiveHessian

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {H : Skeleton V} [DecidableEq (Σ R : V, H.Production R)]

/-- **The Hessian formula** `∇²Obj = J_resᵀ·J_res + Σ_R e_η(R)·∇²Γ̄(R)`: wherever the moment map is
twice continuously differentiable, the Hessian of the moment-fit objective in flat coordinates
is the Gauss–Newton matrix of the residual Jacobian plus the residual-weighted Hessians of the
solved charges. -/
theorem objectiveHessian_eq {γ : H.ProdFun} (hC : ContDiff ℝ 2 (H.momentMap γ))
    (Estar : V → ℝ) (η : H.ProdFun) :
    H.objectiveHessian γ Estar η =
      (H.residualJacobian γ η)ᵀ * H.residualJacobian γ η +
        ∑ R : V, H.solvedChargeResidual γ Estar η R • H.momentHessian γ η R := by
  set φ : V → H.ProdFun → ℝ := fun R η' => H.momentMap γ η' R with hφdef
  have hφ : ∀ R, ContDiff ℝ 2 (φ R) := fun R => contDiff_pi.1 hC R
  have hE : ∀ R θ, HasFDerivAt (φ R) (fderiv ℝ (φ R) θ) θ := fun R θ =>
    ((hφ R).differentiable two_ne_zero θ).hasFDerivAt
  have hJ : ∀ R, HasFDerivAt (fderiv ℝ (φ R)) (fderiv ℝ (fderiv ℝ (φ R)) η) η := fun R =>
    (((hφ R).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero η).hasFDerivAt
  have hcoord : ∀ R θ v, fderiv ℝ (φ R) θ v = fderiv ℝ (H.momentMap γ) θ v R := fun R θ v => by
    rw [(hasFDerivAt_pi'.1 ((hC.differentiable two_ne_zero θ).hasFDerivAt) R).fderiv]
    rfl
  have hgrad : ∀ θ, fderiv ℝ (H.solvedChargeObjective γ Estar) θ =
      LeastSquares.objectiveDiff φ Estar (fun R => fderiv ℝ (φ R)) θ := fun θ =>
    (LeastSquares.hasFDerivAt_objective (Efun := φ) Estar fun R => hE R θ).fderiv
  ext a b
  have hdir := LeastSquares.hasFDerivAt_objectiveGradient (Efun := φ)
    (J := fun R => fderiv ℝ (φ R)) Estar hE hJ (H.prodBasis b)
  have hsec : ∀ R, fderiv ℝ (fun η' => fderiv ℝ (φ R) η' (H.prodBasis b)) η =
      (ContinuousLinearMap.apply ℝ ℝ (H.prodBasis b)).comp (fderiv ℝ (fderiv ℝ (φ R)) η) :=
    fun R => ((ContinuousLinearMap.apply ℝ ℝ (H.prodBasis b)).hasFDerivAt.comp η (hJ R)).fderiv
  rw [objectiveHessian_apply]
  simp only [hgrad]
  rw [hdir.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.smul_apply, transpose_apply, residualJacobian_apply,
    momentHessian_apply, LeastSquares.residual, solvedChargeResidual_apply,
        Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun R _ => by rw [hcoord, hcoord, mul_comm]
  · refine Finset.sum_congr rfl fun R _ => ?_
    rw [show (fun η' => fderiv ℝ (fun η'' => H.momentMap γ η'' R) η' (H.prodBasis b)) =
        fun η' => fderiv ℝ (φ R) η' (H.prodBasis b) from rfl, hsec R]

/-- **The Hessian of the moment-fit objective at an admissible grammar**, on either arm (the priced
skeleton `G.cutIf cut`): the moment map is twice continuously differentiable in the logits, and at
every logit vector `η` and against any target `∇²Obj = J_resᵀ·J_res + Σ_R e_η(R)·∇²Γ̄(R)`. Here
`J_res` is the residual Jacobian, `e_η` the solved-charge residual and `∇²Γ̄(R)` the Hessian of the
solved charge of `R`. -/
theorem cutIf_objectiveHessian [DecidableEq V] {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (Estar : V → ℝ) :
    ContDiff ℝ 2 ((G.cutIf cut).momentMap γ) ∧
    ∀ η : G.ProdFun, (G.cutIf cut).objectiveHessian γ Estar η =
      ((G.cutIf cut).residualJacobian γ η)ᵀ * (G.cutIf cut).residualJacobian γ η +
        ∑ R : V, (G.cutIf cut).solvedChargeResidual γ Estar η R •
          (G.cutIf cut).momentHessian γ η R := by
  have hC : ContDiff ℝ 2 ((G.cutIf cut).momentMap γ) :=
    contDiff_momentMap_cutIf hadm cut
  exact ⟨hC, fun η => objectiveHessian_eq hC Estar η⟩

end Skeleton

end PricedGrammars

end ObjectiveHessian
