/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The moment objective's gradient and Hessian

Calculus of the moment-matching least-squares objective, stated abstractly. For moment maps
`E_R` with derivatives `J R θ`, the objective `g(θ) = ½ Σ_R (E_R(θ) − E*_R)²` has differential
`Σ_R (ρ_E)_R · J R θ` (`hasFDerivAt_objective`, needing `E_R` differentiable at `θ`). When every
`E_R` is differentiable everywhere and each `J R` is differentiable at `θ`, the derivative of
that differential along a direction `u` is the Gauss–Newton term plus the curvature term
`Σ_R (ρ_E)_R d²E_R` (`hasFDerivAt_objectiveGradient`), the product rule read as the Hessian
`H_θ = J_resᵀ J_res + Σ_R (ρ_E)_R d²E_R` when the `J R θ` are the rows of a Jacobian `J_res`.

## Main definitions

* `objective`, `residual`, `objectiveDiff` — the moment-matching least-squares
  objective, its residual, and the derivative of the residual map.

## Main results

* `hasFDerivAt_objective` — the chain rule for the least-squares objective.
* `hasFDerivAt_objectiveGradient` — **the Hessian**, with the Gauss–Newton term and the
  curvature term as the two halves of a product rule (moment maps differentiable everywhere,
  their derivatives differentiable at the point).

## Modeling decisions

* **Abstract calculus.** The moment functions `E_R(θ)` of the objective are arbitrary
  differentiable maps on a normed parameter space, indexed by a finite type, and their
  derivatives `J R θ` are supplied.
* **The residual's sign.** `ρ_E = E(θ) − E*`, so that the gradient is `Σ_R (ρ_E)_R · J R θ`
  with no sign.

## Scope

**The moment functions are supplied.** No moment map, fixed point or Jacobian is constructed or
differentiated here; the results hold for any supplied differentiable
family. The Hessian is stated one direction `u` at a time, as the derivative of
`θ ↦ (objectiveDiff θ) u`; no second-order Taylor bound or convexity statement is made.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, ch. 10
  (least-squares problems).

## Tags

Jacobian, Gauss–Newton, least squares, Hessian
-/

@[expose] public section

open Matrix Filter

open scoped Topology BigOperators Matrix

namespace LeastSquares

/-! ### The gradient and the Hessian of the moment objective -/

section Objective

variable {ι P : Type*} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The moment-matching objective `g(θ) = ½ Σ_R (E_R(θ) − E*_R)²`. -/
noncomputable def objective (Efun : ι → P → ℝ) (Estar : ι → ℝ) (θ : P) : ℝ :=
  (1 / 2) * ∑ R, (Efun R θ - Estar R) ^ 2

/-- The moment residual `ρ_E = E(θ) − E*` — this sign, so that `∇g = J_resᵀ ρ_E`. -/
noncomputable def residual (Efun : ι → P → ℝ) (Estar : ι → ℝ) (θ : P) (R : ι) : ℝ :=
  Efun R θ - Estar R

/-- The objective's differential as a map: the sum `Σ_R (ρ_E)_R · J R θ` of the supplied maps
`J R θ` weighted by the residuals `ρ_E`. It is the differential when each `J R θ` is the derivative
of `E_R` at `θ` (`LeastSquares.hasFDerivAt_objective`). -/
noncomputable def objectiveDiff (Efun : ι → P → ℝ) (Estar : ι → ℝ)
    (J : ι → P → (P →L[ℝ] ℝ)) (θ : P) : P →L[ℝ] ℝ :=
  ∑ R, residual Efun Estar θ R • J R θ

/-- **The gradient.** `∇_θ g = J_resᵀ ρ_E`: the differential of the
moment-matching objective is the residual-weighted sum of the moment
differentials, which is exactly the transpose of the residual Jacobian applied
to the residual, when the moment differentials are the rows of the residual Jacobian. -/
theorem hasFDerivAt_objective {Efun : ι → P → ℝ} {J : ι → P → (P →L[ℝ] ℝ)} {θ : P}
    (Estar : ι → ℝ) (hE : ∀ R, HasFDerivAt (Efun R) (J R θ) θ) :
    HasFDerivAt (objective Efun Estar) (objectiveDiff Efun Estar J θ) θ := by
  have hterm : ∀ R : ι, HasFDerivAt (fun θ' => (Efun R θ' - Estar R) ^ 2)
      ((2 * (Efun R θ - Estar R)) • J R θ) θ := by
    intro R
    have h1 : HasFDerivAt (fun θ' => Efun R θ' - Estar R) (J R θ) θ :=
      (hE R).sub_const _
    simpa using h1.pow 2
  have hsum := HasFDerivAt.fun_sum (fun R (_ : R ∈ Finset.univ) => hterm R)
  have hhalf := hsum.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_fderiv ?_
  ext v
  simp only [objectiveDiff, residual, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  ring

/-- **The Hessian.** The derivative of the gradient map splits into the Gauss–Newton term
`J_resᵀ J_res` — the products of first derivatives — and the curvature term `Σ_R (ρ_E)_R d²E_R`. The
statement is the product rule read one direction `u` at a time, which is what
"`H_θ = J_resᵀJ_res + Σ_R (ρ_E)_R d²E_R`" says as a bilinear form. Here each `E_R` has derivative
`J R θ'` at every `θ'`, and each `J R` is differentiable at `θ`. -/
theorem hasFDerivAt_objectiveGradient {Efun : ι → P → ℝ} {J : ι → P → (P →L[ℝ] ℝ)}
    {Hess : ι → (P →L[ℝ] (P →L[ℝ] ℝ))} {θ : P} (Estar : ι → ℝ)
    (hE : ∀ R θ', HasFDerivAt (Efun R) (J R θ') θ')
    (hJ : ∀ R, HasFDerivAt (J R) (Hess R) θ) (u : P) :
    HasFDerivAt (fun θ' => objectiveDiff Efun Estar J θ' u)
      (∑ R, ((J R θ u) • J R θ
        + residual Efun Estar θ R • (ContinuousLinearMap.apply ℝ ℝ u).comp (Hess R))) θ := by
  have hterm : ∀ R : ι, HasFDerivAt (fun θ' => residual Efun Estar θ' R * J R θ' u)
      ((J R θ u) • J R θ
        + residual Efun Estar θ R • (ContinuousLinearMap.apply ℝ ℝ u).comp (Hess R)) θ := by
    intro R
    have h1 : HasFDerivAt (fun θ' => residual Efun Estar θ' R) (J R θ) θ :=
      (hE R θ).sub_const _
    have h2 : HasFDerivAt (fun θ' => J R θ' u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (Hess R)) θ :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp θ (hJ R)
    have h3 := h1.mul h2
    refine h3.congr_fderiv ?_
    ext v
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum (fun R (_ : R ∈ Finset.univ) => hterm R)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards with θ'
  simp [objectiveDiff]

end Objective

end LeastSquares
