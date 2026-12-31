/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import PricedGrammars.Pricing.ChartBJacobian
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smoothness of the share chart: the softmax block as its differential

The per-rule softmax reparameterisation `θ ↦ m(θ)` (`Skeleton.softmaxShare`,
`m_p = n_R · exp θ_p / Σ_q exp θ_q` over the productions of the rule `R` of `p`, with `σ_q` the
normalised softmax) is real-analytic, and its differential is the block `m_p(δ_pq − σ_q)`
assembled over all rules. No hypothesis on the grammar is used: at a production of `R` the
denominator is a nonempty sum of exponentials, hence strictly positive.

## Main definitions

* `shareBlockCLM` — the softmax block assembled as a continuous linear map on
  logit directions.

## Main results

* `analyticAt_logit_coord`, `analyticAt_softmaxShare_coord` — a logit coordinate, and each
  coordinate of the share chart, is analytic.
* `analyticAt_softmaxShare`, `hasFDerivAt_softmaxShare` — the share chart is
  real-analytic and `shareBlockCLM` is its differential.
* `shareBlockCLM_apply`, `hasDerivAt_ray` — the block applied to a logit direction is the share
  derivative along it; the logit ray is differentiable with the direction as its derivative.

## Modeling decisions

* **The share space is the dependent product** `∀ R, G.Production R → ℝ`, and so is the logit
  space. No flattening into a Euclidean space and no inner product are introduced; the
  supremum-norm product instances supply everything the Fréchet derivative needs.
* **Pricing coordinates.** The softmax is a chart on share vectors; nothing here forms or
  edits a probability row.

## Scope

* **Pointwise, not set-level.** Every smoothness statement is at a point (`AnalyticAt`,
  `HasFDerivAt`); no statement over a set of logits is made.
* **The share chart only.** No smoothness of the fixed point of the share-operator as a function of
  the shares, no invertibility of its state Jacobian, and no chain rule for a functional of the
  solve is stated in this module.

## Tags

real analytic, share chart, softmax, Fréchet derivative, Jacobian
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace SoftmaxChartSmooth

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.ChartBJacobian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The logit chart: the softmax block as a Fréchet derivative -/

/-- **The softmax Jacobian as a continuous linear map** on logit directions: the per-rule block
`(S_R)_{p,q} = m_p(δ_pq − σ_q)`, assembled over all rules. Here `m` is the share chart at the logits
`θ` and `σ` is its normalised softmax. -/
noncomputable def shareBlockCLM (G : Skeleton V) (θ : ∀ R, G.Production R → ℝ) :
    (∀ R, G.Production R → ℝ) →L[ℝ] (∀ R, G.Production R → ℝ) :=
  ContinuousLinearMap.pi fun R => ContinuousLinearMap.pi fun p =>
    ∑ q : G.Production R, shareBlock G θ R p q •
      ((ContinuousLinearMap.proj q : (G.Production R → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj R : (∀ T, G.Production T → ℝ) →L[ℝ] (G.Production R → ℝ)))

omit [DecidableEq V] in
/-- The softmax Jacobian applied to a logit direction is the share
derivative along that direction. -/
theorem shareBlockCLM_apply (G : Skeleton V) (θ e : ∀ R, G.Production R → ℝ) :
    shareBlockCLM G θ e = shareDeriv G θ e := by
  funext R p
  rw [shareBlockCLM]
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact sum_shareBlock_eq_shareDeriv G θ e R p

omit [DecidableEq V] in
/-- A logit coordinate is analytic. -/
theorem analyticAt_logit_coord (G : Skeleton V) {R : V} (p : G.Production R)
    (θ₀ : ∀ T, G.Production T → ℝ) :
    AnalyticAt ℝ (fun θ : ∀ T, G.Production T → ℝ => θ R p) θ₀ :=
  ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj R :
      (∀ T, G.Production T → ℝ) →L[ℝ] (G.Production R → ℝ))).analyticAt θ₀

omit [DecidableEq V] in
/-- **The share chart is real-analytic**, coordinate by coordinate: a ratio of
exponential sums with a strictly positive denominator. -/
theorem analyticAt_softmaxShare_coord (G : Skeleton V) {R : V}
    (p : G.Production R) (θ₀ : ∀ T, G.Production T → ℝ) :
    AnalyticAt ℝ (fun θ : ∀ T, G.Production T → ℝ => G.softmaxShare θ R p) θ₀ := by
  have hne : Nonempty (G.Production R) := ⟨p⟩
  have hden : (0 : ℝ) < ∑ q : G.Production R, Real.exp (θ₀ R q) :=
    Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
  have h : (fun θ : ∀ T, G.Production T → ℝ => G.softmaxShare θ R p)
      = fun θ : ∀ T, G.Production T → ℝ =>
          (G.n R : ℝ) * (Real.exp (θ R p) / ∑ q : G.Production R, Real.exp (θ R q)) := rfl
  rw [h]
  refine analyticAt_const.fun_mul
    (AnalyticAt.fun_div ((analyticAt_logit_coord G p θ₀).rexp') ?_ hden.ne')
  exact Finset.analyticAt_fun_sum _ fun q _ => (analyticAt_logit_coord G q θ₀).rexp'

omit [DecidableEq V] in
/-- **The share chart is real-analytic** as a map into the share space. -/
theorem analyticAt_softmaxShare (G : Skeleton V)
    (θ₀ : ∀ T, G.Production T → ℝ) :
    AnalyticAt ℝ (fun θ => G.softmaxShare θ) θ₀ := by
  refine analyticAt_pi_iff.mpr fun R => ?_
  exact analyticAt_pi_iff.mpr fun p => analyticAt_softmaxShare_coord G p θ₀

omit [DecidableEq V] in
/-- The logit ray is differentiable in its parameter, with the direction as its
derivative. -/
theorem hasDerivAt_ray (G : Skeleton V) (θ e : ∀ R, G.Production R → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ray G θ e s) e t := by
  refine hasDerivAt_pi.mpr fun R => ?_
  refine hasDerivAt_pi.mpr fun p => ?_
  simpa [ray] using ((hasDerivAt_id t).mul_const (e R p)).const_add (θ R p)

omit [DecidableEq V] in
/-- **The softmax block is the Fréchet derivative of the share chart.** The directional derivatives
along logit rays determine the differential, and it is exactly the block `m_p(δ_pq − σ_q)`, where
`m` is the share chart at the logits `θ` and `σ` is its normalised softmax. -/
theorem hasFDerivAt_softmaxShare (G : Skeleton V) (θ : ∀ R, G.Production R → ℝ) :
    HasFDerivAt (fun θ' => G.softmaxShare θ') (shareBlockCLM G θ) θ := by
  have hL : HasFDerivAt (fun θ' => G.softmaxShare θ')
      (fderiv ℝ (fun θ' : ∀ T, G.Production T → ℝ => G.softmaxShare θ') θ) θ :=
    (analyticAt_softmaxShare G θ).differentiableAt.hasFDerivAt
  refine hL.congr_fderiv ?_
  ext e R p
  have hL0 : HasFDerivAt (fun θ' => G.softmaxShare θ')
      (fderiv ℝ (fun θ' : ∀ T, G.Production T → ℝ => G.softmaxShare θ') θ)
      (ray G θ e 0) := by
    rw [ray_zero]
    exact hL
  have hcomp := hL0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_ray G θ e 0)
  have hrow : HasDerivAt (fun s : ℝ => G.softmaxShare (ray G θ e s) R)
      ((fderiv ℝ (fun θ' : ∀ T, G.Production T → ℝ => G.softmaxShare θ') θ) e R) 0 :=
    hasDerivAt_pi.mp hcomp R
  have hcoord : HasDerivAt (fun s : ℝ => G.softmaxShare (ray G θ e s) R p)
      ((fderiv ℝ (fun θ' : ∀ T, G.Production T → ℝ => G.softmaxShare θ') θ) e R p) 0 :=
    hasDerivAt_pi.mp hrow p
  rw [hcoord.unique (hasDerivAt_softmaxShare G θ e p), shareBlockCLM_apply]

end SoftmaxChartSmooth

end PricedGrammars
