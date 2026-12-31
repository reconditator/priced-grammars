/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PricedGrammars.Estimation.ChargeInference
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.ChargeReadoutRecharge
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Moments.StatMomentDerivative
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.Solver.SolveSensitivity

/-!
# The solve and the chart in emphasis coordinates

Fix a positive charge `γ` and positive unnormalised shares `m` on a productive skeleton. An
*emphasis* is a real production function `h`, and it re-charges the skeleton by `γ̃ = γ·e^h` (the
`Recharge.rechargedCharge γ h`). This file differentiates the solve
`h ↦ Γ̄_{γ·e^h, m}` and the chart `h ↦ P_{γ·e^h, m}` in the emphasis, and identifies the directions
along which the chart does not move.

Write `Γ̄` for the solve at `(γ̃, m)`, `Γ̄(p) = γ̃(p) + Σ_S c_p(S)·Γ̄(S)` for its solved charges
through the productions, `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))` for the chart and `J` for the solver
Jacobian. For rows `Q` and a vector `dir` on the rules (a direction of the solved charges), the
*candidate charge at shares `m`* is `γ^m_dir(p) = m_p·dir(R)/(n_R·Q(p|R)) − Σ_S c_p(S)·dir(S)`, the
implied charge at `dir` of the values `m_p·dir(R)/(n_R·Q(p|R))` through the productions (at `m ≡ 1`
it is the `candidateCharge`).

## Main definitions

* `Skeleton.prodScale` — pointwise scaling `dh ↦ a·dh` of production functions, as a
  continuous linear map.
* `Skeleton.shareCandidateEmphasisMap` — the linear map `dir ↦ γ^m_dir/a`, the candidate
  charge read in emphasis coordinates (divided by a charge `a`).

## Main results

* `EmphasisSensitivity.hasFDerivAt_rechargedCharge` — `d(γ·e^h) = (γ·e^h)·dh`.
* `EmphasisSensitivity.hasFDerivAt_emphasisSolve`,
  `EmphasisSensitivity.differentiableAt_emphasisChart` — the solve and the chart are
  differentiable in the emphasis.
* `EmphasisSensitivity.fderiv_emphasisSolve_apply`,
  `EmphasisSensitivity.fderiv_emphasisSolve_prodBasis` — `dΓ̄ = (I − J)⁻¹·∂_γΦ(Γ̄)·(γ̃·dh)`, and
  along the coordinate direction of a production `p` of `R`,
  `∂Γ̄(S)/∂h_p = ((I − J)⁻¹)_{S,R}·Γ̄(R)·P(p|R)·γ̃(p)/Γ̄(p)`.
* `EmphasisSensitivity.emphasisSolve_mono` — every solved charge is nondecreasing in every
  emphasis coordinate, on the map over all emphases.
* `EmphasisSensitivity.fderiv_emphasisChart_apply` —
  `dP(p|R) = P(p|R)·(dΓ̄(R)/Γ̄(R) − dΓ̄(p)/Γ̄(p))` with `dΓ̄(p) = γ̃(p)·dh(p) + Σ_S c_p(S)·dΓ̄(S)`.
* `EmphasisSensitivity.chargeDifferential_shareCandidateCharge`,
  `EmphasisSensitivity.chargeDifferential_shareCandidateCharge_chart` — at a fixed point `Γ̄` with
  tangent map `D_{Γ̄}`, `∂_γΦ(Γ̄)·γ^m_dir = dir − D_{Γ̄}·dir` for the candidate charge of the
  pricing output; at the solve this reads `∂_γΦ(Γ̄)·γ^m_dir = (I − J)·dir`.
* `EmphasisSensitivity.shareCandidateCharge_injective` — `dir ↦ γ^m_dir` is injective at the chart
  rows.
* `EmphasisSensitivity.fderiv_emphasisChart_eq_zero_iff`,
  `EmphasisSensitivity.setOf_fderiv_emphasisChart_eq_zero`,
  `EmphasisSensitivity.finrank_ker_fderiv_emphasisChart` — the kernel of the chart differential in
  the emphasis is `{γ^m_dir/γ̃ : dir ∈ ℝ^V}`, of dimension the number of rules.
* `EmphasisSensitivity.eq_shareCandidateCharge_of_chart_eq`,
  `EmphasisSensitivity.chart_shareCandidateCharge` — a positive charge prices the chart rows at
  shares `m` exactly when it is the candidate charge of its own solve.
* `EmphasisSensitivity.tangentConeAt_setOf_chart_eq` — the tangent cone at a positive charge of the
  positive charges pricing its chart rows at `m` is `{γ^m_dir : dir ∈ ℝ^V}`.
* `EmphasisSensitivity.emphasis_sensitivity` — the five statements together, at a share vector.

## Modeling decisions

* **Spaces.** Emphases and charges live in `G.ProdFun` with the supremum-norm product instances;
  "the derivative in the emphasis" is Mathlib's `fderiv` of the map `h ↦ …` at `h`, and a partial
  derivative is that derivative along the coordinate direction `G.prodBasis ⟨R, p⟩`.
* **Differentiability is cited.** The joint analyticity of the solve and of the chart in
  `(γ, m)` is proved in `ChargedSolveAnalytic` and `SoftmaxChartSmooth`; the emphasis maps are
  their composites with `h ↦ (γ·e^h, m)`, and the closed forms are read off the differential of the
  solve and a line derivative of the pricing formula.
* **Unnormalised shares where the mathematics allows.** Every derivative and kernel statement holds
  at positive unnormalised shares; only the bundled statement asks for a share vector.
* **The tangent cone** is Mathlib's `tangentConeAt` at the charge, of the set of positive charges
  whose chart at the fixed shares equals the chart at that charge.

## Scope

First-order statements only, at a positive charge and positive unnormalised shares on a productive
skeleton. Nothing here bounds the derivatives, gives second-order information, or
treats a nonnegative function in place of the charge that vanishes somewhere, or a vanishing
unnormalised share. The set of charges pricing a law at fixed shares is described by its tangent
cone at one of its points and, through `eq_shareCandidateCharge_of_chart_eq` and
`chart_shareCandidateCharge`, as the positive `γ^m_dir` with `dir` positive; no further property of
it (connectedness, convexity) is stated. No probability row is formed or edited: the objects are
charges, emphases, unnormalised shares, solved charges and their differentials, and the chart is
read as the pricing output.

## Tags

emphasis, sensitivity, implicit differentiation, tangent cone, candidate charge
-/

@[expose] public section

open Matrix Filter Set
open scoped BigOperators Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **Pointwise scaling** by a production function `a`: the continuous linear map
`dh ↦ a·dh`, production by production. -/
noncomputable def prodScale (a : G.ProdFun) : G.ProdFun →L[ℝ] G.ProdFun :=
  ContinuousLinearMap.pi fun R => ContinuousLinearMap.pi fun p =>
    a R p • ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)))

/-- Unfolding the pointwise scaling. -/
@[simp]
lemma prodScale_apply (a dh : G.ProdFun) (R : V) (p : G.Production R) :
    G.prodScale a dh R p = a R p * dh R p := rfl

/-- **The candidate charge in emphasis coordinates**: the linear map `E ↦ γ^m_E/a`, the candidate
charge at shares `m` of rows `Q` divided by a charge `a`, production by production. JUNK VALUE: `0`
at a production where `a` vanishes; elsewhere it inherits the junk value of `shareCandidateCharge`.
-/
noncomputable def shareCandidateEmphasisMap (Q m a : G.ProdFun) : (V → ℝ) →ₗ[ℝ] G.ProdFun where
  toFun E R p := G.shareCandidateCharge Q m E R p / a R p
  map_add' E F := by
    funext R p
    have h := congrFun (congrFun ((G.shareCandidateChargeMap Q m).map_add E F) R) p
    simp only [shareCandidateChargeMap_apply, Pi.add_apply] at h
    simp only [Pi.add_apply, h, add_div]
  map_smul' c E := by
    funext R p
    have h := congrFun (congrFun ((G.shareCandidateChargeMap Q m).map_smul c E) R) p
    simp only [shareCandidateChargeMap_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h, mul_div_assoc]

/-- Unfolding the candidate charge in emphasis coordinates. -/
@[simp]
lemma shareCandidateEmphasisMap_apply (Q m a : G.ProdFun) (E : V → ℝ) (R : V) (p : G.Production R) :
    G.shareCandidateEmphasisMap Q m a E R p = G.shareCandidateCharge Q m E R p / a R p := rfl

end Skeleton

namespace EmphasisSensitivity

open Skeleton Recharge

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The modulated charge -/

/-- **The modulated charge is differentiable in the emphasis**, with derivative the pointwise
scaling by the modulated charge: `d(γ·e^h) = (γ·e^h)·dh`. -/
theorem hasFDerivAt_rechargedCharge (γ h : G.ProdFun) :
    HasFDerivAt (fun h' : G.ProdFun => rechargedCharge γ h')
      (G.prodScale (rechargedCharge γ h)) h := by
  refine hasFDerivAt_pi'' fun R => hasFDerivAt_pi'' fun p => ?_
  have h1 : HasFDerivAt (fun h' : G.ProdFun => h' R p)
      ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ))) h :=
    ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ))).hasFDerivAt
  have h2 : HasFDerivAt (fun h' : G.ProdFun => rechargedCharge γ h' R p)
      (γ R p • Real.exp (h R p) • ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)))) h :=
    h1.exp.const_mul (γ R p)
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun dh => ?_)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.proj_apply,
    prodScale_apply, rechargedCharge_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Along the line `t ↦ h + t·dh`, the modulated charge moves at a production with derivative
`(γ·e^h)(p)·dh(p)` at `t = 0`. -/
theorem hasDerivAt_rechargedCharge_line (γ h dh : G.ProdFun) (R : V) (p : G.Production R) :
    HasDerivAt (fun t : ℝ => rechargedCharge γ (h + t • dh) R p)
      (rechargedCharge γ h R p * dh R p) 0 :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_logitLine (hasFDerivAt_rechargedCharge γ h) dh) R)
    p

/-! ### The solve in the emphasis -/

/-- **The emphasis solve is differentiable.** On a productive skeleton, at a positive
charge `γ` and positive unnormalised shares `m`, the map `h ↦ Γ̄_{γ·e^h, m}` has at every emphasis
`h` the derivative of the joint solve at `(γ·e^h, m)` taken along `((γ·e^h)·dh, 0)`. -/
theorem hasFDerivAt_emphasisSolve (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (h : G.ProdFun) :
    HasFDerivAt (fun h' : G.ProdFun => G.chargedLfp (rechargedCharge γ h') m)
      ((fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2)
          (rechargedCharge γ h, m)).comp
        ((G.prodScale (rechargedCharge γ h)).prod 0)) h := by
  have hS := (ChargedSolveAnalytic.analyticAt_chargedLfp hG (rechargedCharge_pos hγ h)
    hm).differentiableAt.hasFDerivAt
  have hg : HasFDerivAt (fun h' : G.ProdFun => (rechargedCharge γ h', m))
      ((G.prodScale (rechargedCharge γ h)).prod 0) h :=
    (hasFDerivAt_rechargedCharge γ h).prodMk (hasFDerivAt_const m h)
  exact hS.comp h hg

/-- **The differential of the emphasis solve, in closed form.** On a productive skeleton,
at a positive charge `γ`, positive unnormalised shares `m` and an emphasis `h`, with
`γ̃ = γ·e^h`, `Γ̄` the solve at `(γ̃, m)` and `J` the solver Jacobian there, the derivative of
`h ↦ Γ̄_{γ·e^h, m}` along `dh` is `(I − J)⁻¹·∂_γΦ(Γ̄)·(γ̃·dh)`. -/
theorem fderiv_emphasisSolve_apply [DecidableEq V] (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (h dh : G.ProdFun)
        :
    fderiv ℝ (fun h' : G.ProdFun => G.chargedLfp (rechargedCharge γ h') m) h dh =
      (1 - G.solverJacobian (rechargedCharge γ h) m)⁻¹ *ᵥ
        G.chargeDifferential (rechargedCharge γ h) m (G.chargedLfp (rechargedCharge γ h) m)
          (G.prodScale (rechargedCharge γ h) dh) := by
  rw [(hasFDerivAt_emphasisSolve hG hγ hm h).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    _root_.zero_apply]
  rw [SolveSensitivity.fderiv_chargedLfp_apply hG (rechargedCharge_pos hγ h) hm]
  have hz : G.shareDifferential (rechargedCharge γ h) m
      (G.chargedLfp (rechargedCharge γ h) m) 0 = 0 := by
    funext R
    simp [shareDifferential_apply]
  rw [hz, add_zero]

/-- **The partial derivatives of the emphasis solve.** On a productive skeleton, at a
positive charge `γ`, positive unnormalised shares `m` and an emphasis `h`, with `γ̃ = γ·e^h`, `Γ̄`
the solve at `(γ̃, m)`, `P` the chart, `Γ̄(p)` the solved charges through the productions and `J`
the solver Jacobian there: for a production `p` of `R`,
`∂Γ̄(S)/∂h_p = ((I − J)⁻¹)_{S,R}·Γ̄(R)·P(p|R)·γ̃(p)/Γ̄(p)`. -/
theorem fderiv_emphasisSolve_prodBasis [DecidableEq V] [DecidableEq ((R : V) × G.Production R)]
    (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (h : G.ProdFun) (R : V) (p : G.Production R) (S : V) :
    fderiv ℝ (fun h' : G.ProdFun => G.chargedLfp (rechargedCharge γ h') m) h
        (G.prodBasis ⟨R, p⟩) S =
      (1 - G.solverJacobian (rechargedCharge γ h) m)⁻¹ S R *
        (G.chargedLfp (rechargedCharge γ h) m R * G.chart (rechargedCharge γ h) m R p *
            rechargedCharge γ h R p /
          G.prodChargeFun (rechargedCharge γ h) (G.chargedLfp (rechargedCharge γ h)
              m) R p) := by
  set γt := rechargedCharge γ h with hγt
  set Γ := G.chargedLfp γt m with hΓdef
  have hγt : G.IsPositiveCharge γt := rechargedCharge_pos hγ h
  have hΓ : G.IsNonnegFixedPoint γt m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγt hm hG
  have hdiff : G.chargeDifferential γt m Γ (G.prodScale γt (G.prodBasis ⟨R, p⟩)) =
      Pi.single R (G.chargePartial γt m Γ p * γt R p) := by
    funext R'
    rw [chargeDifferential_apply, ← G.sum_mul_prodBasis (fun R' q => G.chargePartial γt m Γ q *
      γt R' q) R p R']
    exact Finset.sum_congr rfl fun q _ => by rw [prodScale_apply]; ring
  rw [fderiv_emphasisSolve_apply hG hγ hm h, hdiff]
  simp only [Matrix.mulVec, dotProduct_single]
  congr 1
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hw : G.prodCharge γt Γ p ≠ 0 := (ChargedSolveDynamics.prodCharge_pos hγt hΓ.1 p).ne'
  rw [G.chargePartial_of_isNonnegFixedPoint hΓ, chart_eq,
      pricingOutput_apply, prodChargeFun_apply]
  change Γ R ^ 2 * m R p / ((G.n R : ℝ) * G.prodCharge γt Γ p ^ 2) * γt R p =
    Γ R * (m R p * Γ R / ((G.n R : ℝ) * G.prodCharge γt Γ p)) * γt R p / G.prodCharge γt Γ p
  field_simp

/-- **Every solved charge is nondecreasing in every emphasis coordinate.** On a productive
skeleton, at a positive charge `γ` and positive unnormalised shares `m`, raising the emphasis at
every production raises the solve `Γ̄_{γ·e^h, m}` at every rule. -/
theorem emphasisSolve_mono (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {h₁ h₂ : G.ProdFun} (hle : ∀ (R : V) (p : G.Production R), h₁ R
        p ≤ h₂
        R p)
    (S : V) :
    G.chargedLfp (rechargedCharge γ h₁) m S
        ≤ G.chargedLfp (rechargedCharge γ h₂) m S :=
  SolveSensitivity.chargedLfp_mono_charge hG (rechargedCharge_pos hγ h₁)
    (rechargedCharge_pos hγ h₂) hm
    (fun R p => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hle R p)) (hγ R p).le) S

/-! ### The chart in the emphasis -/

/-- **The emphasis chart is differentiable**: on a productive skeleton, at a positive
charge `γ` and positive unnormalised shares `m`, the map `h ↦ P_{γ·e^h, m}` is differentiable at
every emphasis. -/
theorem differentiableAt_emphasisChart (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (h : G.ProdFun) :
    DifferentiableAt ℝ (fun h' : G.ProdFun => G.chart (rechargedCharge γ h') m) h := by
  have hA := (ChargedSolveAnalytic.analyticAt_chart hG (rechargedCharge_pos hγ h)
    hm).differentiableAt
  exact hA.comp h
    ((hasFDerivAt_rechargedCharge γ h).prodMk (hasFDerivAt_const m h)).differentiableAt

/-- **The differential of the emphasis chart, in closed form.** On a productive skeleton,
at a positive charge `γ`, positive unnormalised shares `m` and an emphasis `h`, with
`γ̃ = γ·e^h`, `Γ̄` the solve, `P` the chart and `Γ̄(p)` the solved charges through the
productions at `(γ̃, m)`, and `dΓ̄` the derivative of the emphasis solve along `dh`: the chart moves
along `dh` by `dP(p|R) = P(p|R)·(dΓ̄(R)/Γ̄(R) − dΓ̄(p)/Γ̄(p))`,
with `dΓ̄(p) = γ̃(p)·dh(p) + Σ_S c_p(S)·dΓ̄(S)`. -/
theorem fderiv_emphasisChart_apply (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (h dh : G.ProdFun) (R : V)
    (p : G.Production R) :
    fderiv ℝ (fun h' : G.ProdFun => G.chart (rechargedCharge γ h') m) h dh R p =
      G.chart (rechargedCharge γ h) m R p *
        (fderiv ℝ (fun h' : G.ProdFun => G.chargedLfp (rechargedCharge γ h') m) h dh R /
            G.chargedLfp (rechargedCharge γ h) m R -
          (rechargedCharge γ h R p * dh R p +
              ∑ S, (G.mult R p S : ℝ) *
                fderiv ℝ (fun h' : G.ProdFun =>
                    G.chargedLfp (rechargedCharge γ h') m) h dh S) /
            G.prodChargeFun (rechargedCharge γ h) (G.chargedLfp (rechargedCharge γ h)
                m) R p) := by
  set F : G.ProdFun → V → ℝ := fun h' => G.chargedLfp (rechargedCharge γ h') m with hFdef
  set dW := fderiv ℝ F h dh with hdW
  have hF : DifferentiableAt ℝ F h := (hasFDerivAt_emphasisSolve hG hγ hm h).differentiableAt
  have hC := differentiableAt_emphasisChart hG hγ hm h
  -- the line derivative of the chart, read from its Fréchet derivative
  have hL : HasDerivAt
      (fun t : ℝ => G.chart (rechargedCharge γ (h + t • dh)) m R p)
      (fderiv ℝ (fun h' : G.ProdFun => G.chart (rechargedCharge γ h') m) h dh R p) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_logitLine hC.hasFDerivAt dh) R) p
  -- the same line derivative, by the quotient rule on the pricing formula
  have hnum : HasDerivAt (fun t : ℝ => m R p * F (h + t • dh) R) (m R p * dW R) 0 :=
    (hasDerivAt_line_apply hF dh R).const_mul _
  have hden : HasDerivAt
      (fun t : ℝ => (G.n R : ℝ) *
        (rechargedCharge γ (h + t • dh) R p + ∑ S, (G.mult R p S : ℝ) * F (h + t • dh) S))
      ((G.n R : ℝ) * (rechargedCharge γ h R p * dh R p +
        ∑ S, (G.mult R p S : ℝ) * dW S)) 0 :=
    ((hasDerivAt_rechargedCharge_line γ h dh R p).add
      (HasDerivAt.fun_sum fun S _ => (hasDerivAt_line_apply hF dh S).const_mul _)).const_mul _
  set γt := rechargedCharge γ h with hγtdef
  have hγt : G.IsPositiveCharge γt := rechargedCharge_pos hγ h
  have hWfix : G.IsNonnegFixedPoint γt m (F h) :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγt hm hG
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hwpos : 0 < G.prodCharge γt (F h) p := ChargedSolveDynamics.prodCharge_pos hγt hWfix.1 p
  have hWpos : 0 < F h R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγt hm hWfix R
  have h0 : (G.n R : ℝ) *
      (rechargedCharge γ (h + (0 : ℝ) • dh) R p +
        ∑ S, (G.mult R p S : ℝ) * F (h + (0 : ℝ) • dh) S) ≠ 0 := by
    rw [zero_smul, add_zero]
    exact mul_ne_zero hn hwpos.ne'
  have hQ := hnum.div hden h0
  have hfun : (fun t : ℝ => G.chart (rechargedCharge γ (h + t • dh)) m R p) =
      fun t : ℝ => m R p * F (h + t • dh) R / ((G.n R : ℝ) *
        (rechargedCharge γ (h + t • dh) R p + ∑ S, (G.mult R p S : ℝ) * F (h + t • dh) S)) :=
    rfl
  rw [hfun] at hL
  rw [hL.unique hQ]
  simp only [zero_smul, add_zero]
  rw [chart_eq, pricingOutput_apply, prodChargeFun_apply]
  change (m R p * dW R * ((G.n R : ℝ) * G.prodCharge γt (F h) p) -
        m R p * F h R * ((G.n R : ℝ) * (γt R p * dh R p + ∑ S, (G.mult R p S : ℝ) * dW S))) /
      ((G.n R : ℝ) * G.prodCharge γt (F h) p) ^ 2 =
    m R p * F h R / ((G.n R : ℝ) * G.prodCharge γt (F h) p) *
      (dW R / F h R - (γt R p * dh R p + ∑ S, (G.mult R p S : ℝ) * dW S) /
        G.prodCharge γt (F h) p)
  field_simp

/-! ### The candidate charge at shares `m` -/

/-- **The charge differential of the candidate charge.** On a skeleton, at a positive
charge `γ` and positive unnormalised shares `m` with a nonnegative fixed point `Γ`, and at the
pricing output `P` there: `∂_γΦ(Γ)·γ^m_E = E − D_Γ·E` for every vector `E`, with `D_Γ` the tangent
map at `Γ` (the fixed-point equation `Σ_p m_p/γ_Γ(p) = n_R/Γ(R)` absorbs the first term). -/
theorem chargeDifferential_shareCandidateCharge {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (E : V → ℝ) :
    G.chargeDifferential γ m Γ (G.shareCandidateCharge (G.pricingOutput γ m Γ) m E) =
      E - G.tangentMap γ m Γ *ᵥ E := by
  funext R
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hΓR : 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hw : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
    ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p
  have hs : 0 < ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ :=
    sum_mul_inv_prodCharge_pos hm hw
  have hfix : ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ = (G.n R : ℝ) / Γ R := by
    have h := hΓ.2 R
    unfold chargedPhiAtShares at h
    rw [div_eq_iff hs.ne'] at h
    rw [eq_div_iff hΓR.ne', h]
    ring
  have hterm : ∀ p : G.Production R,
      G.chargePartial γ m Γ p * G.shareCandidateCharge (G.pricingOutput γ m Γ) m E R p =
        Γ R * E R / (G.n R : ℝ) * (m R p * (G.prodCharge γ Γ p)⁻¹) -
          ∑ S, Γ R ^ 2 / (G.n R : ℝ) * (m R p * (G.mult R p S : ℝ) / G.prodCharge γ Γ p ^ 2) *
            E S := by
    intro p
    have hwp := (hw p).ne'
    have hmp := (hm R p).ne'
    rw [G.chargePartial_of_isNonnegFixedPoint hΓ,
        shareCandidateCharge_apply, pricingOutput_apply,
      mul_sub, Finset.mul_sum]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun S _ => by ring
  rw [chargeDifferential_apply, Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hfix, Pi.sub_apply]
  congr 1
  · field_simp
  · simp only [Matrix.mulVec, dotProduct, tangentMap_apply, hΓ.2 R]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]

/-- **The charge differential of the candidate charge at the chart rows.** On a productive
skeleton, at a positive charge `γ` and positive unnormalised shares `m`, with `Γ̄` the
solve, `P` the chart and `J` the solver Jacobian at `(γ, m)`: `∂_γΦ(Γ̄)·γ^m_E = (I − J)·E`. -/
theorem chargeDifferential_shareCandidateCharge_chart [DecidableEq V]
    (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares
        m)
    (E : V → ℝ) :
    G.chargeDifferential γ m (G.chargedLfp γ m) (G.shareCandidateCharge
        (G.chart γ m) m E) =
      (1 - G.solverJacobian γ m) *ᵥ E := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, solverJacobian_eq, chart_eq]
  exact chargeDifferential_shareCandidateCharge hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) E

/-- **The candidate charge at the chart rows is injective in `E`.** On a productive skeleton,
at a positive charge `γ` and positive unnormalised shares `m`, distinct vectors `E` give
distinct candidate charges `γ^m_E` at the rows `P_{γ,m}`: `I − J` is a unit at the fixed point. -/
theorem shareCandidateCharge_injective (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    Function.Injective (G.shareCandidateCharge (G.chart γ m) m) := by
  classical
  intro E F hEF
  have hW := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hdet : IsUnit (1 - G.solverJacobian γ m).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (ChargedSolveAnalytic.isUnit_one_sub_tangentMap hγ hm hW)
  have h := congrArg (G.chargeDifferential γ m (G.chargedLfp γ m)) hEF
  rw [chargeDifferential_shareCandidateCharge_chart hG hγ hm,
    chargeDifferential_shareCandidateCharge_chart hG hγ hm] at h
  have h' := congrArg (fun v => (1 - G.solverJacobian γ m)⁻¹ *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using h'

/-! ### The law-fixing emphasis directions -/

/-- **The directions along which the chart does not move.** On a productive skeleton, at a positive
charge `γ`, positive unnormalised shares `m` and an emphasis `h`, with `γ̃ = γ·e^h` and `P` the
chart at `(γ̃, m)`: the derivative of `h ↦ P_{γ·e^h, m}` vanishes along `dh` exactly when
`dh = γ^m_E/γ̃` for some vector `E`, with `γ^m_E` the candidate charge at the rows `P`. -/
theorem fderiv_emphasisChart_eq_zero_iff (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (h dh : G.ProdFun)
        :
    fderiv ℝ (fun h' : G.ProdFun => G.chart (rechargedCharge γ h') m) h dh = 0 ↔
      ∃ E : V → ℝ,
        G.shareCandidateEmphasisMap (G.chart (rechargedCharge γ h) m) m (rechargedCharge γ h) E =
          dh := by
  classical
  set F : G.ProdFun → V → ℝ := fun h' => G.chargedLfp (rechargedCharge γ h') m with hFdef
  set γt := rechargedCharge γ h with hγtdef
  have hγt : G.IsPositiveCharge γt := rechargedCharge_pos hγ h
  set Γ := G.chargedLfp γt m with hΓdef
  have hΓfix : G.IsNonnegFixedPoint γt m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγt hm hG
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγt hm hΓfix
  have hwpos : ∀ R (p : G.Production R), 0 < G.prodChargeFun γt Γ R p := fun _ p =>
    ChargedSolveDynamics.prodCharge_pos hγt hΓfix.1 p
  have hPpos : ∀ R (p : G.Production R), 0 < G.chart γt m R p :=
    UnnormalizedSharePricing.pricingOutput_pos hγt hm hΓfix
  have hratio : ∀ (R : V) (p : G.Production R) (X : ℝ),
      m R p * X / ((G.n R : ℝ) * G.chart γt m R p) = G.prodChargeFun γt Γ R p * X / Γ R := by
    intro R p X
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    have hmp := (hm R p).ne'
    have hΓR := (hΓpos R).ne'
    have hwp := (hwpos R p).ne'
    rw [chart_eq, pricingOutput_apply]
    change m R p * X / ((G.n R : ℝ) * (m R p * Γ R / ((G.n R : ℝ)
        * G.prodChargeFun γt Γ R p))) =
      G.prodChargeFun γt Γ R p * X / Γ R
    field_simp
  constructor
  · intro h0
    refine ⟨fderiv ℝ F h dh, ?_⟩
    funext R p
    have h1 := fderiv_emphasisChart_apply hG hγ hm h dh R p
    rw [h0] at h1
    have h2 := (mul_eq_zero.mp h1.symm).resolve_left (hPpos R p).ne'
    have hΓR := (hΓpos R).ne'
    have hwp := (hwpos R p).ne'
    have hγp := (hγt R p).ne'
    rw [shareCandidateEmphasisMap_apply, shareCandidateCharge_apply, hratio]
    rw [sub_eq_zero, div_eq_div_iff hΓR hwp] at h2
    rw [div_eq_iff hγp]
    field_simp
    linear_combination h2
  · rintro ⟨E, rfl⟩
    have hdet : IsUnit (1 - G.solverJacobian γt m).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (ChargedSolveAnalytic.isUnit_one_sub_tangentMap hγt hm hΓfix)
    have hscale : G.prodScale γt (G.shareCandidateEmphasisMap (G.chart γt m) m γt E) =
        G.shareCandidateCharge (G.chart γt m) m E := by
      funext R p
      rw [prodScale_apply, shareCandidateEmphasisMap_apply]
      field_simp [(hγt R p).ne']
    have hdΓ : fderiv ℝ F h (G.shareCandidateEmphasisMap (G.chart γt m) m γt E) = E := by
      rw [fderiv_emphasisSolve_apply hG hγ hm h, hscale,
        chargeDifferential_shareCandidateCharge_chart hG hγt hm, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    funext R p
    rw [fderiv_emphasisChart_apply hG hγ hm h _ R p, hdΓ, ← hγtdef, ← hΓdef,
      shareCandidateEmphasisMap_apply, shareCandidateCharge_apply, hratio, Pi.zero_apply,
      Pi.zero_apply]
    have hΓR := (hΓpos R).ne'
    have hwp := (hwpos R p).ne'
    have hγp := (hγt R p).ne'
    field_simp
    ring

/-- **The kernel of the emphasis chart differential, as a set.** On a productive skeleton,
at a positive charge `γ`, positive unnormalised shares `m` and an emphasis `h`, the directions
`dh` along which `h ↦ P_{γ·e^h, m}` has zero derivative are exactly `{γ^m_E/γ̃ : E ∈ ℝ^V}`, with
`γ̃ = γ·e^h` and the candidate charge taken at the chart rows at `(γ̃, m)`. -/
theorem setOf_fderiv_emphasisChart_eq_zero (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (h : G.ProdFun) :
    {dh : G.ProdFun |
        fderiv ℝ (fun h' : G.ProdFun => G.chart (rechargedCharge γ h') m) h dh = 0} =
      Set.range (G.shareCandidateEmphasisMap (G.chart (rechargedCharge γ h) m) m
        (rechargedCharge γ h)) := by
  ext dh
  exact fderiv_emphasisChart_eq_zero_iff hG hγ hm h dh

/-- **One law-fixing dimension per rule.** On a productive skeleton, at a positive
charge `γ`, positive unnormalised shares `m` and an emphasis `h`, the kernel of the derivative of
`h ↦ P_{γ·e^h, m}` has dimension the number of rules. -/
theorem finrank_ker_fderiv_emphasisChart (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (h : G.ProdFun) :
    Module.finrank ℝ (LinearMap.ker
        (fderiv ℝ (fun h' : G.ProdFun => G.chart (rechargedCharge γ h') m) h :
          G.ProdFun →ₗ[ℝ] G.ProdFun)) =
      Fintype.card V := by
  classical
  set γt := rechargedCharge γ h with hγtdef
  have hγt : G.IsPositiveCharge γt := rechargedCharge_pos hγ h
  have hker : LinearMap.ker
      (fderiv ℝ (fun h' : G.ProdFun => G.chart (rechargedCharge γ h') m) h :
        G.ProdFun →ₗ[ℝ] G.ProdFun) =
      LinearMap.range (G.shareCandidateEmphasisMap (G.chart γt m) m γt) := by
    ext dh
    rw [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact fderiv_emphasisChart_eq_zero_iff hG hγ hm h dh
  have hinj : Function.Injective (G.shareCandidateEmphasisMap (G.chart γt m) m γt) := by
    intro E F hEF
    apply shareCandidateCharge_injective hG hγt hm
    funext R p
    have h1 := congrFun (congrFun hEF R) p
    simp only [shareCandidateEmphasisMap_apply] at h1
    exact (div_left_inj' (hγt R p).ne').mp h1
  rw [hker, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-! ### The charges pricing a law at fixed shares -/

/-- **A charge pricing given rows is the candidate charge of its own solve.** On a productive
skeleton, a positive charge `γ'` whose chart at positive unnormalised shares `m` is `Q`
equals `γ^m_E` at the rows `Q` with `E` its solve `Γ̄_{γ', m}`. -/
theorem eq_shareCandidateCharge_of_chart_eq (hG : G.Productive)
    {γ' m Q : G.ProdFun} (hγ' : G.IsPositiveCharge γ') (hm : G.IsUnnormalizedShares m)
    (hQ : G.chart γ' m = Q) :
    γ' = G.shareCandidateCharge Q m (G.chargedLfp γ' m) := by
  subst hQ
  set Γ := G.chargedLfp γ' m with hΓdef
  have hΓ : G.IsNonnegFixedPoint γ' m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm hG
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ' hm hΓ
  conv_lhs => rw [← G.impliedCharge_prodCharge γ' Γ]
  unfold shareCandidateCharge
  congr 1
  funext R p
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hmp := (hm R p).ne'
  have hΓR := (hΓpos R).ne'
  have hwp := (ChargedSolveDynamics.prodCharge_pos hγ' hΓ.1 p).ne'
  rw [chart_eq, pricingOutput_apply, ← hΓdef]
  field_simp

/-- **A positive candidate charge at a positive vector prices the rows.** For positive
unnormalised shares `m`, strictly positive rows `Q` summing to one at every rule and a positive
vector `E`: if the candidate charge `γ^m_E` at the rows `Q` is positive, then its
solve at `m` is `E` and its chart at `m` is `Q`. -/
theorem chart_shareCandidateCharge {m Q : G.ProdFun} (hm : G.IsUnnormalizedShares
    m)
    (hQ : ∀ (R : V) (p : G.Production R), 0 < Q R p) (hQsum : ∀ R, ∑ p : G.Production R, Q R p = 1)
    {E : V → ℝ} (hE : ∀ R, 0 < E R)
    (hγ' : G.IsPositiveCharge (G.shareCandidateCharge Q m E)) :
    G.chargedLfp (G.shareCandidateCharge Q m E) m = E ∧
      G.chart (G.shareCandidateCharge Q m E) m = Q := by
  have hw : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge (G.shareCandidateCharge Q m E) E p :=
    fun _ p => ChargedSolveDynamics.prodCharge_pos hγ' (fun S => (hE S).le) p
  obtain ⟨hfix, hout⟩ :=
      ChargedChartBijection.isNonnegFixedPoint_of_mul_prodCharge_eq (m := m)
    hE hw hQsum fun R p => by
      have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
      have hQp := (hQ R p).ne'
      rw [shareCandidateCharge, prodCharge_impliedCharge]
      field_simp
  have hsol :=
      ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hγ' hm hfix
  exact ⟨hsol, by rw [chart_eq, hsol, hout]⟩

/-- **The tangent cone of the charges pricing a law at fixed shares.** On a productive skeleton,
at a positive charge `γ` and positive unnormalised shares `m`, with `P` the chart at
`(γ, m)`: the tangent cone at `γ` of the set of positive charges whose chart at `m` is `P` is
`{γ^m_E : E ∈ ℝ^V}`: the set lies in the subspace, and every direction of the subspace stays
in the set for a short positive time. -/
theorem tangentConeAt_setOf_chart_eq (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    tangentConeAt ℝ {γ' : G.ProdFun | G.IsPositiveCharge γ' ∧ G.chart γ' m = G.chart γ m} γ =
      Set.range (G.shareCandidateCharge (G.chart γ m) m) := by
  set Q := G.chart γ m with hQdef
  set Γ := G.chargedLfp γ m with hΓdef
  have hΓfix : G.IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓfix
  have hQpos : ∀ (R : V) (p : G.Production R), 0 < Q R p :=
    UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓfix
  have hQsum : ∀ R, ∑ p : G.Production R, Q R p = 1 := fun R =>
    (UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓfix).2 R
  have hγW : γ = G.shareCandidateCharge Q m Γ :=
    eq_shareCandidateCharge_of_chart_eq hG hγ hm rfl
  set L := LinearMap.range (G.shareCandidateChargeMap Q m) with hLdef
  have hLset : (L : Set G.ProdFun) = Set.range (G.shareCandidateCharge Q m) :=
    LinearMap.coe_range _
  apply Set.Subset.antisymm
  · intro y hy
    rw [← hLset]
    obtain ⟨α, l, hl, c, d, -, hmem, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
    refine L.closed_of_finiteDimensional.mem_of_tendsto hcd ?_
    filter_upwards [hmem] with n hn
    obtain ⟨hpos, hch⟩ := hn
    have h1 := eq_shareCandidateCharge_of_chart_eq hG hpos hm hch
    have hd : d n = G.shareCandidateChargeMap Q m (G.chargedLfp (γ + d n) m - Γ) := by
      rw [map_sub, shareCandidateChargeMap_apply, shareCandidateChargeMap_apply, ← h1, ← hγW]
      abel
    rw [hd]
    exact L.smul_mem (c n) (LinearMap.mem_range_self _ _)
  · rintro y ⟨E, rfl⟩
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := id)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
    have hcont : Continuous fun t : ℝ => γ + t • G.shareCandidateCharge Q m E :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ),
        γ + t • G.shareCandidateCharge Q m E ∈
          {Q' : G.ProdFun | ∀ R (p : G.Production R), 0 < Q' R p} := by
      apply hcont.continuousAt.preimage_mem_nhds
      rw [zero_smul, add_zero]
      exact ChargedSolveAnalytic.isOpen_setOf_pos.mem_nhds hγ
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ R, 0 < Γ R + t * E R := by
      refine Filter.eventually_all.2 fun R => ?_
      have ht : Tendsto (fun t : ℝ => Γ R + t * E R) (𝓝 0) (𝓝 (Γ R)) := by
        have := (continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
          (f := fun t : ℝ => Γ R + t * E R)
        simpa using this
      exact ht.eventually (lt_mem_nhds (hΓpos R))
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2] with t ht1 ht2
    have hlin : γ + id t • G.shareCandidateCharge Q m E =
        G.shareCandidateCharge Q m (Γ + t • E) := by
      have h := (G.shareCandidateChargeMap Q m).map_add Γ (t • E)
      rw [(G.shareCandidateChargeMap Q m).map_smul] at h
      simp only [shareCandidateChargeMap_apply] at h
      rw [h, ← hγW, id]
    have hpos : G.IsPositiveCharge (G.shareCandidateCharge Q m (Γ + t • E)) := hlin ▸ ht1
    refine ⟨hlin ▸ ht1, ?_⟩
    rw [hlin]
    exact (chart_shareCandidateCharge hm hQpos hQsum (E := Γ + t • E)
      (fun R => by simpa using ht2 R) hpos).2

/-! ### The statements together -/

/-- **The solve and the chart in emphasis coordinates.** On a productive skeleton, at a positive
charge `γ`, a share vector `m` and an emphasis `h`, with `γ̃ = γ·e^h`, and with `Γ̄` the solve,
`Γ̄(p)` the solved charge through `p`, `P` the chart, `J` the solver Jacobian and `γ^m_E` the
candidate charge of a vector `E` at the rows `P`, all at `(γ̃, m)`: the partial derivatives of the
solve are `∂Γ̄(S)/∂h_p = ((I − J)⁻¹)_{S,R}·Γ̄(R)·P(p|R)·γ̃(p)/Γ̄(p)`; every solved charge is
nondecreasing in every emphasis coordinate; the directions along which the chart does not move are
`{γ^m_E/γ̃}`; the tangent cone at `γ̃` of the positive charges pricing the chart rows at `m` is
`{γ^m_E}`; and the law-fixing directions have one dimension per rule. -/
theorem emphasis_sensitivity [DecidableEq V] (G : Skeleton V)
    [DecidableEq ((R : V) × G.Production R)] (hG : G.Productive) (γ m h :
        G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    (∀ (R : V) (p : G.Production R) (S : V),
      fderiv ℝ (fun h' : G.ProdFun => G.chargedLfp (Recharge.rechargedCharge γ h') m) h
          (G.prodBasis ⟨R, p⟩) S =
        (1 - G.solverJacobian (Recharge.rechargedCharge γ h) m)⁻¹ S R *
          (G.chargedLfp (Recharge.rechargedCharge γ h) m R *
              G.chart (Recharge.rechargedCharge γ h) m R p *
              Recharge.rechargedCharge γ h R p /
            G.prodChargeFun (Recharge.rechargedCharge γ h)
              (G.chargedLfp (Recharge.rechargedCharge γ h) m) R p)) ∧
    (∀ h₁ h₂ : G.ProdFun, (∀ (R : V) (p : G.Production R), h₁ R p ≤ h₂ R p) →
      ∀ S : V, G.chargedLfp (Recharge.rechargedCharge γ h₁) m S ≤
        G.chargedLfp (Recharge.rechargedCharge γ h₂) m S) ∧
    {dh : G.ProdFun |
        fderiv ℝ (fun h' : G.ProdFun => G.chart (Recharge.rechargedCharge γ h') m) h dh = 0} =
      Set.range (fun E : V → ℝ => fun (R : V) (p : G.Production R) =>
        (m R p * E R / ((G.n R : ℝ) * G.chart (Recharge.rechargedCharge γ h) m R p) -
            ∑ S : V, (G.mult R p S : ℝ) * E S) /
          Recharge.rechargedCharge γ h R p) ∧
    tangentConeAt ℝ {γ' : G.ProdFun | G.IsPositiveCharge γ' ∧
        G.chart γ' m = G.chart (Recharge.rechargedCharge γ h) m}
        (Recharge.rechargedCharge γ h) =
      Set.range (fun E : V → ℝ => fun (R : V) (p : G.Production R) =>
        m R p * E R / ((G.n R : ℝ) * G.chart (Recharge.rechargedCharge γ h) m R p) -
          ∑ S : V, (G.mult R p S : ℝ) * E S) ∧
    Module.finrank ℝ (LinearMap.ker
        (fderiv ℝ (fun h' : G.ProdFun => G.chart (Recharge.rechargedCharge γ h') m) h :
          G.ProdFun →ₗ[ℝ] G.ProdFun)) =
      Fintype.card V :=
  ⟨fderiv_emphasisSolve_prodBasis hG hγ hm.1 h,
    fun _ _ hle S => emphasisSolve_mono hG hγ hm.1 hle S,
    setOf_fderiv_emphasisChart_eq_zero hG hγ hm.1 h,
    tangentConeAt_setOf_chart_eq hG (rechargedCharge_pos hγ h) hm.1,
    finrank_ker_fderiv_emphasisChart hG hγ hm.1 h⟩

end EmphasisSensitivity

end PricedGrammars
