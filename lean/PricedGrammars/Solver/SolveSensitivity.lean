/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.ResolveChange
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargedSolveAnalytic

/-!
# Sensitivity of the charged solve in the charge and the unnormalised shares

The charged operator at shares `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` has, on a productive
skeleton, a unique nonnegative fixed point `Γ̄_{γ,m}` at every positive charge `γ`
and positive vector of unnormalised shares `m`. This file differentiates the solution map
`(γ, m) ↦ Γ̄_{γ,m}` and reads the monotonicity of the solved charges through the productions.

The differential is read off the fixed-point identity itself: the operator is jointly analytic
in the charge, the unnormalised shares and the state, the solve is analytic (both already
available), and `Φ_{γ,m}(Γ̄_{γ,m}) = Γ̄_{γ,m}` holds on a whole neighbourhood of every positive
pair. The chain rule then turns the identity into `dΓ̄ = ∂_γΦ·dγ + ∂_mΦ·dm + D_{Γ̄}·dΓ̄`, which is
one linear solve with `I − D_{Γ̄}` — a unit at a fixed point.

Monotonicity is a separate, derivative-free statement: raising the charge raises the fixed point,
raising the unnormalised shares lowers it, everywhere on the domain, by comparison with
supersolutions. That statement is another module's
(`SolveSensitivity.chargedLfp_mono_charge`,
`SolveSensitivity.chargedLfp_anti_mult`, of `ChargedLfp`), as are the
joint derivative of the operator (`SolveSensitivity.fderiv_chargedPhiAtShares_joint` of
`ChargedSolveAnalytic`) and its antitonicity in the unnormalised shares
(`SolveSensitivity.chargedPhiAtShares_anti_mult` of `ChargedAtShares`); this file uses them.

## Main results

* `SolveSensitivity.fderiv_chargedLfp_apply` — the differential of the solve:
  `dΓ̄ = (I − D_{Γ̄})⁻¹·(∂_γΦ(Γ̄)·dγ + ∂_mΦ(Γ̄)·dm)`.
* `SolveSensitivity.fderiv_chargedLfp_share` — the same along a pure share direction,
  where the charge differential drops out and one linear solve remains.
* `SolveSensitivity.shareStepPredictor_eq_add_fderiv` — the first-order predictor at any new shares
  is the solve at the old vector of unnormalised shares plus the differential taken at the share
  increment.
* `InflatedPredictor.continuousAt_shareStepPredictor` — the predictor is continuous in the new
  unnormalised shares at `m`, where it equals `Γ̄_{γ,m}`.
* `Skeleton.prodChargeFun_le_of_charge_le` — raising the charge (`γ ≤ γ'`, both
  positive) raises the solved charge through every production, at positive unnormalised shares on
  a productive skeleton.

## Modeling decisions

* **Spaces.** Charges and unnormalised shares live in `G.ProdFun`, states in `V → ℝ`, with the
  supremum-norm product instances; "the differential" is the Fréchet derivative of
  `fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2` at `(γ, m)`.
* **No second implicit function theorem.** The analyticity of the solve is taken as given and the
  formula is obtained by differentiating the fixed-point identity through the chain rule; the
  inverse `(I − D_{Γ̄})⁻¹` is the matrix inverse at a fixed point, where `I − D_{Γ̄}` is a unit.
* **Monotonicity is read on the map, not on the derivative.** The order statements used here hold
  at every pair of positive parameters, not only infinitesimally.
* **The share increment is unconstrained.** The predictor statement puts no normalisation on
  the increment `m' − m`; it is the general share direction.

## Scope

Every result assumes a productive skeleton, a strictly positive charge and
strictly positive unnormalised shares. Nothing here bounds the size of the differential, gives any
second-order information, treats a closed face (an unnormalised share or a production charge
vanishing), or says anything at a function in place of the charge that is not everywhere positive.
No probability row is formed or edited: the objects are charges, unnormalised shares, solved
charges and their differentials.

## Tags

implicit differentiation, sensitivity, fixed point, monotone, harmonic mean
-/

@[expose] public section

open Matrix Filter
open scoped BigOperators Topology

namespace PricedGrammars

namespace SolveSensitivity

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The derivative of the operator in all three arguments -/

/-! ### The differential of the solve -/

/-- **The differential of the solve.** On a productive skeleton, at a positive
charge and positive unnormalised shares, the Fréchet derivative of `(γ, m) ↦ Γ̄_{γ,m}` in the
direction `(dγ, dm)` is the single linear solve
`(I − D_{Γ̄})⁻¹·(∂_γΦ(Γ̄)·dγ + ∂_mΦ(Γ̄)·dm)` with `D_{Γ̄}` the tangent map at the solve. -/
theorem fderiv_chargedLfp_apply [DecidableEq V] (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (dγ dm : G.ProdFun) :
    fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ, m) (dγ, dm) =
      (1 - G.solverJacobian γ m)⁻¹ *ᵥ
        (G.chargeDifferential γ m (G.chargedLfp γ m) dγ +
          G.shareDifferential γ m (G.chargedLfp γ m) dm) := by
  classical
  set Γ := G.chargedLfp γ m with hΓdef
  have hΓ : G.IsNonnegFixedPoint γ m Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hS : DifferentiableAt ℝ (fun q : G.ProdFun × G.ProdFun =>
      G.chargedLfp q.1 q.2) (γ, m) :=
    (ChargedSolveAnalytic.analyticAt_chargedLfp hG hγ hm).differentiableAt
  set T := fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ,
      m) with hTdef
  have hg : HasFDerivAt (fun q : G.ProdFun × G.ProdFun => (q, G.chargedLfp q.1 q.2))
      ((ContinuousLinearMap.id ℝ (G.ProdFun × G.ProdFun)).prod T) (γ, m) :=
    (hasFDerivAt_id _).prodMk hS.hasFDerivAt
  have hkey : ∀ R : V, T (dγ, dm) R
      = G.chargeDifferential γ m Γ dγ R + G.shareDifferential γ m Γ dm R
        + (G.tangentMap γ m Γ *ᵥ T (dγ, dm)) R := by
    intro R
    have hPsi : AnalyticAt ℝ
        (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => G.chargedPhiAtShares q.1.1 q.1.2 q.2 R)
        ((γ, m), Γ) :=
      ChargedSolveAnalytic.analyticAt_chargedPhiAtShares_apply
        (fun _ p => ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p) hm R
    have hcomp : HasFDerivAt
        (fun q : G.ProdFun × G.ProdFun =>
            G.chargedPhiAtShares q.1 q.2 (G.chargedLfp q.1 q.2) R)
        ((fderiv ℝ (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) =>
            G.chargedPhiAtShares q.1.1 q.1.2 q.2 R)
          ((γ, m), Γ)).comp ((ContinuousLinearMap.id ℝ (G.ProdFun × G.ProdFun)).prod T))
          (γ, m) := by
      have h := hPsi.differentiableAt.hasFDerivAt.comp (γ, m) hg
      simpa only [Function.comp_def] using h
    have hev : (fun q : G.ProdFun × G.ProdFun =>
        G.chargedPhiAtShares q.1 q.2 (G.chargedLfp q.1 q.2) R)
        =ᶠ[nhds (γ, m)] fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2 R := by
      filter_upwards
          [ChargedSolveAnalytic.isOpen_setOf_isPositiveCharge_isUnnormalizedShares.mem_nhds
        (show (γ, m) ∈ {q : G.ProdFun × G.ProdFun | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares
            q.2}
          from ⟨hγ, hm⟩)] with q hq
      exact (ChargedLfp.isNonnegFixedPoint_chargedLfp hq.1
          hq.2 hG).2 R
    have hproj : HasFDerivAt (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2 R)
        ((ContinuousLinearMap.proj R : (V → ℝ) →L[ℝ] ℝ).comp T) (γ, m) := by
      have h := (ContinuousLinearMap.proj R :
        (V → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp (γ, m) hS.hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using h
    have hfd : fderiv ℝ (fun q : G.ProdFun × G.ProdFun =>
          G.chargedPhiAtShares q.1 q.2 (G.chargedLfp q.1 q.2) R) (γ, m)
        = fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2 R) (γ, m) :=
      hev.fderiv_eq
    rw [hcomp.fderiv, hproj.fderiv] at hfd
    have hval := congrArg (fun L => L (dγ, dm)) hfd
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.proj_apply] at hval
    rw [fderiv_chargedPhiAtShares_joint hγ hm hΓ.1 R ((dγ, dm), T (dγ, dm))] at hval
    exact hval.symm
  have hJ : G.solverJacobian γ m = G.tangentMap γ m Γ := solverJacobian_eq G γ m
  have hdet : IsUnit (1 - G.tangentMap γ m Γ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (ChargedSolveAnalytic.isUnit_one_sub_tangentMap hγ hm hΓ)
  have hsolve : (1 - G.tangentMap γ m Γ) *ᵥ T (dγ, dm)
      = G.chargeDifferential γ m Γ dγ + G.shareDifferential γ m Γ dm := by
    funext R
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply]
    linarith [hkey R]
  rw [hJ, ← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- **The differential of the solve along a share direction.** With the charge held fixed the charge
differential drops out and the differential of the solve is the single linear solve `(I −
D_{Γ̄})⁻¹·(∂_mΦ(Γ̄)·dm)`. No normalisation is put on `dm`. Here `G` is productive, `γ` a positive
charge and `m` a vector of unnormalised shares. -/
theorem fderiv_chargedLfp_share [DecidableEq V] (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (dm : G.ProdFun) :
    fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ, m) (0, dm) =
      (1 - G.solverJacobian γ m)⁻¹ *ᵥ G.shareDifferential γ m (G.chargedLfp γ m) dm := by
  have hz : G.chargeDifferential γ m (G.chargedLfp γ m) 0 = 0 := by
    funext R
    simp [chargeDifferential_apply]
  rw [fderiv_chargedLfp_apply hG hγ hm 0 dm, hz, zero_add]

/-- **The first-order predictor at any new shares** is the solve at the old vector of unnormalised
shares plus the differential of the solve taken at the share increment. Here `G` is productive and
`γ` a positive charge. -/
theorem shareStepPredictor_eq_add_fderiv [DecidableEq V] (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (m' : G.ProdFun) :
    G.shareStepPredictor γ m m' = G.chargedLfp γ m +
      fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ, m)
        (0, fun R p => m' R p - m R p) := by
  rw [fderiv_chargedLfp_share hG hγ hm]
  funext R
  rw [shareStepPredictor_apply, shareStepDifferential_eq, Pi.add_apply]

/-! ### Monotonicity of the solve -/

end SolveSensitivity

open PricedGrammars.Skeleton in
/-- The first-order predictor is continuous in the new shares at `m`, where it is the from-zero
solve `Γ̄_{γ,m}`. Here `G` is productive, `γ` a positive charge and `m` a vector of unnormalised
shares. -/
theorem InflatedPredictor.continuousAt_shareStepPredictor {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) :
    ContinuousAt (fun m' ↦ G.shareStepPredictor γ m m') m ∧
      G.shareStepPredictor γ m m = G.chargedLfp γ m := by
  have heq : (fun m' => G.shareStepPredictor γ m m') = fun m' =>
      G.chargedLfp γ m + (fderiv ℝ (fun q : G.ProdFun × G.ProdFun =>
          G.chargedLfp q.1 q.2)
        (γ, m)) (0, fun R p => m' R p - m R p) :=
    funext fun m' => SolveSensitivity.shareStepPredictor_eq_add_fderiv hG hγ hm m'
  refine ⟨?_, ?_⟩
  · rw [heq]
    refine continuousAt_const.add ((ContinuousLinearMap.continuous _).continuousAt.comp ?_)
    exact (continuousAt_const.prodMk (continuous_id.sub continuous_const).continuousAt)
  · rw [SolveSensitivity.shareStepPredictor_eq_add_fderiv hG hγ hm m]
    have : (fun R (p : G.Production R) => m R p - m R p) = 0 := by funext R p; simp
    rw [this, Prod.mk_zero_zero, map_zero, add_zero]

/-- **Raising the charge raises the solved charge through every production.** On a productive
skeleton, at positive charges `γ ≤ γ'` and positive unnormalised shares, the solved charge through
every production is no larger at `γ` than at `γ'`. -/
theorem Skeleton.prodChargeFun_le_of_charge_le {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hpr : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsUnnormalizedShares m)
    (hup : ∀ (U : V) (q : G.Production U), γ U q ≤ γ' U q) (T : V) (q : G.Production T) :
        G.prodChargeFun γ
    (G.chargedLfp γ m) T q ≤ G.prodChargeFun γ' (G.chargedLfp γ' m) T q := by
  have hW := SolveSensitivity.chargedLfp_mono_charge hpr hγ hγ' hm hup
  rw [prodChargeFun_apply, prodChargeFun_apply]
  exact add_le_add (hup T q) (Finset.sum_le_sum fun S _ =>
    mul_le_mul_of_nonneg_left (hW S) (Nat.cast_nonneg _))

end PricedGrammars
