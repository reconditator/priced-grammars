/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Deriv
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveBracket
import PricedGrammars.Classical.Convex.HarmonicSum
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.SolveSensitivity

/-!
# Concavity of the solved charge in the charge on a productive skeleton

Fix positive unnormalised shares `m` on a productive skeleton. At every rule `R`, the solved
charge `γ ↦ Γ̄_{γ,m}(R)` (the from-zero solve `Skeleton.chargedLfp`) is a concave,
positively homogeneous function of the charge on the open convex cone of positive charges. It is
differentiable there, its partial derivatives are read through one linear solve
with `I − J` (`J` the solver Jacobian), and the tangent plane at any positive charge bounds the
solved charge at every other positive charge from above.

The route: the charged operator at shares `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` is a weighted
harmonic mean of the production charges `γ_x(p) = γ(p) + Σ_S c_p(S)·x(S)`, which are affine in the
pair `(γ, x)`; so `Φ` is jointly concave, a convex combination of two fixed points is a
subsolution at the same combination of the charges, and a subsolution lies below the solve.

## Main results

* `ChargeConcavity.chargedPhiAtShares_concave_joint` — `Φ` is concave in the charge and the state
  jointly, at positive shares and positive production charges at both ends.
* `ChargeConcavity.concaveOn_chargedLfp` — `γ ↦ Γ̄_{γ,m}(R)` is concave on the positive
  charges (productive skeleton, positive unnormalised shares).
* `ChargeConcavity.fderiv_chargedLfp_charge_apply` — the derivative along a
  charge direction `dγ` is `((I − J)⁻¹·∂_γΦ(Γ̄)·dγ)(R)`.
* `ChargeConcavity.fderiv_chargedLfp_charge_self` — Euler's identity: the derivative
  along `γ` itself is `Γ̄_{γ,m}(R)`.
* `ChargeConcavity.fderiv_chargedLfp_single` — the partial derivative in the charge of a
  production `p` of `T` is `(I − J)⁻¹(R, T)·P(p|T)·Γ̄(T)/Γ̄(p)`, with `P` the chart at `(γ, m)`
  and `Γ̄(p)` the solved charge through `p`.
* `ChargeConcavity.chargedLfp_le_fderiv` — the tangent bound: at positive charges `γ`,
  `γ'`, `Γ̄_{γ',m}(R)` is at most the derivative at `γ` taken along `γ'`.
* `ChargeConcavity.chargedLfp_concave_euler` — concavity, homogeneity of degree one,
  superadditivity, differentiability and Euler's identity in the coordinates of the productions,
  bundled (productive, positive unnormalised shares).
* `ChargeConcavity.chargedLfp_le_adjoint` — the partial derivatives in closed form and
  the tangent bound in production coordinates, bundled.

## Modeling decisions

* **Spaces.** Charges and unnormalised shares are values of `G.ProdFun` with the supremum-norm
  instances; "the derivative in the charge" is the Fréchet derivative of
  `γ' ↦ G.chargedLfp γ' m R` with the shares held fixed. It is read off the joint
  derivative of `(γ, m) ↦ Γ̄_{γ,m}` (`SolveSensitivity.fderiv_chargedLfp_apply`) along
  the embedding `γ' ↦ (γ', m)`.
* **The partial in the charge of a production** `p` of `T` is the derivative applied to the
  indicator `Pi.single T (Pi.single p 1)`; Euler's identity and the tangent bound are written
  through these partials by linearity of the derivative (`ChargeConcavity.sum_mul_apply_single`).
* **The domain.** Concavity is `ConcaveOn` on `{γ | G.IsPositiveCharge γ}`, which asserts the
  convexity of that set too (`ChargeConcavity.convex_setOf_isPositiveCharge`). Homogeneity is
  stated for positive factors, where the rescaled charge stays positive.
* **Shares.** Every statement about the operator or the solve takes positive unnormalised shares;
  share vectors are among them.
* **Joint concavity** of `Φ` needs no productivity.

## Scope

Nothing here treats shares with a zero coordinate. Outside the joint concavity of `Φ`, which asks
only for positive production charges, nothing here treats a non-productive skeleton or a function in
place of the charge with a zero or negative coordinate (the closed face of the cone). No
second-order information, strict concavity or bound on the size of the derivative is given. No
probability row is formed or edited: the objects are charges, unnormalised shares, solved charges,
the chart as the output of the pricing, and their derivatives.

## Tags

concavity, homogeneity, Euler identity, tangent bound, harmonic mean, sensitivity
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace ChargeConcavity

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The production charge `γ_x(p)` is affine in the charge and the state jointly. -/
theorem prodCharge_smul_add_smul (γ γ' : G.ProdFun) (x y : V → ℝ) (a b : ℝ) {R : V}
    (p : G.Production R) :
    G.prodCharge (a • γ + b • γ') (a • x + b • y) p =
      a * G.prodCharge γ x p + b * G.prodCharge γ' y p := by
  have h : ∑ S, (G.mult R p S : ℝ) * (a * x S + b * y S) =
      a * ∑ S, (G.mult R p S : ℝ) * x S + b * ∑ S, (G.mult R p S : ℝ) * y S := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  simp only [prodCharge, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination h

/-- **Joint concavity of the charged operator at shares.** At positive shares, if the production
charges of `(γ, x)` and of `(γ', y)` are positive, then for `0 ≤ a ≤ 1` the operator at the convex
combination of the charges and of the states is at least the convex combination of the operator
values: a weighted harmonic mean of affine functions is concave. -/
theorem chargedPhiAtShares_concave_joint {γ γ' m : G.ProdFun} {x y : V → ℝ}
    (hm : ∀ R p, 0 < m R p)
    (hwx : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ x p)
    (hwy : ∀ (R : V) (p : G.Production R), 0 < G.prodCharge γ' y p) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (R : V) :
    a * G.chargedPhiAtShares γ m x R + (1 - a) * G.chargedPhiAtShares γ' m y R
      ≤ G.chargedPhiAtShares (a • γ + (1 - a) • γ') m (a • x + (1 - a) • y) R := by
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply,
    chargedPhiAtShares_apply]
  simp only [prodCharge_smul_add_smul, div_eq_mul_inv]
  have h := Finset.inv_sum_mul_inv_concave Finset.univ Finset.univ_nonempty (fun p _ => hm R p)
    (fun p _ => hwx R p) (fun p _ => hwy R p) ha0 ha1
  have hn := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (G.n R))
  linarith

/-- The positive charges form a convex set. -/
theorem convex_setOf_isPositiveCharge : Convex ℝ {γ : G.ProdFun | G.IsPositiveCharge γ} :=
  convex_iff_forall_pos.2 fun _ hγ _ hγ' _ _ ha hb _ => hγ.smul_add_smul hγ' ha hb

/-- **The solved charge is concave in the charge.** On a productive skeleton, at positive
unnormalised shares, `γ ↦ Γ̄_{γ,m}(R)` is concave on the positive charges, by a subsolution
comparison at the averaged charge. -/
theorem concaveOn_chargedLfp (hG : G.Productive) {m : G.ProdFun}
    (hm : G.IsUnnormalizedShares m) (R : V) :
    ConcaveOn ℝ {γ : G.ProdFun | G.IsPositiveCharge γ}
      (fun γ => G.chargedLfp γ m R) := by
  classical
  refine ⟨convex_setOf_isPositiveCharge, ?_⟩
  intro γ hγ γ' hγ' a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have hc : G.IsPositiveCharge (a • γ + (1 - a) • γ') :=
    convex_setOf_isPositiveCharge hγ hγ' ha hb hab
  have h1 := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have h2 :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ' hm hG
  have h3 := ChargedLfp.isNonnegFixedPoint_chargedLfp hc hm hG
  have hsub : G.IsSubsolution (a • γ + (1 - a) • γ') m
      (a • G.chargedLfp γ m + (1 - a) • G.chargedLfp γ' m) := by
    refine ⟨fun S => ?_, fun S => ?_⟩
    · have := h1.1 S
      have := h2.1 S
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    · have h := chargedPhiAtShares_concave_joint hm
        (fun R p => G.prodChargeFun_pos_of_nonneg hγ (x := G.chargedLfp γ m)
          h1.1 R p)
        (fun R p => G.prodChargeFun_pos_of_nonneg hγ' (x := G.chargedLfp γ' m)
          h2.1 R p) ha (by linarith) S
      rw [h1.2 S, h2.2 S] at h
      simpa using h
  have := (ChargedSolveBracket.subsolution_bracket hc hm h3 hsub).1 R
  simpa using this


/-- **The solved charge is differentiable in the charge.** On a productive skeleton,
at a positive charge and positive unnormalised shares, `γ' ↦ Γ̄_{γ',m}(R)` has as derivative
the joint derivative of the solve restricted to charge directions, read at `R`. -/
theorem hasFDerivAt_chargedLfp_charge (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) :
    HasFDerivAt (fun γ' : G.ProdFun => G.chargedLfp γ' m R)
      ((ContinuousLinearMap.proj R).comp
        ((fderiv ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ, m)).comp
          (ContinuousLinearMap.inl ℝ G.ProdFun G.ProdFun))) γ := by
  have hS := (ChargedSolveAnalytic.analyticAt_chargedLfp hG hγ
    hm).differentiableAt.hasFDerivAt
  have hg : HasFDerivAt (fun γ' : G.ProdFun => (γ', m))
      (ContinuousLinearMap.inl ℝ G.ProdFun G.ProdFun) γ :=
    hasFDerivAt_prodMk_left γ m
  exact (hasFDerivAt_apply R _).comp γ (hS.comp γ hg)

/-- **The derivative of the solved charge along a charge direction.** The derivative of
`γ' ↦ Γ̄_{γ',m}(R)` at `γ` along `dγ` is `((I − J)⁻¹·∂_γΦ(Γ̄)·dγ)(R)`, with `Γ̄` the solved charges
and `J` the solver Jacobian at `(γ, m)` (productive skeleton, positive charge and unnormalised
shares). -/
theorem fderiv_chargedLfp_charge_apply [DecidableEq V]
    (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R : V) (dγ : G.ProdFun) :
    fderiv ℝ (fun γ' : G.ProdFun => G.chargedLfp γ' m R) γ dγ =
      ((1 - G.solverJacobian γ m)⁻¹ *ᵥ
        G.chargeDifferential γ m (G.chargedLfp γ m) dγ) R := by
  rw [(hasFDerivAt_chargedLfp_charge hG hγ hm R).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.proj_apply]
  rw [SolveSensitivity.fderiv_chargedLfp_apply hG hγ hm]
  have h0 : G.shareDifferential γ m (G.chargedLfp γ m) 0 = 0 := by
    funext S
    simp [shareDifferential_apply]
  rw [h0, add_zero]

/-- **Euler's identity.** The derivative of `γ' ↦ Γ̄_{γ',m}(R)` at a positive charge `γ`, taken
along `γ` itself, is `Γ̄_{γ,m}(R)` (productive, positive unnormalised shares), by
homogeneity of degree one. -/
theorem fderiv_chargedLfp_charge_self (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (R : V) :
    fderiv ℝ (fun γ' : G.ProdFun => G.chargedLfp γ' m R) γ γ =
      G.chargedLfp γ m R := by
  set f := fun γ' : G.ProdFun => G.chargedLfp γ' m R with hfdef
  have hf := (hasFDerivAt_chargedLfp_charge hG hγ hm R).differentiableAt.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => t • γ) γ 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const γ
  have h1 : HasDerivAt (fun t : ℝ => f (t • γ)) (fderiv ℝ f γ γ) 1 :=
    hf.comp_hasDerivAt_of_eq (1 : ℝ) hl (by simp)
  have h2 : HasDerivAt (fun t : ℝ => f (t • γ)) (f γ) 1 := by
    have h3 : HasDerivAt (fun t : ℝ => t * f γ) (f γ) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (f γ)
    apply h3.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    simp only [hfdef, ChargeRescale.chargedLfp_smul G γ m ht.le, Pi.smul_apply,
      smul_eq_mul]
  exact h1.unique h2

/-- A continuous linear functional on production functions is the sum, over the productions, of
the coordinates times its values at the indicators of the productions. -/
theorem sum_mul_apply_single [DecidableEq V] [∀ T, DecidableEq (G.Production T)]
    (L : G.ProdFun →L[ℝ] ℝ) (γ : G.ProdFun) :
    ∑ T, ∑ p : G.Production T, γ T p * L (Pi.single T (Pi.single p 1)) = L γ := by
  have hγ : γ = ∑ T, ∑ p : G.Production T,
      γ T p • (Pi.single T (Pi.single p (1 : ℝ)) : G.ProdFun) := by
    ext T' p'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single T' (fun T _ hT => by simp [Pi.single_eq_of_ne' hT]) (by simp)]
    simp [Pi.single_apply]
  conv_rhs => rw [hγ]
  simp [map_sum, map_smul]

/-- **The partial derivative in the charge of one production.** For a production `p` of `T`, the
derivative of `γ' ↦ Γ̄_{γ',m}(R)` along the indicator of `p` is
`(I − J)⁻¹(R, T)·P(p|T)·Γ̄(T)/Γ̄(p)`, with `J` the solver Jacobian, `P` the chart and `Γ̄` the
solved charges at `(γ, m)`, and `Γ̄(p)` the solved charge through `p` (productive skeleton, positive
charge and unnormalised shares). -/
theorem fderiv_chargedLfp_single [DecidableEq V] [∀ T, DecidableEq (G.Production T)]
    (hG : G.Productive) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (R T : V) (p : G.Production T) :
    fderiv ℝ (fun γ' : G.ProdFun => G.chargedLfp γ' m R) γ
        (Pi.single T (Pi.single p 1)) =
      (1 - G.solverJacobian γ m)⁻¹ R T * G.chart γ m T p *
        (G.chargedLfp γ m T /
          G.prodChargeFun γ (G.chargedLfp γ m) T p) := by
  rw [fderiv_chargedLfp_charge_apply hG hγ hm]
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hcd : G.chargeDifferential γ m (G.chargedLfp γ m) (Pi.single T (Pi.single p 1)) =
      Pi.single T (G.chargePartial γ m (G.chargedLfp γ m) p) := by
    funext S
    by_cases hS : S = T
    · subst hS
      simp [chargeDifferential_apply, Pi.single_apply]
    · simp [chargeDifferential_apply, hS]
  rw [hcd]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single T (fun S _ hS => by simp [hS]) (by simp), Pi.single_eq_same,
    chargePartial_of_isNonnegFixedPoint _ hfix, chart_eq, pricingOutput_apply]
  rw [show G.prodChargeFun γ (G.chargedLfp γ m) T p =
    G.prodCharge γ (G.chargedLfp γ m) p from rfl]
  ring

/-- **The tangent bound.** At positive charges `γ` and `γ'` (productive, positive
unnormalised shares), `Γ̄_{γ',m}(R)` is at most the derivative at `γ` taken along `γ'`: the
tangent inequality of a concave function, with Euler's identity cancelling the value at `γ`. -/
theorem chargedLfp_le_fderiv (hG : G.Productive) {γ γ' m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hγ' : G.IsPositiveCharge γ') (hm : G.IsUnnormalizedShares m)
    (R : V) :
    G.chargedLfp γ' m R ≤
      fderiv ℝ (fun γ'' : G.ProdFun => G.chargedLfp γ'' m R) γ γ' := by
  set f := fun γ'' : G.ProdFun => G.chargedLfp γ'' m R with hfdef
  have hf := (hasFDerivAt_chargedLfp_charge hG hγ hm R).differentiableAt.hasFDerivAt
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (f ∘ AffineMap.lineMap γ γ') := by
    refine ((concaveOn_chargedLfp hG hm R).comp_affineMap
      (AffineMap.lineMap γ γ')).subset ?_ (convex_Icc (0 : ℝ) 1)
    intro t ht
    exact convex_setOf_isPositiveCharge.lineMap_mem hγ hγ' ht
  have hd : HasDerivAt (f ∘ AffineMap.lineMap γ γ') (fderiv ℝ f γ (γ' - γ)) (0 : ℝ) :=
    hf.comp_hasDerivAt_of_eq (0 : ℝ) AffineMap.hasDerivAt_lineMap
      (AffineMap.lineMap_apply_zero γ γ').symm
  have h := hconc.slope_le_of_hasDerivAt (by simp) (by simp) zero_lt_one hd
  rw [slope_def_field] at h
  simp only [Function.comp_apply, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero,
    sub_zero, div_one, map_sub] at h
  rw [fderiv_chargedLfp_charge_self hG hγ hm R] at h
  linarith


/-- **Concavity and homogeneity of the solved charge in the charge, bundled.** On a productive
skeleton, at positive unnormalised shares, at every rule `R`: `γ ↦ Γ̄_{γ,m}(R)` is
concave on the positive charges, homogeneous of degree one under positive factors, superadditive,
differentiable at every positive charge, and satisfies Euler's identity
`Σ_p γ(p)·∂_{γ(p)}Γ̄_{γ,m}(R) = Γ̄_{γ,m}(R)`.

Kept, though the proof does not read it: that `γ` is a positive charge, in the homogeneity. The
statement is about one function, the solved charge on the cone of positive charges, on which it is
concave and has a derivative; the identity itself holds for every real function on the productions.
-/
theorem chargedLfp_concave_euler {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) [∀ T, DecidableEq (G.Production T)] (hG : G.Productive)
    (m : G.ProdFun) (hm : G.IsUnnormalizedShares m) (R : V) :
    ConcaveOn ℝ {γ : G.ProdFun | G.IsPositiveCharge γ} (fun γ => G.chargedLfp γ m R) ∧
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ → ∀ a : ℝ, 0 < a →
      G.chargedLfp (a • γ) m R = a * G.chargedLfp γ m R) ∧
    (∀ γ γ' : G.ProdFun, G.IsPositiveCharge γ → G.IsPositiveCharge γ' →
      G.chargedLfp γ m R + G.chargedLfp γ' m R ≤
        G.chargedLfp (γ + γ') m R) ∧
    ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      DifferentiableAt ℝ (fun γ' : G.ProdFun => G.chargedLfp γ' m R) γ ∧
      ∑ T, ∑ p : G.Production T, γ T p *
          fderiv ℝ (fun γ' : G.ProdFun => G.chargedLfp γ' m R) γ
            (Pi.single T (Pi.single p 1)) =
        G.chargedLfp γ m R := by
  have hconc := concaveOn_chargedLfp hG hm R
  refine ⟨hconc, fun γ _ a ha => ?_, fun γ γ' hγ hγ' => ?_, fun γ hγ =>
    ⟨(hasFDerivAt_chargedLfp_charge hG hγ hm R).differentiableAt, ?_⟩⟩
  · rw [ChargeRescale.chargedLfp_smul G γ m ha.le]
    rfl
  · have hmid := hconc.2 hγ hγ' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hs := congrFun (ChargeRescale.chargedLfp_smul G
      ((1 / 2 : ℝ) • γ + (1 / 2 : ℝ) • γ') m (a := 2) (by norm_num)) R
    have heq : (2 : ℝ) • ((1 / 2 : ℝ) • γ + (1 / 2 : ℝ) • γ') = γ + γ' := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    rw [heq] at hs
    simp only [Pi.smul_apply, smul_eq_mul] at hs hmid
    linarith
  · rw [sum_mul_apply_single, fderiv_chargedLfp_charge_self hG hγ hm R]

/-- **The partial derivatives in the charge, and the tangent bound, bundled.** On a productive
skeleton, at positive unnormalised shares and a positive charge `γ`: the partial derivative in the
charge of a production `p` of `T` is `(I − J)⁻¹(R, T)·P(p|T)·Γ̄(T)/Γ̄(p)`, with `J` the solver
Jacobian, `P` the chart and `Γ̄` the solved charges at `(γ, m)`, and `Γ̄(p)` the solved charge
through `p`; and at every positive charge `γ'`, `Γ̄_{γ',m}(R) ≤ Σ_p γ'(p)·∂_{γ(p)}Γ̄_{γ,m}(R)`. -/
theorem chargedLfp_le_adjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) [∀ T, DecidableEq (G.Production T)] (hG : G.Productive)
    (m : G.ProdFun) (hm : G.IsUnnormalizedShares m) (γ : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) :
    let Γ := G.chargedLfp γ m
    (∀ (R T : V) (p : G.Production T),
      fderiv ℝ (fun γ' : G.ProdFun => G.chargedLfp γ' m R) γ
          (Pi.single T (Pi.single p 1)) =
        (1 - G.solverJacobian γ m)⁻¹ R T * G.chart γ m T p *
          (Γ T / G.prodChargeFun γ Γ T p)) ∧
    ∀ γ' : G.ProdFun, G.IsPositiveCharge γ' → ∀ R : V,
      G.chargedLfp γ' m R ≤
        ∑ T, ∑ p : G.Production T, γ' T p *
          fderiv ℝ (fun γ'' : G.ProdFun => G.chargedLfp γ'' m R) γ
            (Pi.single T (Pi.single p 1)) := by
  intro Γ
  refine ⟨fun R T p => fderiv_chargedLfp_single hG hγ hm R T p,
    fun γ' hγ' R => ?_⟩
  rw [sum_mul_apply_single]
  exact chargedLfp_le_fderiv hG hγ hγ' hm R

end ChargeConcavity

end PricedGrammars
