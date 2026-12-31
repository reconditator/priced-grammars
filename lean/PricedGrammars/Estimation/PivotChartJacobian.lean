/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.WitnessPivotCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.PivotJacobianFactors
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.ShareIdentifiability
import PricedGrammars.Solver.SolveSensitivity
import PricedGrammars.Solver.SolverJacobianPricingOutput

/-!
# The Jacobian determinant of the chart in pivot coordinates

Fix a positive charge `γ` on a productive skeleton, and a choice of pivots `piv`
(`Skeleton.PivotChoice`). In pivot coordinates the chart `χ_γ` (share vectors to the pricing output)
is a map of the coordinate space to itself (`Skeleton.pivotChartMap`). This module computes its
derivative at a share vector `m` and the determinant of that derivative:
`det Dχ_γ = Π_R Π_{p ∈ out(R)} Γ̄(R)/Γ̄(p) · det(I − M) / det(I − J)`, with `Γ̄` the solved charges,
`Γ̄(p)` the solved charges through the productions, `M` the mean matrix of the pricing output and
`J` the solver Jacobian. The right side does not mention the pivots, so the determinant is the same
at every choice of pivots, and it is positive.

## Main definitions

* `Skeleton.pivotCoordIdxEquivSigma` — a pivot coordinate is a rule with one of its non-pivot
  productions.
* `Skeleton.pivotChartJacobian` — the Jacobian matrix `D + E·(I − J)⁻¹·S` of the chart in pivot
  coordinates.

## Main results

* `Skeleton.fderiv_pivotChartMap_apply` — the derivative of the chart in pivot coordinates at a
  share vector is `Skeleton.pivotChartJacobian`.
* `Skeleton.det_pivotChartJacobian`, `Skeleton.pivotChartJacDet_eq` — the closed form of its
  determinant, at every choice of pivots.
* `Skeleton.pivotChartJacDet_pos` — the determinant is positive.
* `Skeleton.pivotChartJacDet_eq_pivotChartJacDet` — it does not depend on the choice of pivots.
* `Skeleton.abs_witnessChartJacDet` — the closed form of `|det Dχ_γ|` in witness-pivot
  coordinates.
* `Skeleton.hasDerivAt_chargedLfp_add_smul`, `Skeleton.hasDerivAt_chart_add_smul` — the
  derivatives of the solved charges and of the pricing output along a line of shares.

The derivative and determinant results hold on a productive skeleton, at a charge
positive on every production and a share vector (positive shares summing to `n_R` at every
rule), at every choice of pivots; `Skeleton.hasDerivAt_chargedLfp_add_smul` needs only
positive shares.

## Modeling decisions

* The derivative is the Fréchet derivative `fderiv` of `Skeleton.pivotChartMap`; the chart is
  differentiable there because it is analytic in the shares at positive shares
  (`ChargedSolveAnalytic.analyticOnNhd_chart_charge`). Directions are read along lines
  `θ + t·w` in the coordinates, which the shares of coordinates map to lines `m + t·δ`.
* The Jacobian matrix splits as a diagonal part `D`, entry `Γ̄(R)/Γ̄(p)`, plus a correction that
  passes through the solved charges of the rules, `E·(I − J)⁻¹·S`; the determinant follows from
  the matrix determinant lemma and the identity `I − J + S·D⁻¹·E = diag(Γ̄(R)/Γ̄(π_R))·(I − M)`.

## Scope

The closed form is proved at a share vector only (strictly positive shares); the boundary of the
share simplex is not covered. The expected uses and the composite are in
`PricedGrammars.Estimation.PivotUsesJacobian`.

## Tags

pivot coordinates, Jacobian determinant, chart, matrix determinant lemma
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

section Reindex

variable (piv : G.PivotChoice)

/-- **The pivot coordinates by rule**: a coordinate is a rule together with a production of it
that is not its pivot. -/
def pivotCoordIdxEquivSigma :
    G.PivotCoordIdx piv ≃ Σ R : V, {q : G.Production R // ¬ G.IsPivotOf piv q} where
  toFun b := ⟨b.1.1, b.1.2, b.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
/-- A sum over the pivot coordinates is a sum over the rules of the sums over their non-pivot
productions. -/
theorem sum_pivotCoordIdx (f : G.PivotCoordIdx piv → ℝ) :
    ∑ b, f b = ∑ R, ∑ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, f ⟨⟨R, q.1⟩, q.2⟩ := by
  exact (Fintype.sum_equiv (G.pivotCoordIdxEquivSigma piv) f
    (fun x => f ⟨⟨x.1, x.2.1⟩, x.2.2⟩) fun _ => rfl).trans (Fintype.sum_sigma _)

open Classical in
/-- A product over the pivot coordinates is a product over the rules of the products over their
non-pivot productions. -/
theorem prod_pivotCoordIdx (f : G.PivotCoordIdx piv → ℝ) :
    ∏ b, f b = ∏ R, ∏ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, f ⟨⟨R, q.1⟩, q.2⟩ := by
  exact (Fintype.prod_equiv (G.pivotCoordIdxEquivSigma piv) f
    (fun x => f ⟨⟨x.1, x.2.1⟩, x.2.2⟩) fun _ => rfl).trans (Fintype.prod_sigma _)

open Classical in
/-- The product over the non-pivot productions times the pivot value is the full product. -/
theorem prod_not_isPivotOf_mul {R : V} {p : G.Production R} (hp : G.IsPivotOf piv p)
    (f : G.Production R → ℝ) :
    (∏ q : {q : G.Production R // ¬ G.IsPivotOf piv q}, f q.1) * f p = ∏ q, f q := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p)]
  congr 1
  refine (Finset.prod_subtype _ (fun q => ?_) f).symm
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, IsPivotOf] at hp ⊢
  rw [hp]

/-- **The shares of pivot coordinates are affine** in the coordinates. -/
theorem pivotCoordShares_add_smul (θ w : G.PivotCoordIdx piv → ℝ) (t : ℝ) :
    G.pivotCoordShares piv (θ + t • w) =
      G.pivotCoordShares piv θ + t • (G.pivotCoordShares piv w - G.pivotCoordShares piv 0) := by
  have e : ∀ a, (θ + t • w) a = θ a + t * w a := fun a => rfl
  have e0 : ∀ a, (0 : G.PivotCoordIdx piv → ℝ) a = 0 := fun a => rfl
  funext R p
  by_cases h : G.IsPivotOf piv p
  · simp only [pivotCoordShares, dif_pos h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    classical
    rw [Finset.sum_congr rfl fun q _ => e ⟨⟨R, q.1⟩, q.2⟩,
      Finset.sum_congr rfl fun (q : {q : G.Production R // ¬ G.IsPivotOf piv q}) _ =>
        e0 ⟨⟨R, q.1⟩, q.2⟩, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const_zero]
    ring
  · simp only [pivotCoordShares, dif_neg h, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    rw [e ⟨⟨R, p⟩, h⟩, e0 ⟨⟨R, p⟩, h⟩]
    ring

/-- The shares of pivot coordinates depend differentiably on the coordinates. -/
theorem differentiable_pivotCoordShares : Differentiable ℝ (G.pivotCoordShares piv) := by
  rw [differentiable_pi]
  intro R
  rw [differentiable_pi]
  intro p
  by_cases h : G.IsPivotOf piv p
  · simp only [pivotCoordShares, dif_pos h]
    fun_prop
  · simp only [pivotCoordShares, dif_neg h]
    fun_prop

/-- The pivot coordinates of rows depend differentiably on the rows. -/
theorem differentiable_pivotCoords : Differentiable ℝ (G.pivotCoords piv) := by
  rw [differentiable_pi]
  intro a
  change Differentiable ℝ ((fun f : G.Production a.1.1 → ℝ => f a.1.2) ∘ fun x : G.ProdFun =>
    x a.1.1)
  exact (differentiable_apply a.1.2).comp (differentiable_apply a.1.1)

end Reindex

section Chart

variable [DecidableEq V] (piv : G.PivotChoice)

/-- **The Jacobian matrix of the chart in pivot coordinates** at a charge `γ` and shares `m`:
`D + E·(I − J)⁻¹·S`, with `Γ̄` the from-zero solve, `J` the solver Jacobian, `D` diagonal with
entry `Γ̄(R)/Γ̄(p)` at the coordinate of `p ∈ out(R)`, `E(p, T) = P(p|R)·([R = T]/Γ̄(R) −
c_p(T)/Γ̄(p))` and `S(T, q) = −[q ∈ out(T)]·Γ̄(T)²·(1/Γ̄(q) − 1/Γ̄(π_T))` (`π_T` the pivot of `T`).
JUNK VALUES: a quotient by `Γ̄(R) = 0` or `Γ̄(p) = 0` is `0`, and `(I − J)⁻¹` is `0` where `I − J`
is singular. -/
noncomputable def pivotChartJacobian (γ m : G.ProdFun) :
    Matrix (G.PivotCoordIdx piv) (G.PivotCoordIdx piv) ℝ :=
  Matrix.diagonal (fun a => G.chargedLfp γ m a.1.1 /
      G.prodChargeFun γ (G.chargedLfp γ m) a.1.1 a.1.2) +
    Matrix.of (fun (a : G.PivotCoordIdx piv) (T : V) => G.chart γ m a.1.1 a.1.2 *
        ((if a.1.1 = T then (G.chargedLfp γ m a.1.1)⁻¹ else 0) -
          (G.mult a.1.1 a.1.2 T : ℝ) /
            G.prodChargeFun γ (G.chargedLfp γ m) a.1.1 a.1.2)) *
      (1 - G.solverJacobian γ m)⁻¹ *
      Matrix.of (fun (T : V) (b : G.PivotCoordIdx piv) =>
        if b.1.1 = T then -(G.chargedLfp γ m b.1.1 ^ 2 *
          ((G.prodChargeFun γ (G.chargedLfp γ m) b.1.1 b.1.2)⁻¹ -
            (G.prodChargeFun γ (G.chargedLfp γ m) b.1.1
              (piv b.1.1))⁻¹)) else 0)

/-- **The derivative of the solve along a line of shares** `t ↦ m + t·δ` at `t = 0`: `(I −
J)⁻¹·∂_mΦ(Γ̄)·δ`. Here `G` is productive, `γ` a positive charge and `m` a vector of unnormalised
shares. -/
theorem hasDerivAt_chargedLfp_add_smul (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (δ : G.ProdFun) :
    HasDerivAt (fun t : ℝ => G.chargedLfp γ (m + t • δ))
      ((1 - G.solverJacobian γ m)⁻¹ *ᵥ
        G.shareDifferential γ m (G.chargedLfp γ m) δ) 0 := by
  have hl : HasDerivAt (fun t : ℝ => ((γ, m + t • δ) : G.ProdFun × G.ProdFun))
      ((0 : G.ProdFun), δ) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add m
  have hS := (ChargedSolveAnalytic.analyticAt_chargedLfp hG hγ
    hm).differentiableAt.hasFDerivAt
  have h := hS.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [SolveSensitivity.fderiv_chargedLfp_share hG hγ hm] at h
  exact h

/-- **The derivative of the pricing output along a line of shares** `t ↦ m + t·δ` at `t = 0`, at a
share vector: with `dΓ = (I − J)⁻¹·∂_mΦ(Γ̄)·δ` the derivative of the solved charges,
`δ_p·Γ̄(R)/(n_R·Γ̄(p)) + P(p|R)·(dΓ(R)/Γ̄(R) − Σ_S c_p(S)·dΓ(S)/Γ̄(p))`. Here `G` is productive and
`γ` a positive charge. -/
theorem hasDerivAt_chart_add_smul (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (δ : G.ProdFun) (R : V)
    (p : G.Production R) :
    HasDerivAt (fun t : ℝ => G.chart γ (m + t • δ) R p)
      (δ R p * G.chargedLfp γ m R /
          (G.n R * G.prodChargeFun γ (G.chargedLfp γ m) R p) +
        G.chart γ m R p * (((1 - G.solverJacobian γ m)⁻¹ *ᵥ
            G.shareDifferential γ m (G.chargedLfp γ m) δ) R /
              G.chargedLfp γ m R -
          (∑ S, (G.mult R p S : ℝ) * ((1 - G.solverJacobian γ m)⁻¹ *ᵥ
            G.shareDifferential γ m (G.chargedLfp γ m) δ) S) /
              G.prodChargeFun γ (G.chargedLfp γ m) R p)) 0 := by
  set dΓ := (1 - G.solverJacobian γ m)⁻¹ *ᵥ
    G.shareDifferential γ m (G.chargedLfp γ m) δ with hdΓ
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp
    hγ hm.1 hG
  have hΓ := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare hfix
  have hp := G.prodChargeFun_pos_of_nonneg hγ (fun S => (hΓ S).le) R p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have hsl := G.hasDerivAt_chargedLfp_add_smul hG hγ hm.1 δ
  have hs : ∀ S, HasDerivAt (fun t : ℝ => G.chargedLfp γ (m + t • δ) S) (dΓ S) 0 :=
    fun S => hasDerivAt_pi.1 hsl S
  have hml : HasDerivAt (fun t : ℝ => (m + t • δ) R p) (δ R p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ R p)).const_add (m R p)
  have hden : HasDerivAt (fun t : ℝ => (G.n R : ℝ) * (γ R p + ∑ S, (G.mult R p S : ℝ) *
      G.chargedLfp γ (m + t • δ) S)) ((G.n R : ℝ) * ∑ S, (G.mult R p S : ℝ) * dΓ S)
      0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun S _ => (hs S).const_mul (G.mult R p S : ℝ)
    simpa using (this.const_add (γ R p)).const_mul (G.n R : ℝ)
  have h0 : ∀ S, G.chargedLfp γ (m + (0 : ℝ) • δ) S = G.chargedLfp γ m S :=
    fun S => by rw [zero_smul, add_zero]
  have hne : (G.n R : ℝ) * (γ R p + ∑ S, (G.mult R p S : ℝ) *
      G.chargedLfp γ (m + (0 : ℝ) • δ) S) ≠ 0 := by
    simp only [h0]
    exact (mul_pos hn hp).ne'
  have h := (hml.mul (hs R)).div hden hne
  have hfun : (fun t : ℝ => G.chart γ (m + t • δ) R p) = fun t : ℝ =>
      (m + t • δ) R p * G.chargedLfp γ (m + t • δ) R /
        ((G.n R : ℝ) * (γ R p + ∑ S, (G.mult R p S : ℝ) *
          G.chargedLfp γ (m + t • δ) S)) := by
    funext t
    rw [chart_eq, pricingOutput_apply]
    rfl
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, add_zero]
  have hp' : G.prodChargeFun γ (G.chargedLfp γ m) R p =
      γ R p + ∑ S, (G.mult R p S : ℝ) * G.chargedLfp γ m S := rfl
  rw [chart_eq, pricingOutput_apply]
  change _ = _ + _ * _ / (_ * G.prodChargeFun γ (G.chargedLfp γ m) R p) * _
  rw [← hp']
  have hΓR := (hΓ R).ne'
  field_simp
  ring

omit [DecidableEq V] in
/-- The chart in pivot coordinates is differentiable at the coordinates of a share vector, on a
productive skeleton at a positive charge. -/
theorem differentiableAt_pivotChartMap (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    DifferentiableAt ℝ (G.pivotChartMap piv γ) (G.pivotShareCoords piv m) := by
  have hc : DifferentiableAt ℝ (G.chart γ)
      (G.pivotCoordShares piv (G.pivotShareCoords piv m)) := by
    rw [G.pivotCoordShares_pivotShareCoords piv hm.2]
    exact (ChargedSolveAnalytic.analyticOnNhd_chart_charge hG hγ m hm.1).differentiableAt
  exact (G.differentiable_pivotCoords piv _).comp _
    (hc.comp _ (G.differentiable_pivotCoordShares piv _))

/-- **The derivative of the chart in pivot coordinates** at a share vector is the matrix
`Skeleton.pivotChartJacobian`. Here `G` is productive and `γ` a positive charge. -/
theorem fderiv_pivotChartMap_apply (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (w : G.PivotCoordIdx piv → ℝ) :
    fderiv ℝ (G.pivotChartMap piv γ) (G.pivotShareCoords piv m) w =
      G.pivotChartJacobian piv γ m *ᵥ w := by
  set θ0 := G.pivotShareCoords piv m with hθ0
  have hcs0 : G.pivotCoordShares piv θ0 = m := G.pivotCoordShares_pivotShareCoords piv hm.2
  have hdiff : DifferentiableAt ℝ (G.pivotChartMap piv γ) θ0 :=
    G.differentiableAt_pivotChartMap piv hG hγ hm
  set δ := G.pivotCoordShares piv w - G.pivotCoordShares piv 0 with hδ
  funext a
  have hl : HasDerivAt (fun t : ℝ => θ0 + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ0
  have hline := hasDerivAt_pi.1 (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)) a
  have hfun : (fun t : ℝ => (G.pivotChartMap piv γ ∘ fun t => θ0 + t • w) t a) =
      fun t => G.chart γ (m + t • δ) a.1.1 a.1.2 := by
    funext t
    simp only [Function.comp_apply, pivotChartMap, pivotCoords]
    rw [pivotCoordShares_add_smul, hcs0]
  rw [hfun] at hline
  rw [hline.unique (G.hasDerivAt_chart_add_smul hG hγ hm δ a.1.1 a.1.2)]
  classical
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp
    hγ hm.1 hG
  have hΓ := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare hfix
  have hΓp : ∀ R (p : G.Production R),
      0 < G.prodChargeFun γ (G.chargedLfp γ m) R p :=
    fun R p => G.prodChargeFun_pos_of_nonneg hγ (fun S => (hΓ S).le) R p
  have hnR : ∀ R, (G.n R : ℝ) ≠ 0 := fun R => Nat.cast_ne_zero.2 (G.n_ne_zero R)
  have hpc : ∀ R (p : G.Production R), G.prodCharge γ (G.chargedLfp γ m) p =
      G.prodChargeFun γ (G.chargedLfp γ m) R p := fun _ _ => rfl
  have hδoff : ∀ (T : V) (q : G.Production T) (h : ¬ G.IsPivotOf piv q),
      δ T q = G.n T * w ⟨⟨T, q⟩, h⟩ := by
    intro T q h
    simp only [hδ, Pi.sub_apply, pivotCoordShares, dif_neg h]
    rw [show (0 : G.PivotCoordIdx piv → ℝ) ⟨⟨T, q⟩, h⟩ = 0 from rfl, mul_zero, sub_zero]
  have hδpiv : ∀ T : V, δ T (piv T) =
      -(G.n T * ∑ q : {q : G.Production T // ¬ G.IsPivotOf piv q}, w ⟨⟨T, q.1⟩, q.2⟩) := by
    intro T
    have hpv : G.IsPivotOf piv (piv T) := rfl
    simp only [hδ, Pi.sub_apply, pivotCoordShares, dif_pos hpv]
    rw [Finset.sum_congr rfl fun (q : {q : G.Production T // ¬ G.IsPivotOf piv q}) _ =>
      (show (0 : G.PivotCoordIdx piv → ℝ) ⟨⟨T, q.1⟩, q.2⟩ = 0 from rfl), Finset.sum_const_zero]
    ring
  have hS : (Matrix.of (fun (T : V) (b : G.PivotCoordIdx piv) =>
        if b.1.1 = T then -(G.chargedLfp γ m b.1.1 ^ 2 *
          ((G.prodChargeFun γ (G.chargedLfp γ m) b.1.1 b.1.2)⁻¹ -
            (G.prodChargeFun γ (G.chargedLfp γ m) b.1.1
              (piv b.1.1))⁻¹)) else 0)) *ᵥ w =
      G.shareDifferential γ m (G.chargedLfp γ m) δ := by
    funext T
    have hpv : G.IsPivotOf piv (piv T) := rfl
    have hsplit : ∀ f : G.Production T → ℝ, ∑ q, f q =
        ∑ q : {q : G.Production T // ¬ G.IsPivotOf piv q}, f q.1 + f (piv T) := by
      intro f
      rw [G.sum_not_isPivotOf piv hpv f]
      ring
    rw [shareDifferential_apply, hsplit, hδpiv T]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [G.sum_pivotCoordIdx piv]
    rw [Finset.sum_eq_single T]
    · rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [if_pos rfl, hδoff T q.1 q.2, G.sharePartial_of_isNonnegFixedPoint hfix,
        G.sharePartial_of_isNonnegFixedPoint hfix, hpc, hpc]
      have h1 := (hΓp T q.1).ne'
      have h2 := (hΓp T (piv T)).ne'
      have h3 := hnR T
      change -(G.chargedLfp γ m T ^ 2 *
          ((G.prodChargeFun γ (G.chargedLfp γ m) T q.1)⁻¹ -
            (G.prodChargeFun γ (G.chargedLfp γ m) T (piv T))⁻¹)) * _ = _
      field_simp
      ring
    · intro R _ hR
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg hR, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ T) h
  rw [pivotChartJacobian, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS,
    Pi.add_apply, Matrix.mulVec_diagonal]
  set dΓ := (1 - G.solverJacobian γ m)⁻¹ *ᵥ
    G.shareDifferential γ m (G.chargedLfp γ m) δ with hdΓ
  have hsum : ∑ T, G.chart γ m a.1.1 a.1.2 *
      ((if a.1.1 = T then (G.chargedLfp γ m a.1.1)⁻¹ else 0) -
        (G.mult a.1.1 a.1.2 T : ℝ) /
          G.prodChargeFun γ (G.chargedLfp γ m) a.1.1 a.1.2) * dΓ T =
      G.chart γ m a.1.1 a.1.2 * (dΓ a.1.1 / G.chargedLfp γ m a.1.1 -
        (∑ S, (G.mult a.1.1 a.1.2 S : ℝ) * dΓ S) /
          G.prodChargeFun γ (G.chargedLfp γ m) a.1.1 a.1.2) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_div, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun S _ => ?_
      ring
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hsum ⊢
  rw [hsum, hδoff a.1.1 a.1.2 a.2]
  have h1 := (hΓp a.1.1 a.1.2).ne'
  have h2 := hnR a.1.1
  field_simp
  rw [show w ⟨⟨a.1.1, a.1.2⟩, a.2⟩ = w a from rfl]
  ring

/-- **The determinant of the chart's Jacobian matrix in pivot coordinates**: at a share vector,
`det(D + E·(I − J)⁻¹·S) = Π_R Π_{p ∈ out(R)} Γ̄(R)/Γ̄(p) · det(I − M) / det(I − J)`, with `M` the
mean matrix of the pricing output. Here `G` is productive and `γ` a positive charge. -/
theorem det_pivotChartJacobian (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    (G.pivotChartJacobian piv γ m).det =
      (∏ R, ∏ p : G.Production R, G.chargedLfp γ m R /
          G.prodChargeFun γ (G.chargedLfp γ m) R p) *
        (1 - G.meanMatrix (G.chart γ m)).det / (1 - G.solverJacobian γ m).det := by
  classical
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp
    hγ hm.1 hG
  have hΓ := chargedLfp_pos_of_fixedPoint hγ hm.isClosedShare hfix
  have hΓp : ∀ R (p : G.Production R),
      0 < G.prodChargeFun γ (G.chargedLfp γ m) R p :=
    fun R p => G.prodChargeFun_pos_of_nonneg hγ (fun S => (hΓ S).le) R p
  set Γ := G.chargedLfp γ m with hΓdef
  set Γp := G.prodChargeFun γ Γ with hΓpdef
  set P := G.chart γ m with hPdef
  set d : G.PivotCoordIdx piv → ℝ := fun a => Γ a.1.1 / Γp a.1.1 a.1.2 with hd
  set E : Matrix (G.PivotCoordIdx piv) V ℝ := Matrix.of (fun (a : G.PivotCoordIdx piv) (T : V) =>
    P a.1.1 a.1.2 * ((if a.1.1 = T then (Γ a.1.1)⁻¹ else 0) -
      (G.mult a.1.1 a.1.2 T : ℝ) / Γp a.1.1 a.1.2)) with hE
  set S : Matrix V (G.PivotCoordIdx piv) ℝ := Matrix.of (fun (T : V) (b : G.PivotCoordIdx piv) =>
    if b.1.1 = T then -(Γ b.1.1 ^ 2 * ((Γp b.1.1 b.1.2)⁻¹ -
      (Γp b.1.1 (piv b.1.1))⁻¹)) else 0) with hS
  set X := (1 - G.solverJacobian γ m)⁻¹ with hX
  have hJ : IsUnit (1 - G.solverJacobian γ m).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (ChargedSolveAnalytic.isUnit_one_sub_tangentMap hγ hm.1
      hfix)
  have hdpos : ∀ a, d a ≠ 0 := fun a => (div_pos (hΓ _) (hΓp _ _)).ne'
  have hDdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun a _ => hdpos a).isUnit
  have hDinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun a => (d a)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hdpos a)
  set r : V → ℝ := fun R => Γ R / Γp R (piv R) with hr
  have key : S * Matrix.diagonal (fun a => (d a)⁻¹) * E =
      Matrix.diagonal r * (1 - G.meanMatrix P) - (1 - G.solverJacobian γ m) := by
    ext R' T
    have hpv : G.IsPivotOf piv (piv R') := rfl
    set F : G.Production R' → ℝ := fun q => -(Γ R' ^ 2 * ((Γp R' q)⁻¹ -
      (Γp R' (piv R'))⁻¹)) * (Γ R' / Γp R' q)⁻¹ *
        (P R' q * ((if R' = T then (Γ R')⁻¹ else 0) - (G.mult R' q T : ℝ) / Γp R' q)) with hF
    have hlhs : (S * Matrix.diagonal (fun a => (d a)⁻¹) * E) R' T = ∑ q, F q := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, hS, hE, hd, Matrix.of_apply]
      rw [G.sum_pivotCoordIdx piv]
      dsimp only
      rw [Finset.sum_eq_single R']
      · have hFπ : F (piv R') = 0 := by simp [hF]
        rw [show ∑ q, F q = ∑ q, F q - F (piv R') by rw [hFπ, sub_zero],
          ← G.sum_not_isPivotOf piv hpv F]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [if_pos rfl]
      · intro R _ hR
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [if_neg hR, zero_mul, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ R') h
    have hP1 : ∑ q, P R' q = 1 :=
      (ChargedChartBijection.chart_mem hG hγ hm).1.2 R'
    have hPg : ∑ q, P R' q * Γp R' q = Γ R' := by
      have hnR : (G.n R' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R')
      have h1 : ∀ q, P R' q * Γp R' q = m R' q * Γ R' / G.n R' := fun q => by
        have := (hΓp R' q).ne'
        simp only [hPdef, chart_eq, pricingOutput_apply]
        change m R' q * Γ R' / (G.n R' * Γp R' q) * Γp R' q = _
        field_simp
      rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.sum_div, ← Finset.sum_mul,
        hm.2 R']
      field_simp
    have hJ' : G.solverJacobian γ m R' T = ∑ q, P R' q * (Γ R' / Γp R' q) * G.mult R' q T :=
      G.solverJacobian_apply_chart hG γ m hγ hm R' T
    have hM' : G.meanMatrix P R' T = ∑ q, P R' q * G.mult R' q T := rfl
    set e : ℝ := if R' = T then (Γ R')⁻¹ else 0 with he
    set π := Γp R' (piv R') with hπ
    have hπ0 : π ≠ 0 := (hΓp R' _).ne'
    have hterm : ∀ q, F q = -(Γ R' * e) * P R' q + Γ R' * e / π * (P R' q * Γp R' q) +
        P R' q * (Γ R' / Γp R' q) * G.mult R' q T - Γ R' / π * (P R' q * G.mult R' q T) := by
      intro q
      have := (hΓp R' q).ne'
      have := (hΓ R').ne'
      simp only [hF]
      field_simp
      ring
    rw [hlhs, Finset.sum_congr rfl fun q _ => hterm q]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hP1, hPg, ← hJ', ← hM', Matrix.sub_apply, Matrix.diagonal_mul, Matrix.sub_apply,
      Matrix.sub_apply, Matrix.one_apply]
    have hΓR := (hΓ R').ne'
    have hrR : r R' = Γ R' / π := rfl
    rw [hrR]
    by_cases hRT : R' = T
    · subst hRT
      rw [he, if_pos rfl, if_pos rfl]
      field_simp
      ring
    · simp only [he, hRT, if_false]
      ring
  have hfac : 1 + S * (Matrix.diagonal d)⁻¹ * (E * X) =
      Matrix.diagonal r * (1 - G.meanMatrix P) * X := by
    rw [hDinv, ← Matrix.mul_assoc, key, Matrix.sub_mul, hX, Matrix.mul_nonsing_inv _ hJ]
    abel
  change (Matrix.diagonal d + E * X * S).det = _
  rw [Matrix.det_add_mul (E * X) S hDdet, hfac, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal, hX, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    div_eq_mul_inv]
  have hprod : (∏ a, d a) * ∏ R, r R = ∏ R, ∏ p : G.Production R, Γ R / Γp R p := by
    rw [G.prod_pivotCoordIdx piv, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun R _ => ?_
    exact G.prod_not_isPivotOf_mul piv (p := piv R) rfl (fun p => Γ R / Γp R p)
  rw [← hprod]
  ring

/-- **The chart's Jacobian determinant in pivot coordinates** at a share vector, at every choice of
pivots: `det Dχ_γ = Π_R Π_{p ∈ out(R)} Γ̄(R)/Γ̄(p) · det(I − M) / det(I − J)`. Here `G` is
productive and `γ` a positive charge. -/
theorem pivotChartJacDet_eq (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    G.pivotChartJacDet piv γ m =
      (∏ R, ∏ p : G.Production R, G.chargedLfp γ m R /
          G.prodChargeFun γ (G.chargedLfp γ m) R p) *
        (1 - G.meanMatrix (G.chart γ m)).det / (1 - G.solverJacobian γ m).det := by
  have hlin : (fderiv ℝ (G.pivotChartMap piv γ) (G.pivotShareCoords piv m) :
      (G.PivotCoordIdx piv → ℝ) →ₗ[ℝ] (G.PivotCoordIdx piv → ℝ)) =
        Matrix.toLin' (G.pivotChartJacobian piv γ m) :=
    LinearMap.ext fun w => by
      rw [Matrix.toLin'_apply]
      exact G.fderiv_pivotChartMap_apply piv hG hγ hm w
  rw [pivotChartJacDet, hlin, LinearMap.det_toLin', G.det_pivotChartJacobian piv hG hγ hm]

omit [DecidableEq V] in
/-- **The chart's Jacobian determinant is positive** at a share vector, at every choice of pivots.
Here `G` is productive and `γ` a positive charge. -/
theorem pivotChartJacDet_pos (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) : 0 < G.pivotChartJacDet piv γ m := by
  classical
  rw [G.pivotChartJacDet_eq piv hG hγ hm]
  exact div_pos (mul_pos (Finset.prod_pos fun R _ => Finset.prod_pos fun p _ =>
    chargedLfp_div_prodChargeFun_pos hG hγ hm R p)
    (det_one_sub_meanMatrix_chart_pos hG hγ hm)) (det_one_sub_solverJacobian_pos hG hγ hm)

omit [DecidableEq V] in
/-- **The chart's Jacobian determinant does not depend on the choice of pivots.** Here `G` is
productive, `γ` a positive charge and `m` a share vector. -/
theorem pivotChartJacDet_eq_pivotChartJacDet (hG : G.Productive)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (piv' : G.PivotChoice) : G.pivotChartJacDet piv γ m = G.pivotChartJacDet piv' γ m := by
  classical
  rw [G.pivotChartJacDet_eq piv hG hγ hm, G.pivotChartJacDet_eq piv' hG hγ hm]

/-- **The chart's Jacobian determinant in witness-pivot coordinates**, in absolute value: `|det
Dχ_γ| = Π_R Π_{p ∈ out(R)} Γ̄(R)/Γ̄(p) · det(I − M) / det(I − J)` at a share vector. Here `G` is
productive and `γ` a positive charge. -/
theorem abs_witnessChartJacDet (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) :
    |G.witnessChartJacDet hG γ m| =
      (∏ R, ∏ p : G.Production R, G.chargedLfp γ m R /
          G.prodChargeFun γ (G.chargedLfp γ m) R p) *
        (1 - G.meanMatrix (G.chart γ m)).det / (1 - G.solverJacobian γ m).det := by
  rw [← pivotChartJacDet_witnessPivotChoice,
    abs_of_pos (G.pivotChartJacDet_pos _ hG hγ hm), G.pivotChartJacDet_eq _ hG hγ hm]

end Chart

end Skeleton

end PricedGrammars
