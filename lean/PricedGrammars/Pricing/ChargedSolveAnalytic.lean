/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PricedGrammars.Classical.Calculus.RowFunctionals
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargeDerivative
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.Calculus.ImplicitAnalytic
import PricedGrammars.Classical.LinearAlgebra.MulVecLinInvertible
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Regularity of the charged solve and of the chart

The charged operator at shares `Φ_{γ,m}(x)(R) = n_R / Σ_p m_p·γ_x(p)⁻¹` has, on a productive
skeleton and at a positive charge `γ` and positive unnormalised shares `m`, a unique
nonnegative fixed point `Γ̄_{γ,m} = chargedLfp γ m`. This file proves that the solve and
the chart `P_{γ,m} = chart γ m` are real-analytic, hence `C^k` for every order, jointly in the
charge and the shares; that reading off by the chart, `Q ↦ n_R·Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` is
real-analytic on the strictly positive subcritical laws; and the facts about the tangent map
`D_{Γ̄}` at a fixed point that make the implicit function theorem apply.

## Main results

* `ChargedSolveAnalytic.tangentMap_mulVec_self`, `ChargedSolveAnalytic.tangentMap_mulVec_self_lt` —
  `(D_{Γ̄}·Γ̄)(R) = Γ̄(R) − (Γ̄(R)²/n_R)·Σ_p m_p·γ_p/Γ̄(p)² < Γ̄(R)` at a fixed point `Γ̄`, `Γ̄(p)`
  the charge through the production `p` at `Γ̄`.
* `ChargedSolveAnalytic.spectralRadius_tangentMap_lt_one`,
  `ChargedSolveAnalytic.realRadius_tangentMap_lt_one`,
  `ChargedSolveAnalytic.isUnit_one_sub_tangentMap` — `ρ(D_{Γ̄}) < 1` and `I − D_{Γ̄}` is a unit.
* `ChargedSolveAnalytic.hasFDerivAt_chargedPhiAtShares`, `ChargedSolveAnalytic.hasFDerivAt_residual`
  — `D_x` is the derivative of `Φ_{γ,m}` in the state at every nonnegative state.
* `ChargedSolveAnalytic.analyticAt_chargedPhiAtShares_apply`,
  `ChargedSolveAnalytic.analyticAt_residual` — joint analyticity of the operator in the charge, the
  shares and the state.
* `Skeleton.analyticAt_chargedPhiAtShares`, `Skeleton.contDiffAt_chargedPhiAtShares` —
  at a fixed positive charge and positive unnormalised shares, the operator is analytic, and
  `ContDiffAt ℝ ⊤`, in
  the state at every nonnegative state.
* `ChargedSolveAnalytic.analyticAt_chargedLfp`,
  `ChargedSolveAnalytic.analyticOnNhd_chargedLfp`,
  `ChargedSolveAnalytic.contDiffOn_chargedLfp` — the solve is analytic and `C^k`.
* `ChargedSolveAnalytic.analyticAt_chart`, `ChargedSolveAnalytic.analyticOnNhd_chart`,
  `ChargedSolveAnalytic.contDiffOn_chart`, `ChargedSolveAnalytic.analyticOnNhd_chart_charge` — the
  chart is analytic and `C^k`, jointly and at a fixed charge.
* `ChargedSolveAnalytic.analyticAt_expectedCharge`,
  `ChargedSolveAnalytic.analyticOnNhd_chartInv` — the expected charge `Γ̄^γ_Q` of the
  law and the shares the chart reads off it are analytic at strictly positive subcritical laws.
* `ChargedSolveAnalytic.solve_regularity` — the bundled statement.

## Modeling decisions

* **Spaces.** Charges and shares live in `G.ProdFun`, states in `V → ℝ`, with the supremum-norm
  product instances; no flattening into a Euclidean space is introduced. "Analytic on a set" is
  `AnalyticOnNhd`: analytic at every point of the set.
* **The implicit function theorem is the analytic one**
  (`AnalyticAt.exists_implicitFunction`); `C^k` is read off analyticity. The analytic branch
  is identified with the solve by uniqueness of the nonnegative fixed point
  (`ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint`), after
  checking that the branch is positive and the parameters stay positive near the base point.
* **Subcriticality near a law is certified, not assumed.** Near a strictly positive subcritical law
  the implicit branch of `Γ̄ = d^γ_Q + M_Q·Γ̄` is a positive vector mapped strictly below itself by
  `M_Q`, which certifies that `Q` is subcritical, so the branch is the Neumann series `Γ̄^γ_Q`.
* **The tangent map is tested against the fixed point.** `D_{Γ̄}` is nonnegative and maps `Γ̄`
  strictly below itself on a skeleton, which gives `ρ(D_{Γ̄}) < 1` by the certificate.

## Scope

The results on the solve and the chart assume a positive charge, positive unnormalised shares and a
productive skeleton, and reading off is treated at a positive charge and strictly positive
subcritical laws. Nothing here identifies a derivative of the solve in closed form, bounds its size,
treats closed faces (a share or a law entry vanishing), or proves reading off analytic at a law that
is not strictly positive. No probability row is formed; the laws appear only as outputs of the
pricing and as external laws read by the chart.
-/

@[expose] public section

open Matrix Filter
open scoped BigOperators Topology

namespace PricedGrammars

namespace ChargedSolveAnalytic

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The tangent map at a fixed point -/

/-- The tangent map is entrywise nonnegative at nonnegative unnormalised shares. -/
theorem tangentMap_nonneg {γ m : G.ProdFun} (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (x : V → ℝ)
    (R S : V) : 0 ≤ G.tangentMap γ m x R S := by
  rw [tangentMap_apply]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun p _ => div_nonneg (mul_nonneg (hm R p) (Nat.cast_nonneg _))
      (sq_nonneg _))

/-- **The tangent map tested against the fixed point**: at a positive charge, positive unnormalised
shares and a nonnegative fixed point `Γ`, `(D_Γ·Γ)(R) = Γ(R) − (Γ(R)²/n_R)·Σ_p m_p·γ_p/γ_Γ(p)²`, at
every rule, `γ_Γ(p)` the charge through the production `p` at `Γ`. -/
theorem tangentMap_mulVec_self {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    (G.tangentMap γ m Γ *ᵥ Γ) R =
      Γ R - Γ R ^ 2 / (G.n R : ℝ) *
        ∑ p : G.Production R, m R p * γ R p / (G.prodChargeFun γ Γ R p) ^ 2 := by
  have hR := G.n_ne_zero R
  · have hwp : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
      ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p
    have hD := sum_mul_inv_prodCharge_pos hm hwp
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hΓD : Γ R * ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ = (G.n R : ℝ) := by
      have h := hΓ.2 R
      rw [chargedPhiAtShares_apply, div_eq_iff hD.ne'] at h
      exact h.symm
    have hsplit : ∀ p : G.Production R, ∑ S, (G.mult R p S : ℝ) * Γ S = G.prodCharge γ Γ p - γ R p
        :=
      fun p => by rw [prodCharge]; ring
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [tangentMap_apply, hΓ.2 R, prodChargeFun]
    have h1 : ∀ S, Γ R ^ 2 / (G.n R : ℝ) *
        (∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / (G.prodCharge γ Γ p) ^ 2) * Γ S
        = ∑ p : G.Production R, Γ R ^ 2 / (G.n R : ℝ) * (m R p / (G.prodCharge γ Γ p) ^ 2) *
          ((G.mult R p S : ℝ) * Γ S) := fun S => by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsplit]
    have h2 : ∀ p : G.Production R, Γ R ^ 2 / (G.n R : ℝ) * (m R p / (G.prodCharge γ Γ p) ^ 2) *
        (G.prodCharge γ Γ p - γ R p)
        = Γ R ^ 2 / (G.n R : ℝ) * (m R p * (G.prodCharge γ Γ p)⁻¹) -
          Γ R ^ 2 / (G.n R : ℝ) * (m R p * γ R p / (G.prodCharge γ Γ p) ^ 2) := fun p => by
      have := (hwp p).ne'
      field_simp
    rw [Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    congr 1
    rw [show Γ R ^ 2 / (G.n R : ℝ) * ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹
      = Γ R * (Γ R * ∑ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹) / (G.n R : ℝ) by ring,
          hΓD]
    field_simp

/-- **The fixed point is a strict test vector for the tangent map**: on a skeleton,
at a positive charge, positive unnormalised shares and a nonnegative fixed point `Γ`,
`(D_Γ·Γ)(R) < Γ(R)` at every rule. -/
theorem tangentMap_mulVec_self_lt {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    (G.tangentMap γ m Γ *ᵥ Γ) R < Γ R := by
  rw [tangentMap_mulVec_self hγ hm hΓ R]
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have : Nonempty (G.Production R) := G.nonempty R
  have hsum : 0 < ∑ p : G.Production R, m R p * γ R p / (G.prodChargeFun γ Γ R p) ^ 2 :=
    Finset.sum_pos (fun p _ => div_pos (mul_pos (hm R p) (hγ R p))
      (pow_pos (ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p) 2)) Finset.univ_nonempty
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have := mul_pos (div_pos (pow_pos hΓR 2) hn) hsum
  linarith

section Radius

variable [DecidableEq V]

/-- **The tangent map at a fixed point is strictly subcritical**: on a skeleton, at a
positive charge, positive unnormalised shares and a nonnegative fixed point `Γ`, the spectral radius
of `D_Γ` (read through the complexification) is below one. -/
theorem spectralRadius_tangentMap_lt_one {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    spectralRadius ℂ ((G.tangentMap γ m Γ).map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectralRadius, spectrum.of_subsingleton]
    simp
  · refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (d := Γ) (K := 1)
      (tangentMap_nonneg (fun R p =>
          (hm R p).le) Γ) (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ)
      one_pos fun R => ?_
    rw [pow_one]
    exact tangentMap_mulVec_self_lt hγ hm hΓ R

/-- The real spectral radius of the tangent map at a fixed point is below one. Here `γ` is a
positive charge, `m` is a vector of unnormalised shares and the fixed point `Γ` is nonnegative. -/
theorem realRadius_tangentMap_lt_one {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : realRadius (G.tangentMap γ m Γ) < 1 :=
  ENNReal.toReal_lt_of_lt_ofReal (by
    rw [ENNReal.ofReal_one]
    exact spectralRadius_tangentMap_lt_one hγ hm hΓ)

/-- **`I − D_Γ` is a unit** at a nonnegative fixed point (positive charge, positive unnormalised
shares). -/
theorem isUnit_one_sub_tangentMap {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : IsUnit (1 - G.tangentMap γ m Γ) :=
  Matrix.isUnit_one_sub_of_summable_pow_entry
    (Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (spectralRadius_tangentMap_lt_one hγ hm hΓ))

/-- The continuous-linear-map form of the invertibility of `I − D_Γ`. Here `γ` is a positive charge,
`m` are positive unnormalised shares and `Γ` is a nonnegative fixed point of the charged operator at
them. -/
theorem isInvertible_one_sub_tangentMap {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - G.tangentMap γ m Γ))).IsInvertible :=
  Matrix.isInvertible_mulVecLin
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_tangentMap hγ hm hΓ))

end Radius

/-! ### The tangent map is the derivative in the state -/

/-- **The tangent map is the derivative of the operator in the state, row by row**: at a
positive charge, positive unnormalised shares and a nonnegative state `x`, the coordinate `R` of
`Φ_{γ,m}` has derivative the row `D_x(R, ·)`. -/
theorem hasFDerivAt_chargedPhiAtShares_apply {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    HasFDerivAt (fun y : V → ℝ =>
        G.chargedPhiAtShares γ m y R) (rowCLM (G.tangentMap γ m x R)) x := by
  have hR := G.n_ne_zero R
  · have hwp : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
      ChargedSolveDynamics.prodCharge_pos hγ hx p
    have hD := sum_mul_inv_prodCharge_pos hm hwp
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hden : HasFDerivAt (fun y : V → ℝ => ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹)
        (∑ p : G.Production R, m R p •
          ((-(G.prodCharge γ x p ^ 2)⁻¹) • rowCLM fun S => (G.mult R p S : ℝ))) x :=
      HasFDerivAt.fun_sum fun p _ => (G.hasFDerivAt_inv_prodCharge hγ hx p).const_mul (m R p)
    have hPhi := ((hasDerivAt_inv hD.ne').comp_hasFDerivAt x hden).const_mul (G.n R : ℝ)
    have h1 : (fun y : V → ℝ => G.chargedPhiAtShares γ m y R)
        = fun y => (G.n R : ℝ) * (∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹)⁻¹ := by
      funext y
      rw [chargedPhiAtShares_apply, div_eq_mul_inv]
    rw [h1]
    refine hPhi.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      rowCLM_apply, smul_eq_mul, tangentMap_apply, chargedPhiAtShares_apply]
    set D := ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ with hDdef
    have hA : (G.n R : ℝ) * (D ^ 2)⁻¹ = ((G.n R : ℝ) / D) ^ 2 / (G.n R : ℝ) := by
      field_simp
    have hRHS : ∑ S, (((G.n R : ℝ) / D) ^ 2 / (G.n R : ℝ) *
          ∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / G.prodCharge γ x p ^ 2) * v S
        = ((G.n R : ℝ) / D) ^ 2 / (G.n R : ℝ) *
          ∑ p : G.Production R, m R p / G.prodCharge γ x p ^ 2 * ∑ S, (G.mult R p S : ℝ) * v S := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
    have hLHS : ∑ p : G.Production R, m R p * (-(G.prodCharge γ x p ^ 2)⁻¹ * ∑ S, (G.mult R p S : ℝ)
        * v S)
        = -∑ p : G.Production R, m R p / G.prodCharge γ x p ^ 2 * ∑ S, (G.mult R p S : ℝ) * v S
            := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hRHS, ← hA, hLHS]
    ring

/-- **The tangent map is the derivative of the operator in the state**, at a positive charge,
positive unnormalised shares and a nonnegative state. -/
theorem hasFDerivAt_chargedPhiAtShares {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    HasFDerivAt (fun y : V → ℝ => G.chargedPhiAtShares γ m y)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (G.tangentMap γ m x))) x := by
  refine hasFDerivAt_pi'' fun R => ?_
  rw [projComp_mulVecLin]
  exact hasFDerivAt_chargedPhiAtShares_apply hγ hm hx R

/-- **The residual `y ↦ y − Φ_{γ,m}(y)` has derivative `I − D_x`** at a nonnegative state, at a
positive charge and positive unnormalised shares. -/
theorem hasFDerivAt_residual [DecidableEq V] {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    HasFDerivAt (fun y : V → ℝ => y - G.chargedPhiAtShares γ m y)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - G.tangentMap γ m x))) x := by
  rw [Matrix.toCLM_mulVecLin_one_sub]
  exact (hasFDerivAt_id x).sub (hasFDerivAt_chargedPhiAtShares hγ hm hx)

/-! ### Joint analyticity of the fixed-point system -/

/-- The set of strictly positive production functions is open. -/
theorem isOpen_setOf_pos : IsOpen {Q : G.ProdFun | ∀ R (p : G.Production R), 0 < Q R p} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun R => isOpen_iInter_of_finite fun p =>
    isOpen_lt continuous_const ((continuous_apply p).comp (continuous_apply R))

/-- The set of pairs (positive charge, positive unnormalised shares) is open. -/
theorem isOpen_setOf_isPositiveCharge_isUnnormalizedShares :
    IsOpen {q : G.ProdFun × G.ProdFun | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} :=
  (isOpen_setOf_pos.preimage continuous_fst).inter (isOpen_setOf_pos.preimage continuous_snd)

/-- A charge coordinate is analytic in the (charge, shares, state) triple. -/
theorem analyticAt_charge_coord {R : V} (p : G.Production R) (q₀ : (G.ProdFun × G.ProdFun) × (V
    → ℝ)) :
    AnalyticAt ℝ (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => q.1.1 R p) q₀ :=
  ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
      ((ContinuousLinearMap.fst ℝ G.ProdFun G.ProdFun).comp
        (ContinuousLinearMap.fst ℝ (G.ProdFun × G.ProdFun) (V → ℝ))))).analyticAt q₀

/-- A share coordinate is analytic in the (charge, shares, state) triple. -/
theorem analyticAt_share_coord {R : V} (p : G.Production R) (q₀ : (G.ProdFun × G.ProdFun) × (V → ℝ))
    :
    AnalyticAt ℝ (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => q.1.2 R p) q₀ :=
  ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
      ((ContinuousLinearMap.snd ℝ G.ProdFun G.ProdFun).comp
        (ContinuousLinearMap.fst ℝ (G.ProdFun × G.ProdFun) (V → ℝ))))).analyticAt q₀

/-- A state coordinate is analytic in the (charge, shares, state) triple. -/
theorem analyticAt_state_coord (S : V) (q₀ : (G.ProdFun × G.ProdFun) × (V → ℝ)) :
    AnalyticAt ℝ (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => q.2 S) q₀ :=
  ((ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ (G.ProdFun × G.ProdFun) (V → ℝ))).analyticAt q₀

/-- The production charge is analytic in the (charge, shares, state) triple. -/
theorem analyticAt_prodCharge {R : V} (p : G.Production R) (q₀ : (G.ProdFun × G.ProdFun) × (V → ℝ))
    :
    AnalyticAt ℝ (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => G.prodCharge q.1.1 q.2 p) q₀ :=
  (analyticAt_charge_coord p q₀).fun_add
    (Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.fun_mul (analyticAt_state_coord S q₀))

/-- **The operator is jointly analytic** in the charge, the shares and the state, on a skeleton,
at a point with positive production charges and positive shares. -/
theorem analyticAt_chargedPhiAtShares_apply {q₀ : (G.ProdFun ×
    G.ProdFun) × (V → ℝ)}
    (hw : ∀ R (p : G.Production R), 0 < G.prodCharge q₀.1.1 q₀.2 p) (hm : G.IsUnnormalizedShares
        q₀.1.2)
    (R : V) :
    AnalyticAt ℝ
      (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => G.chargedPhiAtShares q.1.1 q.1.2 q.2 R) q₀ := by
  have h : (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => G.chargedPhiAtShares q.1.1 q.1.2 q.2 R)
      = fun q => (G.n R : ℝ) / ∑ p : G.Production R, q.1.2 R p * (G.prodCharge q.1.1 q.2 p)⁻¹ := by
    funext q
    exact chargedPhiAtShares_apply
  rw [h]
  exact analyticAt_const.fun_div
    (Finset.analyticAt_fun_sum _ fun p _ =>
      (analyticAt_share_coord p q₀).fun_mul ((analyticAt_prodCharge p q₀).fun_inv (hw R p).ne'))
    (sum_mul_inv_prodCharge_pos hm (hw R)).ne'

/-- **The residual is jointly analytic** (positive production charges, positive shares). -/
theorem analyticAt_residual {q₀ : (G.ProdFun × G.ProdFun) × (V → ℝ)}
    (hw : ∀ R (p : G.Production R), 0 < G.prodCharge q₀.1.1 q₀.2 p) (hm : G.IsUnnormalizedShares
        q₀.1.2) :
    AnalyticAt ℝ
      (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) =>
          q.2 - G.chargedPhiAtShares q.1.1 q.1.2 q.2) q₀ :=
  analyticAt_pi_iff.mpr fun R =>
    (analyticAt_state_coord R q₀).fun_sub (analyticAt_chargedPhiAtShares_apply hw hm R)

/-! ### The solve is real-analytic -/

/-- **The solve is real-analytic in the charge and the shares**: on a productive skeleton,
`(γ, m) ↦ chargedLfp γ m` is analytic at every pair of a positive charge and positive
unnormalised shares. The implicit function theorem applies to `x − Φ_{γ,m}(x)` because `I − D_{Γ̄}`
is a unit, and the analytic branch it produces is the solve, by uniqueness of the fixed point. -/
theorem analyticAt_chargedLfp (hG : G.Productive) {γ₀ m₀ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ₀) (hm : G.IsUnnormalizedShares m₀) :
    AnalyticAt ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2) (γ₀, m₀) := by
  classical
  set Γ₀ := G.chargedLfp γ₀ m₀ with hΓ₀def
  have hΓ₀ : G.IsNonnegFixedPoint γ₀ m₀ Γ₀ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  obtain ⟨ψ, hψa, hψ0, hψsol, -⟩ :=
    AnalyticAt.exists_implicitFunction
      (f := fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => q.2 - G.chargedPhiAtShares q.1.1 q.1.2 q.2)
      (u := ((γ₀, m₀), Γ₀))
      (analyticAt_residual (fun R p => ChargedSolveDynamics.prodCharge_pos hγ hΓ₀.1 p) hm)
      (hasFDerivAt_residual hγ hm hΓ₀.1) (isInvertible_one_sub_tangentMap hγ hm hΓ₀)
  have hpos : ∀ᶠ q in 𝓝 (γ₀, m₀), G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2 :=
    isOpen_setOf_isPositiveCharge_isUnnormalizedShares.mem_nhds ⟨hγ, hm⟩
  have hψpos : ∀ᶠ q in 𝓝 (γ₀, m₀), ∀ S, 0 < ψ q S := by
    rw [Filter.eventually_all]
    intro S
    have hc : ContinuousAt (fun q => ψ q S) (γ₀, m₀) :=
      (continuous_apply S).continuousAt.comp hψa.continuousAt
    have h0 : 0 < ψ (γ₀, m₀) S := by
      rw [hψ0]
      exact UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ₀ S
    exact hc.eventually (lt_mem_nhds h0)
  refine hψa.congr ?_
  filter_upwards [hpos, hψpos, hψsol] with q hq hqψ hqsol
  have hfix : ∀ R, G.chargedPhiAtShares q.1 q.2 (ψ q) R = ψ q R := fun R => by
    have h := congrFun hqsol R
    simp only [Pi.sub_apply] at h
    rw [hΓ₀.2 R, sub_self] at h
    linarith
  exact (ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
      hq.1 hq.2
    ⟨fun S => (hqψ S).le, hfix⟩).symm

/-- **The solve is real-analytic on the open set of positive charges and positive unnormalised
shares** (productive skeleton). -/
theorem analyticOnNhd_chargedLfp (hG : G.Productive) :
    AnalyticOnNhd ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2)
      {q | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} :=
  fun _ hq => analyticAt_chargedLfp hG hq.1 hq.2

/-- **The solve is `C¹`** (indeed `C^k` for every order) on the open set of positive charges and
positive unnormalised shares (productive skeleton). -/
theorem contDiffOn_chargedLfp (hG : G.Productive) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2)
      {q | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} :=
  (analyticOnNhd_chargedLfp hG).contDiffOn_of_completeSpace

/-- **The chart is real-analytic in the charge and the shares** at every pair of a positive
charge and positive unnormalised shares (productive skeleton). -/
theorem analyticAt_chart (hG : G.Productive) {γ₀ m₀ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ₀) (hm : G.IsUnnormalizedShares m₀) :
    AnalyticAt ℝ (fun q : G.ProdFun × G.ProdFun => G.chart q.1 q.2) (γ₀, m₀) := by
  have hW := analyticAt_chargedLfp hG hγ hm
  have hW₀ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  refine analyticAt_pi_iff.mpr fun R => analyticAt_pi_iff.mpr fun p => ?_
  have hWS : ∀ S, AnalyticAt ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2 S)
      (γ₀, m₀) := fun S =>
    ((ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ).analyticAt _).comp hW
  have hγc : AnalyticAt ℝ (fun q : G.ProdFun × G.ProdFun => q.1 R p) (γ₀, m₀) :=
    ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
        (ContinuousLinearMap.fst ℝ G.ProdFun G.ProdFun))).analyticAt _
  have hmc : AnalyticAt ℝ (fun q : G.ProdFun × G.ProdFun => q.2 R p) (γ₀, m₀) :=
    ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
        (ContinuousLinearMap.snd ℝ G.ProdFun G.ProdFun))).analyticAt _
  have hcond : AnalyticAt ℝ
      (fun q : G.ProdFun × G.ProdFun =>
          G.prodCharge q.1 (G.chargedLfp q.1 q.2) p) (γ₀, m₀) :=
    hγc.fun_add (Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.fun_mul (hWS S))
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
  exact (hmc.fun_mul (hWS R)).fun_div (analyticAt_const.fun_mul hcond)
    (mul_ne_zero hn (ChargedSolveDynamics.prodCharge_pos hγ hW₀.1 p).ne')

/-- **The chart is real-analytic on the open set of positive charges and positive unnormalised
shares** (productive skeleton). -/
theorem analyticOnNhd_chart (hG : G.Productive) :
    AnalyticOnNhd ℝ (fun q : G.ProdFun × G.ProdFun => G.chart q.1 q.2)
      {q | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} :=
  fun _ hq => analyticAt_chart hG hq.1 hq.2

/-- **The chart is `C¹`** (indeed `C^k` for every order) on the open set of positive charges and
positive unnormalised shares (productive skeleton). -/
theorem contDiffOn_chart (hG : G.Productive) (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (fun q : G.ProdFun × G.ProdFun => G.chart q.1 q.2)
      {q | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} :=
  (analyticOnNhd_chart hG).contDiffOn_of_completeSpace

/-- **The chart at a fixed positive charge is real-analytic in the shares** on the open set of
positive unnormalised shares (productive skeleton). -/
theorem analyticOnNhd_chart_charge (hG : G.Productive) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) : AnalyticOnNhd ℝ (G.chart γ) {m | G.IsUnnormalizedShares m} :=
  fun _ hm => (analyticAt_chart hG hγ hm).comp
    (analyticAt_const.prod analyticAt_id)

/-! ### Reading off by the chart is real-analytic -/

section ExpectedCharge

variable [DecidableEq V]

/-- The expected charge of a strictly positive subcritical `Q` at a positive charge is
positive at every rule of a skeleton. -/
theorem expectedCharge_pos_of_isPositiveLaw {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q)
    (R : V) : 0 < G.expectedCharge γ Q R := by
  have h := congrFun (ChargedChartBijection.expectedCharge_eq_affine hsub γ) R
  have hd := chargePerNode_pos_of_isPositiveLaw hγ hQ R
  have hM : 0 ≤ (G.meanMatrix Q *ᵥ G.expectedCharge γ Q) R :=
    Matrix.mulVec_nonneg (G.meanMatrix_nonneg fun R p => (hQ R p).le)
      (ChargedChartBijection.expectedCharge_nonneg hγ fun R p => (hQ R p).le) R
  rw [h, Pi.add_apply]
  linarith

omit [DecidableEq V] in
/-- The residual of the law's accumulated-charge system, `(Q, Γ̄) ↦ Γ̄ − d^γ_Q − M_Q·Γ̄`, is jointly
analytic. -/
theorem analyticAt_expectedChargeResidual (γ : G.ProdFun) (u₀ : G.ProdFun × (V → ℝ)) :
    AnalyticAt ℝ
      (fun u : G.ProdFun × (V → ℝ) => u.2 - G.chargePerNode γ u.1 - G.meanMatrix u.1 *ᵥ u.2) u₀
          := by
  refine analyticAt_pi_iff.mpr fun R => ?_
  have h : (fun u : G.ProdFun × (V → ℝ) =>
      (u.2 - G.chargePerNode γ u.1 - G.meanMatrix u.1 *ᵥ u.2) R)
      = fun u => u.2 R - ∑ p : G.Production R, u.1 R p * γ R p -
          ∑ S, (∑ p : G.Production R, u.1 R p * (G.mult R p S : ℝ)) * u.2 S := by
    funext u
    simp only [Pi.sub_apply, chargePerNode_apply, Matrix.mulVec_apply_eq_sum, meanMatrix_apply]
  rw [h]
  have hQ : ∀ p : G.Production R, AnalyticAt ℝ (fun u : G.ProdFun × (V → ℝ) => u.1 R p) u₀ := fun p
      =>
    ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
        (ContinuousLinearMap.fst ℝ G.ProdFun (V → ℝ)))).analyticAt u₀
  have hE : ∀ S, AnalyticAt ℝ (fun u : G.ProdFun × (V → ℝ) => u.2 S) u₀ := fun S =>
    ((ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ G.ProdFun (V → ℝ))).analyticAt u₀
  exact ((hE R).fun_sub
      (Finset.analyticAt_fun_sum _ fun p _ => (hQ p).fun_mul analyticAt_const)).fun_sub
    (Finset.analyticAt_fun_sum _ fun S _ =>
      (Finset.analyticAt_fun_sum _ fun p _ => (hQ p).fun_mul analyticAt_const).fun_mul (hE S))

/-- **The law's expected charge is real-analytic in the law**: on a skeleton,
at a positive charge, `Q ↦ Γ̄^γ_Q` is analytic at every strictly positive subcritical `Q`.
Near such a `Q₀` the implicit function theorem gives an analytic positive solution of
`Γ̄ = d^γ_Q + M_Q·Γ̄`, which certifies that `Q` is subcritical and is therefore the Neumann series.
-/
theorem analyticAt_expectedCharge {γ Q₀ : G.ProdFun} (hγ :
    G.IsPositiveCharge γ)
    (hQ₀ : G.IsPositiveLaw Q₀) (hsub : G.IsSubcriticalLaw Q₀) :
    AnalyticAt ℝ (G.expectedCharge γ) Q₀ := by
  set E₀ := G.expectedCharge γ Q₀ with hE₀def
  have hE₀ := ChargedChartBijection.expectedCharge_eq_affine hsub γ
  have hderiv : HasFDerivAt (fun E : V → ℝ => E - G.chargePerNode γ Q₀ - G.meanMatrix Q₀ *ᵥ E)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - G.meanMatrix Q₀))) E₀ := by
    rw [Matrix.toCLM_mulVecLin_one_sub]
    exact ((hasFDerivAt_id E₀).sub_const (G.chargePerNode γ Q₀)).sub
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (G.meanMatrix Q₀))).hasFDerivAt
  obtain ⟨ψ, hψa, hψ0, hψsol, -⟩ :=
    AnalyticAt.exists_implicitFunction
      (f := fun u : G.ProdFun × (V → ℝ) => u.2 - G.chargePerNode γ u.1 - G.meanMatrix u.1 *ᵥ u.2)
      (u := (Q₀, E₀)) (analyticAt_expectedChargeResidual γ _) hderiv
      (Matrix.isInvertible_mulVecLin
        ((Matrix.isUnit_iff_isUnit_det _).mp (G.isUnit_one_sub_meanMatrix hsub)))
  have hpos : ∀ᶠ Q in 𝓝 Q₀, G.IsPositiveLaw Q := isOpen_setOf_pos.mem_nhds hQ₀
  have hψpos : ∀ᶠ Q in 𝓝 Q₀, ∀ S, 0 < ψ Q S := by
    rw [Filter.eventually_all]
    intro S
    have hc : ContinuousAt (fun Q => ψ Q S) Q₀ :=
      (continuous_apply S).continuousAt.comp hψa.continuousAt
    have h0 : 0 < ψ Q₀ S := by
      rw [hψ0]
      exact expectedCharge_pos_of_isPositiveLaw hγ hQ₀ hsub S
    exact hc.eventually (lt_mem_nhds h0)
  refine hψa.congr ?_
  filter_upwards [hpos, hψpos, hψsol] with Q hQ hQψ hQsol
  have hzero : E₀ - G.chargePerNode γ Q₀ - G.meanMatrix Q₀ *ᵥ E₀ = 0 := by
    rw [sub_sub, sub_eq_zero]
    exact hE₀
  have haff : ψ Q = G.chargePerNode γ Q + G.meanMatrix Q *ᵥ ψ Q := by
    have h : ψ Q - G.chargePerNode γ Q - G.meanMatrix Q *ᵥ ψ Q = 0 := hQsol.trans hzero
    rw [sub_sub, sub_eq_zero] at h
    exact h
  have hsubQ : G.IsSubcriticalLaw Q :=
    isSubcriticalLaw_of_meanMatrix_mulVec_lt (fun R p => (hQ R p).le) hQψ fun R => by
      have h := congrFun haff R
      rw [Pi.add_apply] at h
      have := chargePerNode_pos_of_isPositiveLaw hγ hQ R
      linarith
  exact Matrix.eq_neumannSolve_of_spectralRadius_lt_one hsubQ haff

/-- **Reading off by the chart is real-analytic**: on a skeleton, at a positive charge,
`chartInv γ` is analytic at every strictly positive subcritical `Q`. -/
theorem analyticAt_chartInv {γ Q₀ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hQ₀ : G.IsPositiveLaw Q₀) (hsub : G.IsSubcriticalLaw Q₀) :
    AnalyticAt ℝ (G.chartInv γ) Q₀ := by
  have hE := analyticAt_expectedCharge hγ hQ₀ hsub
  have hES : ∀ S, AnalyticAt ℝ (fun Q => G.expectedCharge γ Q S) Q₀ := fun S =>
    ((ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ).analyticAt _).comp hE
  refine analyticAt_pi_iff.mpr fun R => analyticAt_pi_iff.mpr fun p => ?_
  have hQc : AnalyticAt ℝ (fun Q : G.ProdFun => Q R p) Q₀ :=
    ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ))).analyticAt Q₀
  have hw : AnalyticAt ℝ (fun Q : G.ProdFun => G.prodChargeAtExpected γ Q R p) Q₀ :=
    analyticAt_const.fun_add (Finset.analyticAt_fun_sum _ fun S _ =>
      analyticAt_const.fun_mul (hES S))
  exact ((analyticAt_const.fun_mul hQc).fun_mul hw).fun_div (hES R)
    (expectedCharge_pos_of_isPositiveLaw hγ hQ₀ hsub R).ne'

/-- **Reading off by the chart is real-analytic on the strictly positive subcritical laws**
(positive charge). -/
theorem analyticOnNhd_chartInv {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    AnalyticOnNhd ℝ (G.chartInv γ) {Q | G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} :=
  fun _ hQ => analyticAt_chartInv hγ hQ.1 hQ.2

end ExpectedCharge

/-! ### The regularity statement, bundled -/

/-- **Regularity of the solve and of the chart, bundled.** On a productive skeleton, on the open set
of positive charges and positive unnormalised shares: the solve `(γ, m) ↦ Γ̄_{γ,m}` and the chart
`(γ, m) ↦ P_{γ,m}` are `C¹` and real-analytic; at each positive charge the chart is analytic in the
shares and injective on share vectors, and reading off is analytic on the strictly positive
subcritical laws; and at every nonnegative fixed point `Γ`, the tangent map `J = D_Γ` satisfies
`(J·Γ)(R) = Γ(R) − (Γ(R)²/n_R)·Σ_p m_p·γ_p/γ_Γ(p)² < Γ(R)`, `γ_Γ(p)` the charge through the
production `p` at `Γ`, so `ρ(J) < 1` and `I − J` is a unit. -/
theorem solve_regularity [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) :
    ContDiffOn ℝ 1 (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2)
      {q | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} ∧
    AnalyticOnNhd ℝ (fun q : G.ProdFun × G.ProdFun => G.chargedLfp q.1 q.2)
      {q | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} ∧
    ContDiffOn ℝ 1 (fun q : G.ProdFun × G.ProdFun => G.chart q.1 q.2)
      {q | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} ∧
    AnalyticOnNhd ℝ (fun q : G.ProdFun × G.ProdFun => G.chart q.1 q.2)
      {q | G.IsPositiveCharge q.1 ∧ G.IsUnnormalizedShares q.2} ∧
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      AnalyticOnNhd ℝ (G.chart γ) {m | G.IsUnnormalizedShares m} ∧
      Set.InjOn (G.chart γ) {m | G.IsShareVector m} ∧
      AnalyticOnNhd ℝ (G.chartInv γ) {Q | G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q}) ∧
    ∀ γ m : G.ProdFun, G.IsPositiveCharge γ → G.IsUnnormalizedShares m →
      ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ m Γ →
        (∀ R, (G.tangentMap γ m Γ *ᵥ Γ) R =
          Γ R - Γ R ^ 2 / (G.n R : ℝ) *
            ∑ p : G.Production R, m R p * γ R p / (G.prodChargeFun γ Γ R p) ^ 2) ∧
        (∀ R, (G.tangentMap γ m Γ *ᵥ Γ) R < Γ R) ∧
        realRadius (G.tangentMap γ m Γ) < 1 ∧
        IsUnit (1 - G.tangentMap γ m Γ) :=
  ⟨contDiffOn_chargedLfp hG 1, analyticOnNhd_chargedLfp hG,
      contDiffOn_chart hG 1,
    analyticOnNhd_chart hG,
    fun _ hγ => ⟨analyticOnNhd_chart_charge hG hγ, ChargedChartBijection.injOn_chart hG hγ,
      analyticOnNhd_chartInv hγ⟩,
    fun _ _ hγ hm _ hΓ => ⟨tangentMap_mulVec_self hγ hm hΓ, tangentMap_mulVec_self_lt hγ hm hΓ,
      realRadius_tangentMap_lt_one hγ hm hΓ, isUnit_one_sub_tangentMap hγ hm hΓ⟩⟩

end ChargedSolveAnalytic

open Skeleton in
/-- **The derivative of the charged operator at shares in the charge, the shares and the state.** At
a positive charge, positive unnormalised shares and a nonnegative state `y`, the coordinate `R` of
`(γ, m, x) ↦ Φ_{γ,m}(x)` has derivative the sum of the charge differential, the share differential
and the tangent map applied to the state direction. -/
theorem SolveSensitivity.fderiv_chargedPhiAtShares_joint {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {y : V → ℝ} (hy : ∀ (S : V), (0 : ℝ) ≤ y S) (R : V)
    (t : (G.ProdFun × G.ProdFun) × (V → ℝ)) : (fderiv ℝ (fun q ↦
        G.chargedPhiAtShares q.1.1 q.1.2 q.2 R)
    ((γ, m), y) : (G.ProdFun × G.ProdFun) × (V → ℝ) → ℝ) t = G.chargeDifferential γ m y t.1.1 R +
    G.shareDifferential γ m y t.1.2 R + (G.tangentMap γ m y).mulVec t.2 R := by
  have hR := G.n_ne_zero R
  · have hwp : ∀ p : G.Production R, 0 < G.prodCharge γ y p := fun p =>
      ChargedSolveDynamics.prodCharge_pos hγ hy p
    have hD := sum_mul_inv_prodCharge_pos hm hwp
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hcharge : ∀ p : G.Production R, ∃ L : ((G.ProdFun × G.ProdFun) × (V → ℝ)) →L[ℝ] ℝ,
        HasFDerivAt (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => q.1.1 R p) L ((γ, m), y) ∧
        ∀ v : (G.ProdFun × G.ProdFun) × (V → ℝ), L v = v.1.1 R p := fun p =>
      ⟨_, ContinuousLinearMap.hasFDerivAt
        ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
            ((ContinuousLinearMap.fst ℝ G.ProdFun G.ProdFun).comp
              (ContinuousLinearMap.fst ℝ (G.ProdFun × G.ProdFun) (V → ℝ))))), fun _ => rfl⟩
    have hshare : ∀ p : G.Production R, ∃ L : ((G.ProdFun × G.ProdFun) × (V → ℝ)) →L[ℝ] ℝ,
        HasFDerivAt (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => q.1.2 R p) L ((γ, m), y) ∧
        ∀ v : (G.ProdFun × G.ProdFun) × (V → ℝ), L v = v.1.2 R p := fun p =>
      ⟨_, ContinuousLinearMap.hasFDerivAt
        ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
            ((ContinuousLinearMap.snd ℝ G.ProdFun G.ProdFun).comp
              (ContinuousLinearMap.fst ℝ (G.ProdFun × G.ProdFun) (V → ℝ))))), fun _ => rfl⟩
    have hstate : ∀ S : V, ∃ L : ((G.ProdFun × G.ProdFun) × (V → ℝ)) →L[ℝ] ℝ,
        HasFDerivAt (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => q.2 S) L ((γ, m), y) ∧
        ∀ v : (G.ProdFun × G.ProdFun) × (V → ℝ), L v = v.2 S := fun S =>
      ⟨_, ContinuousLinearMap.hasFDerivAt
        ((ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ (G.ProdFun × G.ProdFun) (V → ℝ))), fun _ => rfl⟩
    choose cg hcgd hcga using hcharge
    choose cs hcsd hcsa using hshare
    choose cx hcxd hcxa using hstate
    have hcwd : ∀ p : G.Production R,
        HasFDerivAt (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => G.prodCharge q.1.1 q.2 p)
          (cg p + ∑ S : V, (G.mult R p S : ℝ) • cx S) ((γ, m), y) := by
      intro p
      change HasFDerivAt (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) =>
        q.1.1 R p + ∑ S, (G.mult R p S : ℝ) * q.2 S) _ _
      exact (hcgd p).add (HasFDerivAt.fun_sum fun S _ => (hcxd S).const_mul _)
    have hcwa : ∀ (p : G.Production R) (v : (G.ProdFun × G.ProdFun) × (V → ℝ)),
        (cg p + ∑ S : V, (G.mult R p S : ℝ) • cx S) v
          = v.1.1 R p + ∑ S, (G.mult R p S : ℝ) * v.2 S := by
      intro p v
      simp [hcga, hcxa]
    have hinv : ∀ p : G.Production R,
        HasFDerivAt (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => (G.prodCharge q.1.1 q.2 p)⁻¹)
          ((-(G.prodCharge γ y p ^ 2)⁻¹) • (cg p + ∑ S : V, (G.mult R p S : ℝ) • cx S))
          ((γ, m), y) := fun p =>
      (hasDerivAt_inv (hwp p).ne').comp_hasFDerivAt ((γ, m), y) (hcwd p)
    have hden : HasFDerivAt
        (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) =>
          ∑ p : G.Production R, q.1.2 R p * (G.prodCharge q.1.1 q.2 p)⁻¹)
        (∑ p : G.Production R, (m R p • ((-(G.prodCharge γ y p ^ 2)⁻¹) •
            (cg p + ∑ S : V, (G.mult R p S : ℝ) • cx S))
          + (G.prodCharge γ y p)⁻¹ • cs p)) ((γ, m), y) :=
      HasFDerivAt.fun_sum fun p _ => (hcsd p).mul (hinv p)
    have hPhi := ((hasDerivAt_inv hD.ne').comp_hasFDerivAt ((γ, m), y) hden).const_mul
      (G.n R : ℝ)
    have h1 : (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => G.chargedPhiAtShares q.1.1 q.1.2 q.2 R)
        = fun q => (G.n R : ℝ) * (∑ p : G.Production R, q.1.2 R p * (G.prodCharge q.1.1 q.2 p)⁻¹)⁻¹
            := by
      funext q
      rw [chargedPhiAtShares_apply, div_eq_mul_inv]
    simp only [Function.comp_def] at hPhi
    rw [h1, hPhi.fderiv]
    simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
      smul_eq_mul, hcwa, hcsa, chargeDifferential_apply, chargePartial_apply,
      shareDifferential_apply, sharePartial_apply, Matrix.mulVec, dotProduct, tangentMap_apply,
      chargedPhiAtShares_apply]
    have key : ∀ mq wq aq cq bq : ℝ, wq ≠ 0 →
        (G.n R : ℝ) * (-((∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) ^ 2)⁻¹) *
            (mq * (-(wq ^ 2)⁻¹ * (aq + bq)) + wq⁻¹ * cq)
          = ((G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) ^ 2 * mq /
              ((G.n R : ℝ) * wq ^ 2) * aq
            + -(((G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) ^ 2 /
                ((G.n R : ℝ) * wq)) * cq
            + ((G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) ^ 2 / (G.n R : ℝ)
                *
                (mq / wq ^ 2 * bq) := by
      intro mq wq aq cq bq hwq
      have hD0 : (∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) ≠ 0 := hD.ne'
      field_simp
      ring
    have h3 : ∑ S, (((G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) ^ 2 /
          (G.n R : ℝ) * ∑ p : G.Production R, m R p * (G.mult R p S : ℝ) / G.prodCharge γ y p ^ 2)
              * t.2 S
        = ∑ p : G.Production R,
            ((G.n R : ℝ) / ∑ p : G.Production R, m R p * (G.prodCharge γ y p)⁻¹) ^ 2 / (G.n R : ℝ) *
              (m R p / G.prodCharge γ y p ^ 2 * ∑ S, (G.mult R p S : ℝ) * t.2 S) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
    rw [h3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc]
    exact key (m R x) (G.prodCharge γ y x) (t.1.1 R x) (t.1.2 R x)
      (∑ S, (G.mult R x S : ℝ) * t.2 S) (hwp x).ne'

/-- **The charged operator at shares is analytic in the state** at every nonnegative state, on a
skeleton, at a positive charge and positive unnormalised shares. -/
theorem Skeleton.analyticAt_chargedPhiAtShares {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {y : V → ℝ}
    (hy : ∀ (S : V), (0 : ℝ) ≤ y S) :
    AnalyticAt ℝ (G.chargedPhiAtShares γ m) y := by
  refine analyticAt_pi_iff.mpr fun R => ?_
  have hjoint := ChargedSolveAnalytic.analyticAt_chargedPhiAtShares_apply (G := G)
    (q₀ := ((γ, m), y)) (fun _ p => prodCharge_pos_of_pos_charge hγ hy p) hm R
  exact hjoint.comp (AnalyticAt.prod (analyticAt_const (v := ((γ, m) : G.ProdFun × G.ProdFun)))
    analyticAt_id)

/-- **The charged operator at shares is smooth of every order in the state** (`C^ω`) at every
nonnegative state, on a skeleton, at a positive charge and positive unnormalised
shares. -/
theorem Skeleton.contDiffAt_chargedPhiAtShares {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {y : V → ℝ}
    (hy : ∀ (S : V), (0 : ℝ) ≤ y S) :
    ContDiffAt ℝ ⊤ (G.chargedPhiAtShares γ m) y :=
  (analyticAt_chargedPhiAtShares hγ hm hy).contDiffAt

end PricedGrammars
