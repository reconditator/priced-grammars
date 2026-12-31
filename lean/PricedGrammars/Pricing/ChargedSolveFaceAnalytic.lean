/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PricedGrammars.Classical.Calculus.RowFunctionals
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.MaskShares
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargeDerivative
import PricedGrammars.Classical.Calculus.ImplicitAnalytic
import PricedGrammars.Classical.LinearAlgebra.MulVecLinInvertible
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# The charged solve and the chart extend analytically across a productive closed face

At a closed share vector `m^cl` (nonnegative, summing to `n_R` at every rule) some shares
vanish, and the analyticity of the solve `Γ̄_{γ,m} = chargedLfp γ m` and of the
chart `P_{γ,m} = chart γ m` (which asks for positive unnormalised shares) does not apply. This file
shows that
the implicit function theorem still applies at `(γ₀, m^cl)` when the support of `m^cl` spans a
productive face: the charged operator at shares stays analytic jointly in the charge, the shares
and the state wherever every rule keeps a positive share, the tangent map `D_{Γ̄}` at the
face's fixed point maps `Γ̄` strictly below itself, so `ρ(D_{Γ̄}) < 1` and `I − D_{Γ̄}` is
invertible, and the analytic branch produced near `(γ₀, m^cl)` is the solve at every nearby positive
charge with positive unnormalised shares or a closed share vector, by uniqueness of the nonnegative
fixed point.

## Main results

* `ChargedSolveFaceAnalytic.sum_mul_inv_prodCharge_pos_of_nonneg` — the harmonic denominator
  `Σ_p m_p·γ_x(p)⁻¹` is positive at nonnegative unnormalised shares with one positive share at the
  rule and positive production charges.
* `ChargedSolveFaceAnalytic.tangentMap_mulVec_self_of_nonneg`,
  `ChargedSolveFaceAnalytic.tangentMap_mulVec_self_lt_of_nonneg` — at a positive charge,
  nonnegative unnormalised shares with a positive share at every rule and a nonnegative fixed
  point `Γ̄`: `(D_{Γ̄}·Γ̄)(R) = Γ̄(R) − (Γ̄(R)²/n_R)·Σ_p m_p·γ_p/γ_{Γ̄}(p)²`, which is `< Γ̄(R)` at
  every rule.
* `ChargedSolveFaceAnalytic.realRadius_tangentMap_lt_one_of_nonneg` — `ρ(D_{Γ̄}) < 1` under the same
  hypotheses.
* `ChargedSolveFaceAnalytic.hasFDerivAt_chargedPhiAtShares_apply_of_nonneg`,
  `ChargedSolveFaceAnalytic.hasFDerivAt_residual_of_nonneg` — `D_x` is the derivative of the
  operator in the state at every nonnegative state, at a positive charge and such shares.
* `ChargedSolveFaceAnalytic.hasFDerivAt_chargedPhiAtShares_apply_of_prodCharge_pos` — the same
  derivative at every state where all production charges are positive, whatever the signs of the
  charge and of the state.
* `ChargedSolveFaceAnalytic.analyticAt_chargedPhiAtShares_apply_of_nonneg`,
  `ChargedSolveFaceAnalytic.analyticAt_residual_of_nonneg` — joint analyticity of the operator at a
  point with positive production charges and nonnegative shares positive somewhere at every rule.
* `ChargedSolveFaceAnalytic.solve_face_regularity` — on a skeleton, at a positive
  charge `γ₀` and a closed share vector `m^cl` whose support spans a productive face:
  `ρ(D_{Γ̄}) < 1` at `Γ̄ = Γ̄_{γ₀,m^cl}`, and one analytic map near `(γ₀, m^cl)` equals the solve
  (another the chart) at every nearby positive charge with positive unnormalised shares or a closed
  share vector, taking at `(γ₀, m^cl)` the face's own solve and the face's pricing output extended
  by zero.

## Modeling decisions

* **The face hypothesis on the shares** is "nonnegative, with a positive share at every rule" in the
  operator-level lemmas; a closed share vector has it on a skeleton, since its shares sum to
  `n_R > 0`. It is exactly what keeps the harmonic denominator of the operator away from zero, which
  is all the analytic and differential statements use.
* **One analytic map, two readings.** The extension of the solve is the implicit branch `ψ` of
  `x − Φ_{γ,m}(x) = 0` at `((γ₀, m^cl), Γ̄_{γ₀,m^cl})`; the extension of the chart is the pricing
  output `m_p·ψ(R)/(n_R·γ_ψ(p))` read along it. "Equal near `(γ₀, m^cl)`" is an eventual statement
  in the neighbourhood filter, restricted to positive charges with positive unnormalised shares or a
  closed share vector; off these the operator's fixed point is not identified with the solve.
* **Branch identification.** At positive unnormalised shares the branch is the solve by uniqueness
  of the nonnegative fixed point; at a nearby closed share vector the branch is a nonnegative fixed
  point, which forces that vector's face productive and is then the unique one.
* **The face values.** At `(γ₀, m^cl)` the solve and the chart are the face's from-zero solve and
  the face's pricing output extended by zero
  (`maskChargedLfp_faceShares_eq_chargedLfp`, `maskLaw_faceShares_eq_chart`).

## Scope

Every result assumes a positive charge or, for the harmonic denominator and the joint analyticity,
positive production charges. The extension is local: only analyticity at the single point
`(γ₀, m^cl)` is asserted, with no radius. At a face whose support is not productive nothing is
claimed here (the solve diverges there). The branch is identified with the solve only at positive
unnormalised shares and at closed share vectors, not at other nonnegative unnormalised shares near
the face. No derivative of the solve is computed in closed form. No probability row is formed; laws
appear only as outputs of the pricing.
-/

@[expose] public section

open Matrix Filter
open scoped BigOperators Topology

namespace PricedGrammars

namespace ChargedSolveFaceAnalytic

open Skeleton ChargedSolveAnalytic

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The harmonic denominator is positive at nonnegative unnormalised shares** with a positive
share at the rule `R` and positive production charges. -/
theorem sum_mul_inv_prodCharge_pos_of_nonneg {γ m : G.ProdFun} {x : V → ℝ}
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) {R : V} (hR : ∃ p : G.Production R, 0 < m R p)
    (hw : ∀ p : G.Production R, 0 < G.prodCharge γ x p) :
    0 < ∑ p : G.Production R, m R p * (G.prodCharge γ x p)⁻¹ := by
  obtain ⟨q, hq⟩ := hR
  exact lt_of_lt_of_le (mul_pos hq (inv_pos.2 (hw q)))
    (Finset.single_le_sum (f := fun p => m R p * (G.prodCharge γ x p)⁻¹)
      (fun p _ => mul_nonneg (hm R p) (inv_nonneg.2 (hw p).le)) (Finset.mem_univ q))

/-- **A nonnegative fixed point is positive at a rule** keeping a positive share, at a
positive charge and nonnegative unnormalised shares. -/
theorem fixedPoint_pos_of_nonneg {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R (p : G.Production R),
        0 ≤ m R p) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {R : V}
    (hRm : ∃ p : G.Production R, 0 < m R p) : 0 < Γ R := by
  have hD := sum_mul_inv_prodCharge_pos_of_nonneg hm hRm fun p =>
    ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p
  rw [← hΓ.2 R, chargedPhiAtShares_apply]
  exact div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))) hD

/-- **The tangent map tested against the fixed point, at nonnegative unnormalised shares**: at a
positive charge, nonnegative unnormalised shares with a positive share at every rule and a
nonnegative fixed point `Γ`, `(D_Γ·Γ)(R) = Γ(R) − (Γ(R)²/n_R)·Σ_p m_p·γ_p/γ_Γ(p)²` at every rule,
`γ_Γ(p)` the charge through the production `p` at `Γ`. -/
theorem tangentMap_mulVec_self_of_nonneg {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (hlive : ∀ R, ∃ p : G.Production R, 0
        < m R p)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    (G.tangentMap γ m Γ *ᵥ Γ) R =
      Γ R - Γ R ^ 2 / (G.n R : ℝ) *
        ∑ p : G.Production R, m R p * γ R p / (G.prodChargeFun γ Γ R p) ^ 2 := by
  have hwp : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
    ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p
  have hD := sum_mul_inv_prodCharge_pos_of_nonneg hm (hlive R) hwp
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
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

/-- **The fixed point is a strict test vector for the tangent map, at nonnegative unnormalised
shares**: on a skeleton, at a positive charge, nonnegative unnormalised shares with a
positive share at every rule and a nonnegative fixed point `Γ`, `(D_Γ·Γ)(R) < Γ(R)` at every
rule. -/
theorem tangentMap_mulVec_self_lt_of_nonneg {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hlive : ∀ R, ∃ p : G.Production R, 0 < m R p) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) : (G.tangentMap γ m Γ *ᵥ Γ) R < Γ R := by
  rw [tangentMap_mulVec_self_of_nonneg hγ hm hlive hΓ]
  have hΓR := fixedPoint_pos_of_nonneg hγ hm hΓ (hlive R)
  obtain ⟨q, hq⟩ := hlive R
  have hwp : ∀ p : G.Production R, 0 < G.prodChargeFun γ Γ R p := fun p =>
    ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p
  have hsum : 0 < ∑ p : G.Production R, m R p * γ R p / (G.prodChargeFun γ Γ R p) ^ 2 :=
    lt_of_lt_of_le (div_pos (mul_pos hq (hγ R q)) (pow_pos (hwp q) 2))
      (Finset.single_le_sum (f := fun p => m R p * γ R p / (G.prodChargeFun γ Γ R p) ^ 2)
        (fun p _ => div_nonneg (mul_nonneg (hm R p) (hγ R p).le) (sq_nonneg _))
        (Finset.mem_univ q))
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have := mul_pos (div_pos (pow_pos hΓR 2) hn) hsum
  linarith

/-- **The tangent map at a fixed point is strictly subcritical at nonnegative unnormalised shares**:
on a skeleton, at a positive charge, nonnegative unnormalised shares with a positive
share at every rule and a nonnegative fixed point `Γ`, `ρ(D_Γ) < 1`. -/
theorem realRadius_tangentMap_lt_one_of_nonneg [DecidableEq V]
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hlive : ∀ R, ∃ p : G.Production R, 0 < m R p) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) : realRadius (G.tangentMap γ m Γ) < 1 := by
  refine ENNReal.toReal_lt_of_lt_ofReal ?_
  rw [ENNReal.ofReal_one]
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [spectralRadius, spectrum.of_subsingleton]
    simp
  · refine Matrix.spectralRadius_lt_one_of_pow_mulVec_lt (d := Γ) (K := 1)
      (tangentMap_nonneg hm Γ)
      (fun R => fixedPoint_pos_of_nonneg hγ hm hΓ (hlive R)) one_pos
      fun R => ?_
    rw [pow_one]
    exact tangentMap_mulVec_self_lt_of_nonneg hγ hm hlive hΓ R

/-- **The tangent map is the derivative of the operator in the state, row by row, at nonnegative
unnormalised shares**: at a positive charge, nonnegative unnormalised shares with a positive share
at every rule and a nonnegative state `x`, the coordinate `R` of `Φ_{γ,m}` has derivative
`D_x(R, ·)`. -/
theorem hasFDerivAt_chargedPhiAtShares_apply_of_nonneg {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (hlive : ∀ R, ∃ p : G.Production R, 0
        < m R p)
    {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    HasFDerivAt (fun y : V → ℝ =>
        G.chargedPhiAtShares γ m y R) (rowCLM (G.tangentMap γ m x R)) x := by
  have hwp : ∀ p : G.Production R, 0 < G.prodCharge γ x p := fun p =>
    ChargedSolveDynamics.prodCharge_pos hγ hx p
  have hD := sum_mul_inv_prodCharge_pos_of_nonneg hm (hlive R) hwp
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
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

/-- **The tangent map is the derivative of the operator wherever every production charge is
positive**: for any charge `γ` and any state `x` with `γ_x(p) > 0` at every production, and
nonnegative unnormalised shares with a positive share at every rule, the coordinate `R` of
`Φ_{γ,m}` has derivative `D_x(R, ·)` at `x`. Neither `γ` nor `x` need be nonnegative. -/
theorem hasFDerivAt_chargedPhiAtShares_apply_of_prodCharge_pos {γ m : G.ProdFun}
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) (hlive : ∀ R, ∃ p : G.Production R, 0 < m R p)
    {x : V → ℝ} (hx : ∀ R (p : G.Production R), 0 < G.prodCharge γ x p) (R : V) :
    HasFDerivAt (fun y : V → ℝ => G.chargedPhiAtShares γ m y R)
      (rowCLM (G.tangentMap γ m x R)) x := by
  have hs : ∀ (y : V → ℝ) (R' : V) (p : G.Production R'),
      G.prodCharge (G.prodChargeFun γ x) (y - x) p = G.prodCharge γ y p := fun y R' p => by
    simp only [prodCharge, prodChargeFun_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have h0 := hasFDerivAt_chargedPhiAtShares_apply_of_nonneg (γ := G.prodChargeFun γ x) (m := m)
    (fun R' p => hx R' p) hm hlive (x := x - x) (fun S => by simp) R
  have hφ : ∀ y : V → ℝ, G.chargedPhiAtShares (G.prodChargeFun γ x) m (y - x) R
      = G.chargedPhiAtShares γ m y R := fun y => by
    simp only [chargedPhiAtShares_apply, hs y R]
  have hT : G.tangentMap (G.prodChargeFun γ x) m (x - x) R = G.tangentMap γ m x R := by
    funext S
    simp only [tangentMap_apply, hs x R, hφ x]
  rw [hT] at h0
  have h1 := h0.comp (f := fun y : V → ℝ => y - x) x ((hasFDerivAt_id x).sub_const x)
  rw [ContinuousLinearMap.comp_id] at h1
  exact h1.congr_of_eventuallyEq (.of_forall fun y => (hφ y).symm)

/-- **The residual `y ↦ y − Φ_{γ,m}(y)` has derivative `I − D_x` at nonnegative unnormalised
shares** with a positive share at every rule, at a nonnegative state and a positive charge. -/
theorem hasFDerivAt_residual_of_nonneg [DecidableEq V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : ∀ R (p : G.Production R), 0 ≤ m R p)
    (hlive : ∀ R, ∃ p : G.Production R, 0 < m R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) :
    HasFDerivAt (fun y : V → ℝ => y - G.chargedPhiAtShares γ m y)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (1 - G.tangentMap γ m x))) x := by
  rw [Matrix.toCLM_mulVecLin_one_sub]
  refine (hasFDerivAt_id x).sub (hasFDerivAt_pi'' fun R => ?_)
  rw [projComp_mulVecLin]
  exact hasFDerivAt_chargedPhiAtShares_apply_of_nonneg hγ hm hlive hx R

/-- **The operator is jointly analytic at nonnegative shares**: on a skeleton, at a
point with positive production charges and nonnegative shares keeping a positive share at every
rule. -/
theorem analyticAt_chargedPhiAtShares_apply_of_nonneg
    {q₀ : (G.ProdFun × G.ProdFun) × (V → ℝ)}
    (hw : ∀ R (p : G.Production R), 0 < G.prodCharge q₀.1.1 q₀.2 p)
    (hm : ∀ R (p : G.Production R), 0 ≤ q₀.1.2 R p)
    (hlive : ∀ R, ∃ p : G.Production R, 0 < q₀.1.2 R p) (R : V) :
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
    (sum_mul_inv_prodCharge_pos_of_nonneg hm (hlive R) (hw R)).ne'

/-- **The residual is jointly analytic at nonnegative shares** (positive production
charges, nonnegative shares keeping a positive share at every rule). -/
theorem analyticAt_residual_of_nonneg {q₀ : (G.ProdFun × G.ProdFun) × (V → ℝ)}
    (hw : ∀ R (p : G.Production R), 0 < G.prodCharge q₀.1.1 q₀.2 p)
    (hm : ∀ R (p : G.Production R), 0 ≤ q₀.1.2 R p)
    (hlive : ∀ R, ∃ p : G.Production R, 0 < q₀.1.2 R p) :
    AnalyticAt ℝ
      (fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) =>
          q.2 - G.chargedPhiAtShares q.1.1 q.1.2 q.2) q₀ :=
  analyticAt_pi_iff.mpr fun R =>
    (analyticAt_state_coord R q₀).fun_sub (analyticAt_chargedPhiAtShares_apply_of_nonneg
        hw hm hlive R)

/-- **The solve and the chart extend analytically across a productive closed face.** On a
skeleton, at a positive charge `γ₀` and a closed share vector `m^cl` whose support
spans a productive face: the tangent map at `Γ̄ = Γ̄_{γ₀,m^cl}` has `ρ(D_{Γ̄}) < 1`, and there are
maps `F`, `P` analytic at `(γ₀, m^cl)` taking there the face's solve and the face's pricing output
extended by zero, which near `(γ₀, m^cl)` equal the solve and the chart at every positive charge
with positive unnormalised shares or a closed share vector. Route: the analytic implicit function
theorem, with the branch identified by uniqueness of the nonnegative fixed point. -/
theorem solve_face_regularity [DecidableEq V] (G : Skeleton V)
    (γ₀ mbar : G.ProdFun) (hγ : G.IsPositiveCharge γ₀) (hmbar : G.IsClosedShare mbar)
    (hface : (G.maskSub hmbar.support).Productive) :
    realRadius (G.tangentMap γ₀ mbar (G.chargedLfp γ₀ mbar)) < 1 ∧
    ∃ F : G.ProdFun × G.ProdFun → (V → ℝ), ∃ P : G.ProdFun × G.ProdFun → G.ProdFun,
      AnalyticAt ℝ F (γ₀, mbar) ∧ AnalyticAt ℝ P (γ₀, mbar) ∧
      F (γ₀, mbar) = G.maskChargedLfp γ₀ hmbar.support
          (G.faceShares mbar hmbar.2.isKeptSet_supportMask) ∧
      P (γ₀, mbar) = G.maskLaw γ₀ hmbar.support
          (G.faceShares mbar hmbar.2.isKeptSet_supportMask) ∧
      ∀ᶠ q in 𝓝 (γ₀, mbar), G.IsPositiveCharge q.1 →
        (G.IsUnnormalizedShares q.2 ∨ G.IsClosedShare q.2) →
          F q = G.chargedLfp q.1 q.2 ∧ P q = G.chart q.1 q.2 := by
  set Γ₀ := G.chargedLfp γ₀ mbar with hΓ₀def
  have hΓ₀ : G.IsNonnegFixedPoint γ₀ mbar Γ₀ :=
    G.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ₀ hγ mbar hmbar hface
  have hlive : ∀ R, ∃ p : G.Production R, 0 < mbar R p := fun R => by
    obtain ⟨p, hp⟩ := IsClosedShare.supportMask_nonempty G hmbar
    exact ⟨p, (G.mem_supportMask mbar p).1 hp⟩
  have hρ := realRadius_tangentMap_lt_one_of_nonneg hγ hmbar.1 hlive hΓ₀
  have hΓ₀pos : ∀ S, 0 < Γ₀ S := fun S =>
    fixedPoint_pos_of_nonneg hγ hmbar.1 hΓ₀ (hlive S)
  have hw₀ : ∀ R (p : G.Production R), 0 < G.prodCharge γ₀ Γ₀ p := fun R p =>
    ChargedSolveDynamics.prodCharge_pos hγ hΓ₀.1 p
  obtain ⟨ψ, hψa, hψ0, hψsol, -⟩ :=
    AnalyticAt.exists_implicitFunction
      (f := fun q : (G.ProdFun × G.ProdFun) × (V → ℝ) => q.2 - G.chargedPhiAtShares q.1.1 q.1.2 q.2)
      (u := ((γ₀, mbar), Γ₀))
      (analyticAt_residual_of_nonneg hw₀ hmbar.1 hlive)
      (hasFDerivAt_residual_of_nonneg hγ hmbar.1 hlive hΓ₀.1)
      (Matrix.isInvertible_mulVecLin (isUnit_det_one_sub_tangentMap hρ))
  have hψS : ∀ S, AnalyticAt ℝ (fun q : G.ProdFun × G.ProdFun => ψ q S) (γ₀, mbar) := fun S =>
    ((ContinuousLinearMap.proj S : (V → ℝ) →L[ℝ] ℝ).analyticAt _).comp hψa
  have hψpos : ∀ᶠ q in 𝓝 (γ₀, mbar), ∀ S, 0 < ψ q S := by
    rw [Filter.eventually_all]
    intro S
    have h0 : 0 < ψ (γ₀, mbar) S := by
      rw [hψ0]
      exact hΓ₀pos S
    exact (hψS S).continuousAt.eventually (lt_mem_nhds h0)
  refine ⟨hρ, ψ, fun q => G.pricingOutput q.1 q.2 (ψ q), hψa, ?_, ?_, ?_, ?_⟩
  · refine analyticAt_pi_iff.mpr fun R => analyticAt_pi_iff.mpr fun p => ?_
    have hγc : AnalyticAt ℝ (fun q : G.ProdFun × G.ProdFun => q.1 R p) (γ₀, mbar) :=
      ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
          (ContinuousLinearMap.fst ℝ G.ProdFun G.ProdFun))).analyticAt _
    have hmc : AnalyticAt ℝ (fun q : G.ProdFun × G.ProdFun => q.2 R p) (γ₀, mbar) :=
      ((ContinuousLinearMap.proj p : (G.Production R → ℝ) →L[ℝ] ℝ).comp
        ((ContinuousLinearMap.proj R : G.ProdFun →L[ℝ] (G.Production R → ℝ)).comp
          (ContinuousLinearMap.snd ℝ G.ProdFun G.ProdFun))).analyticAt _
    have hcond : AnalyticAt ℝ
        (fun q : G.ProdFun × G.ProdFun => G.prodCharge q.1 (ψ q) p) (γ₀, mbar) :=
      hγc.fun_add (Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.fun_mul (hψS S))
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    have hc0 : G.prodCharge γ₀ (ψ (γ₀, mbar)) p ≠ 0 := by
      rw [hψ0]
      exact (hw₀ R p).ne'
    exact (hmc.fun_mul (hψS R)).fun_div (analyticAt_const.fun_mul hcond) (mul_ne_zero hn hc0)
  · rw [hψ0, G.maskChargedLfp_faceShares_eq_chargedLfp γ₀ mbar _ hmbar.1]
  · change G.pricingOutput γ₀ mbar (ψ (γ₀, mbar)) = _
    rw [hψ0, G.maskLaw_faceShares_eq_chart γ₀ mbar _ hmbar.1, chart_eq]
  · filter_upwards [hψpos, hψsol] with q hqψ hqsol hq1 hq2
    have hfix : G.IsNonnegFixedPoint q.1 q.2 (ψ q) := by
      refine ⟨fun S => (hqψ S).le, fun R => ?_⟩
      have h := congrFun hqsol R
      simp only [Pi.sub_apply] at h
      rw [hΓ₀.2 R, sub_self] at h
      linarith
    have hsolve : G.chargedLfp q.1 q.2 = ψ q := by
      rcases hq2 with hm | hm
      · exact ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hq1
          hm hfix
      · exact G.chargedLfp_eq_of_isNonnegFixedPoint_of_isClosedShare q.1 hq1 q.2 hm
          (G.productive_maskSub_of_isNonnegFixedPoint q.1 hq1 q.2 hm hfix) hfix
    exact ⟨hsolve.symm, by rw [chart_eq, hsolve]⟩

end ChargedSolveFaceAnalytic

end PricedGrammars
