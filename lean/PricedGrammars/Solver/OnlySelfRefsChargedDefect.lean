/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.CertificateFrameShares
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.ChargedOneBitEnvelope
import PricedGrammars.Solver.TangentCalculus
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# The depth-one defect at a rule that references only itself, at a general charge and shares

At a positive charge `γ`, unnormalised shares `m`, a nonnegative fixed point `Γ̄` and a
supersolution `x`, the depth-one defect `Ψ_def = Ψ₂ − e_x − D_xΨ₂` (`chargedDepthOneDefect`)
measures how far the certificate profile `Ψ₂` is from feasible at depth one. At a rule `R` every
production of which references only `R` (with any multiplicity) or nothing, the row of `D_x` at `R`
is carried by its diagonal entry, the operator at `R` reads only `x R`, and the defect is
`(1 − D_x[R,R])·Ψ₂(R) − e_x(R)`. This file proves its sign there.

## Main results

* `prodCharge_of_onlySelfRefs`, `chargedPhiAtShares_eq_of_onlySelfRefs`,
  `tangentMap_mulVec_of_onlySelfRefs` — the operator, the production charge and the tangent action
  at such a rule read only the entry at `R`.
* `chargedDepthOneDefect_eq_of_onlySelfRefs` — `Ψ_def(R) = (1 − D_x[R,R])·Ψ₂(R) − e_x(R)`.
* `residual_eq_mul_sub_newtonStep_of_onlySelfRefs` — `e_x(R) = (1 − D_x[R,R])·(x R − x⁺ R)`, where
  `I − D_x` is invertible.
* `chargedDepthOneDefect_nonpos_of_onlySelfRefs` — `Ψ_def(R) ≤ 0` at every supersolution.
* `chargedDepthOneDefect_neg_of_onlySelfRefs` — `Ψ_def(R) < 0` once `ξ^rel_∞ > 0`, `ξ^rel_R =
  ξ^rel_∞` and some production of `R` references `R`.
* `chargedDepthOneDefect_eq_zero_of_terminal`, `chargedDepthOneDefect_eq_zero_of_eq` — the
  defect vanishes at a rule whose productions are all terminal, and where `x R = Γ̄ R`.
* `exists_isSupersolution_errorNorm_eq_of_ne` — with a second rule, every scale `μ > 0` is the
  error norm of a supersolution equal to `Γ̄` at `R`.

## Modeling decisions

* The row condition is `∀ p S, G.mult R p S ≠ 0 → S = R`, what the proof consumes.
* The charge, the unnormalised shares and the supersolution are general: the proof reads the
  operator only through the tangent envelope (`chargedPhiAtShares_eq_add_mulVec_sub_remainder`), the
  tangent affine map, and the one-bit bound on the Newton step.

## Scope

Only depth one, only at a rule of the stated shape. At a rule that references other rules nothing
here bounds the depth-one defect.
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### A rule that references only itself -/

/-- At a rule whose productions reference only that rule or nothing, the production charge of a
production reads only the state at that rule. -/
theorem prodCharge_of_onlySelfRefs (γ : G.ProdFun) (x : V → ℝ) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) (p : G.Production R) :
    G.prodCharge γ x p = γ R p + (G.mult R p R : ℝ) * x R := by
  unfold prodCharge
  rw [Finset.sum_eq_single R]
  · intro S _ hS
    have h0 : G.mult R p S = 0 := by
      by_contra h
      exact hS (hR p S h)
    simp [h0]
  · simp

/-- At a rule whose productions reference only that rule or nothing, the charged operator at
that rule reads only the state at that rule. -/
theorem chargedPhiAtShares_eq_of_onlySelfRefs (γ m : G.ProdFun) {x y : V → ℝ} {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R)
    (hxy : ∀ p : G.Production R, (G.mult R p R : ℝ) * x R = (G.mult R p R : ℝ) * y R) :
    G.chargedPhiAtShares γ m x R = G.chargedPhiAtShares γ m y R := by
  unfold chargedPhiAtShares
  simp only [prodCharge_of_onlySelfRefs γ _ hR, hxy]

/-- At a rule whose productions reference only that rule or nothing, the off-diagonal entries of
the tangent map in its row vanish. -/
theorem tangentMap_apply_of_onlySelfRefs_of_ne (γ m : G.ProdFun) (x : V → ℝ) {R S : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) (hS : S ≠ R) :
    G.tangentMap γ m x R S = 0 := by
  have h0 : ∀ p : G.Production R, G.mult R p S = 0 := fun p => by
    by_contra h
    exact hS (hR p S h)
  simp [tangentMap_apply, h0]

/-- At a rule whose productions reference only that rule or nothing, the tangent action at that
rule is the diagonal entry times the entry at that rule. -/
theorem tangentMap_mulVec_of_onlySelfRefs (γ m : G.ProdFun) (x v : V → ℝ) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    (G.tangentMap γ m x *ᵥ v) R = G.tangentMap γ m x R R * v R := by
  rw [mulVec, dotProduct, Finset.sum_eq_single R]
  · intro S _ hS
    rw [tangentMap_apply_of_onlySelfRefs_of_ne γ m x hR hS, zero_mul]
  · simp

/-- **The defect at a rule that references only itself**:
`Ψ_def(R) = (1 − D_x[R,R])·Ψ₂(R) − e_x(R)`, with `Ψ_def` the depth-one defect, `Ψ₂` the certificate
profile, and `D_x` the tangent map and `e_x` the residual at the state `x`. -/
theorem chargedDepthOneDefect_eq_of_onlySelfRefs (γ m : G.ProdFun) (Γ x : V → ℝ) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    G.chargedDepthOneDefect γ m Γ x R =
      (1 - G.tangentMap γ m x R R) * G.chargedCertProfile γ m Γ x R - G.residual γ m x R := by
  rw [chargedDepthOneDefect_apply, tangentMap_mulVec_of_onlySelfRefs γ m x _ hR]
  ring

/-- At a rule that references only itself the certificate profile is
`max(ξ − ξ^rel_∞·Γ/2, (1 − J[R,R])·ξ, 0)`, with `ξ = x − Γ` the error, `ξ^rel_∞` the error norm and
`J` the tangent map at `Γ`. -/
theorem chargedCertProfile_eq_of_onlySelfRefs (γ m : G.ProdFun) (Γ x : V → ℝ) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    G.chargedCertProfile γ m Γ x R = max (x R - Γ R - errorNorm Γ x * Γ R / 2)
      (max ((1 - G.tangentMap γ m Γ R R) * (x R - Γ R)) 0) := by
  rw [chargedCertProfile_apply, tangentMap_mulVec_of_onlySelfRefs γ m Γ _ hR]
  congr 2
  simp only [errorVec_apply]
  ring

/-- At a rule that references only itself and a state where `I − D_x` is invertible,
`e_x(R) = (1 − D_x[R,R])·(x R − x⁺ R)`.
-/
theorem residual_eq_mul_sub_newtonStep_of_onlySelfRefs [DecidableEq V] {γ m : G.ProdFun}
    {x : V → ℝ}
    (hdet : IsUnit (1 - G.tangentMap γ m x).det) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    G.residual γ m x R =
      (1 - G.tangentMap γ m x R R) * (x R - G.newtonStep γ m x R) := by
  have hN := congrFun (G.newtonStep_eq_tangentAffine hdet) R
  have hP := congrFun (tangentAffine_self γ m x) R
  rw [tangentAffine_eq, Pi.add_apply, tangentMap_mulVec_of_onlySelfRefs γ m x _ hR] at hN hP
  rw [residual_apply, ← hP]
  linear_combination hN

/-- At a rule that references only itself, against a nonnegative fixed point and a nonnegative
state, `(1 − J[R,R])·(x R − Γ R) ≤ e_x(R)`, with `J` the tangent map at the fixed point `Γ` and
`e_x` the residual at the state `x`. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem mul_sub_le_residual_of_onlySelfRefs {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    (hx : ∀ S, 0 ≤ x S) {R : V} (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    (1 - G.tangentMap γ m Γ R R) * (x R - Γ R) ≤ G.residual γ m x R := by
  have h := congrFun (chargedPhiAtShares_eq_add_mulVec_sub_remainder hγ hm hΓ hx) R
  rw [Pi.sub_apply, Pi.add_apply, tangentMap_mulVec_of_onlySelfRefs γ m Γ _ hR, Pi.sub_apply] at h
  have hrem := remainder_nonneg (fun R p => (hγ R p).le) (fun R p => (hm R p).le) Γ hx R
  rw [residual_apply, h]
  nlinarith

/-- The diagonal entry of the tangent map at a nonnegative fixed point is below one at a rule that
references only itself. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem tangentMap_self_lt_one_of_onlySelfRefs {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    G.tangentMap γ m Γ R R < 1 := by
  have h := ChargedSolveAnalytic.tangentMap_mulVec_self_lt hγ hm hΓ R
  rw [tangentMap_mulVec_of_onlySelfRefs γ m Γ _ hR] at h
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  by_contra hc
  nlinarith

/-- At a positive charge and positive unnormalised shares, the diagonal entry of the tangent map is
positive at a nonnegative state above a nonnegative fixed point, at a rule some production of which
references it. -/
theorem tangentMap_self_pos_of_mult {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hΓx : ∀ S, Γ S ≤ x S) {R : V}
    (hself : ∃ p : G.Production R, G.mult R p R ≠ 0) :
    0 < G.tangentMap γ m x R R := by
  obtain ⟨p₀, hp₀⟩ := hself
  have hx : ∀ S, 0 ≤ x S := fun S => (hΓ.1 S).trans (hΓx S)
  have hΦ : 0 < G.chargedPhiAtShares γ m x R :=
    chargedPhiAtShares_pos hm fun p => ChargedSolveDynamics.prodCharge_pos hγ hx p
  have hn : (0 : ℝ) < (G.n R : ℝ) := by
    have := G.n_ne_zero R
    exact_mod_cast Nat.pos_of_ne_zero this
  rw [tangentMap_apply]
  refine mul_pos (div_pos (pow_pos hΦ 2) hn)
    (Finset.sum_pos' (fun p _ => ?_) ⟨p₀, Finset.mem_univ _, ?_⟩)
  · exact div_nonneg (mul_nonneg (hm R p).le (Nat.cast_nonneg _)) (sq_nonneg _)
  · have hc := ChargedSolveDynamics.prodCharge_pos hγ hx p₀
    have hmult : (0 : ℝ) < (G.mult R p₀ R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp₀
    exact div_pos (mul_pos (hm R p₀) hmult) (pow_pos hc 2)

/-! ### The sign of the defect -/

/-- The three facts about the Newton step at a rule `R` that references only itself: `x⁺ R ≤ x R`,
`e_x(R) = (1 − D_x[R,R])·(x R − x⁺ R)` and `x⁺ R − Γ R ≤ (ξ^rel_∞)²/(2ξ^rel_∞+1)·Γ R`, with `x⁺` the
Newton step, `D_x` the tangent map and `e_x` the residual at the state `x`, and `ξ^rel_∞` the error
norm. Here `γ` is a positive charge, `m` unnormalised shares, `Γ` a nonnegative fixed point and `x`
a supersolution. -/
theorem newtonStep_facts_of_onlySelfRefs [DecidableEq V] {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSupersolution γ m x) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    G.newtonStep γ m x R ≤ x R ∧
      G.residual γ m x R = (1 - G.tangentMap γ m x R R) * (x R - G.newtonStep γ m x R) ∧
      G.newtonStep γ m x R - Γ R ≤
        errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) * Γ R := by
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  refine ⟨newtonStep_le_self hm hx hρ R,
    residual_eq_mul_sub_newtonStep_of_onlySelfRefs (isUnit_det_one_sub_tangentMap hρ) hR,
    ?_⟩
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hab := abs_le_weightedSupNorm_mul Γ (errorVec Γ (G.newtonStep γ m x)) hΓR
  rw [← errorNorm_eq, errorVec_apply] at hab
  have hone := (errorNorm_newtonStep_le_and_le_min hγ hm hΓ hx).1
  calc G.newtonStep γ m x R - Γ R ≤ |G.newtonStep γ m x R - Γ R| := le_abs_self _
    _ ≤ errorNorm Γ (G.newtonStep γ m x) * Γ R := hab
    _ ≤ errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) * Γ R :=
        mul_le_mul_of_nonneg_right hone hΓR.le

/-- **Depth one certifies at a rule that references only itself**, at every charge, all unnormalised
shares and every supersolution: `Ψ_def(R) ≤ 0`. Here `Γ` is a nonnegative fixed point of the charged
operator at `γ` and `m`, and `γ` is a positive charge. -/
theorem chargedDepthOneDefect_nonpos_of_onlySelfRefs {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSupersolution γ m x) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) :
    G.chargedDepthOneDefect γ m Γ x R ≤ 0 := by
  classical
  obtain ⟨hNx, hres, hNW⟩ := newtonStep_facts_of_onlySelfRefs hγ hm hΓ hx hR
  have hΓx : ∀ S, Γ S ≤ x S := ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hx
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hj := tangentMap_self_lt_one_of_onlySelfRefs hγ hm hΓ hR
  have hd : 0 ≤ G.tangentMap γ m x R R :=
    ChargedSolveAnalytic.tangentMap_nonneg (fun R p => (hm R p).le) x R R
  have he := mul_sub_le_residual_of_onlySelfRefs hγ hm hΓ hx.1 hR
  have hμ : 0 ≤ errorNorm Γ x := weightedSupNorm_nonneg _ _
  have hbit := (errorNorm_newtonStep_le_and_le_min hγ hm hΓ hx).2.1
  have hhalf : errorNorm Γ x ^ 2 / (2 * errorNorm Γ x + 1) ≤ errorNorm Γ x / 2 :=
    hbit.trans (min_le_left _ _)
  have hΨ0 := G.chargedCertProfile_nonneg γ m Γ x R
  rw [chargedDepthOneDefect_eq_of_onlySelfRefs γ m Γ x hR]
  rw [chargedCertProfile_eq_of_onlySelfRefs γ m Γ x hR] at hΨ0 ⊢
  set d := G.tangentMap γ m x R R
  set j := G.tangentMap γ m Γ R R
  set μ := errorNorm Γ x
  have hξ : 0 ≤ x R - Γ R := sub_nonneg.2 (hΓx R)
  rcases max_choice (x R - Γ R - μ * Γ R / 2) (max ((1 - j) * (x R - Γ R)) 0) with h | h
  · rw [h] at hΨ0 ⊢
    -- the profile is `ξ − μΓ̄/2`; at `ξ = 0` it vanishes
    rcases eq_or_lt_of_le hξ with hξ0 | hξpos
    · have hA0 : x R - Γ R - μ * Γ R / 2 = 0 := by nlinarith [mul_nonneg hμ hΓR.le]
      rw [hA0, mul_zero, zero_sub, neg_nonpos, residual_apply]
      linarith [hx.2 R]
    have hepos : 0 < G.residual γ m x R := by nlinarith [mul_pos (sub_pos.2 hj) hξpos]
    have hd1 : 0 < 1 - d := by
      by_contra hc
      have hc' := not_lt.1 hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc' (sub_nonneg.2 hNx)]
    have hcap : G.newtonStep γ m x R - Γ R ≤ μ * Γ R / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hhalf hΓR.le]
    rw [hres]
    nlinarith [mul_nonneg hd1.le (by linarith : (0 : ℝ) ≤ μ * Γ R / 2 -
      (G.newtonStep γ m x R - Γ R))]
  · rw [h] at hΨ0 ⊢
    rcases max_choice ((1 - j) * (x R - Γ R)) 0 with h' | h'
    · rw [h'] at hΨ0 ⊢
      nlinarith [mul_nonneg hd hΨ0]
    · rw [h']
      have := hx.2 R
      rw [residual_apply]
      linarith

/-- **Depth one certifies strictly at a rule whose references are all to itself**, some production
referencing it: at a positive scale `ξ^rel_∞` attained at `R` (`ξ^rel_R = ξ^rel_∞`) and at a
supersolution, `Ψ_def(R) < 0`. Here `Γ` is a nonnegative fixed point of the charged operator at `γ`
and `m`, `γ` is a positive charge and `m` is a vector of unnormalised shares. -/
theorem chargedDepthOneDefect_neg_of_onlySelfRefs {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSupersolution γ m x) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R)
    (hμ : 0 < errorNorm Γ x) (hη : relError Γ x R = errorNorm Γ x)
    (hself : ∃ p : G.Production R, G.mult R p R ≠ 0) :
    G.chargedDepthOneDefect γ m Γ x R < 0 := by
  classical
  obtain ⟨hNx, hres, hNW⟩ := newtonStep_facts_of_onlySelfRefs hγ hm hΓ hx hR
  have hΓx : ∀ S, Γ S ≤ x S := ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hx
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hj := tangentMap_self_lt_one_of_onlySelfRefs hγ hm hΓ hR
  have hd : 0 < G.tangentMap γ m x R R := tangentMap_self_pos_of_mult hγ hm hΓ hΓx hself
  have he := mul_sub_le_residual_of_onlySelfRefs hγ hm hΓ hx.1 hR
  have hstrict := (errorNorm_newtonStep_le_and_le_min hγ hm hΓ hx).2.2 hμ
  rw [relError_apply, div_eq_iff hΓR.ne'] at hη
  rw [chargedDepthOneDefect_eq_of_onlySelfRefs γ m Γ x hR, chargedCertProfile_eq_of_onlySelfRefs γ m
      Γ x hR]
  set d := G.tangentMap γ m x R R
  set j := G.tangentMap γ m Γ R R
  set μ := errorNorm Γ x
  have hξpos : 0 < x R - Γ R := by rw [hη]; exact mul_pos hμ hΓR
  have hA : 0 < x R - Γ R - μ * Γ R / 2 := by rw [hη]; nlinarith [mul_pos hμ hΓR]
  rcases max_choice (x R - Γ R - μ * Γ R / 2) (max ((1 - j) * (x R - Γ R)) 0) with h | h
  · rw [h]
    have hepos : 0 < G.residual γ m x R := by nlinarith [mul_pos (sub_pos.2 hj) hξpos]
    have hd1 : 0 < 1 - d := by
      by_contra hc
      have hc' := not_lt.1 hc
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc' (sub_nonneg.2 hNx)]
    have hcap : G.newtonStep γ m x R - Γ R < μ * Γ R / 2 := by
      nlinarith [mul_lt_mul_of_pos_right hstrict hΓR]
    rw [hres]
    nlinarith [mul_pos hd1 (by linarith : (0 : ℝ) < μ * Γ R / 2 -
      (G.newtonStep γ m x R - Γ R))]
  · have hB : 0 < max ((1 - j) * (x R - Γ R)) 0 := by
      rw [← h]; exact lt_of_lt_of_le hA (le_max_left _ _)
    rw [h]
    rcases max_choice ((1 - j) * (x R - Γ R)) 0 with h' | h'
    · rw [h'] at hB ⊢
      nlinarith [mul_pos hd hB]
    · rw [h'] at hB
      exact absurd hB (lt_irrefl 0)

/-- At a rule all of whose productions are terminal, the defect vanishes, at a supersolution `x`.
Here `Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive
charge and `m` is a vector of unnormalised shares. -/
theorem chargedDepthOneDefect_eq_zero_of_terminal {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (hx : G.IsSupersolution γ m x) {R : V}
    (hterm : ∀ (p : G.Production R) (S : V), G.mult R p S = 0) :
    G.chargedDepthOneDefect γ m Γ x R = 0 := by
  have hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R :=
    fun p S h => absurd (hterm p S) h
  have hΓx : ∀ S, Γ S ≤ x S := ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hx
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hμ : 0 ≤ errorNorm Γ x := weightedSupNorm_nonneg _ _
  have hd : ∀ y : V → ℝ, G.tangentMap γ m y R R = 0 := fun y => by
    simp [tangentMap_apply, hterm]
  have hΦ : G.chargedPhiAtShares γ m x R = Γ R := by
    rw [chargedPhiAtShares_eq_of_onlySelfRefs γ m hR (y := Γ) (fun p => by simp [hterm]), hΓ.2 R]
  rw [chargedDepthOneDefect_eq_of_onlySelfRefs γ m Γ x hR, chargedCertProfile_eq_of_onlySelfRefs γ m
      Γ x hR,
    hd, hd, residual_apply, hΦ]
  have hξ : 0 ≤ x R - Γ R := sub_nonneg.2 (hΓx R)
  simp only [sub_zero, one_mul]
  rw [max_eq_left hξ, max_eq_right (by nlinarith [mul_nonneg hμ hΓR.le])]
  ring

/-- At a rule that references only itself, where the state agrees with a nonnegative fixed point,
the defect vanishes. -/
theorem chargedDepthOneDefect_eq_zero_of_eq {γ m : G.ProdFun} {Γ x : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) (hxΓ : x R = Γ R) :
    G.chargedDepthOneDefect γ m Γ x R = 0 := by
  have hμ : 0 ≤ errorNorm Γ x := weightedSupNorm_nonneg _ _
  have hΦ : G.chargedPhiAtShares γ m x R = Γ R := by
    rw [chargedPhiAtShares_eq_of_onlySelfRefs γ m hR (y := Γ) (fun p => by rw [hxΓ]), hΓ.2 R]
  rw [chargedDepthOneDefect_eq_of_onlySelfRefs γ m Γ x hR, chargedCertProfile_eq_of_onlySelfRefs γ m
      Γ x hR,
    residual_apply, hΦ, hxΓ]
  have h0 : max (Γ R - Γ R - errorNorm Γ x * Γ R / 2)
      (max ((1 - G.tangentMap γ m Γ R R) * (Γ R - Γ R)) 0) = 0 := by
    rw [sub_self, mul_zero, max_self, zero_sub]
    exact max_eq_right (by nlinarith [mul_nonneg hμ (hΓ.1 R)])
  rw [h0]
  ring

/-- **A supersolution equal to the fixed point at a rule whose references are all to itself, at
every scale.** If the grammar has a rule other than `R`, then for every `μ > 0` the state equal to
`Γ` at `R` and to `(1 + μ)Γ` elsewhere is a supersolution with error norm `μ`. Here `γ` is a
positive charge, `m` is unnormalised shares and the fixed point `Γ` is nonnegative. -/
theorem exists_isSupersolution_errorNorm_eq_of_ne {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S = R) (hS : ∃ S : V, S ≠ R) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ x : V → ℝ, G.IsSupersolution γ m x ∧ errorNorm Γ x = μ ∧ x R = Γ R := by
  classical
  obtain ⟨S₀, hS₀⟩ := hS
  have hΓpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  set x : V → ℝ := fun S => if S = R then Γ S else (1 + μ) * Γ S with hxdef
  have hΓx : ∀ S, Γ S ≤ x S := fun S => by
    by_cases h : S = R
    · simp [hxdef, h]
    · simp only [hxdef, if_neg h]; nlinarith [hΓpos S]
  have hxle : ∀ S, x S ≤ ((1 + μ) • Γ) S := fun S => by
    by_cases h : S = R
    · simp only [hxdef, if_pos h, Pi.smul_apply, smul_eq_mul]; nlinarith [hΓpos S]
    · simp [hxdef, h]
  have hx0 : ∀ S, 0 ≤ x S := fun S => (hΓ.1 S).trans (hΓx S)
  have hsup := ChargedSolveBracket.isSupersolution_smul_of_one_le hγ hm hΓ.isSupersolution
    (by linarith : (1 : ℝ) ≤ 1 + μ)
  have hxR : x R = Γ R := by simp [hxdef]
  refine ⟨x, ⟨hx0, fun S => ?_⟩, errorNorm_eq_of_le_of_eq hΓpos hΓx hμ.le (fun S => ?_)
    ⟨S₀, by simp only [hxdef, if_neg hS₀]; ring⟩, hxR⟩
  · by_cases h : S = R
    · subst h
      rw [chargedPhiAtShares_eq_of_onlySelfRefs γ m hR (y := Γ) (fun p => by rw [hxR]), hΓ.2 S, hxR]
    · calc G.chargedPhiAtShares γ m x S ≤ G.chargedPhiAtShares γ m ((1 + μ) • Γ) S :=
            chargedPhiAtShares_mono_of_nonneg hγ hm hx0 hxle S
        _ ≤ ((1 + μ) • Γ) S := hsup.2 S
        _ = x S := by simp [hxdef, h]
  · by_cases h : S = R
    · simp only [hxdef, if_pos h]; nlinarith [hΓpos S]
    · simp only [hxdef, if_neg h]; nlinarith [hΓpos S]

end Skeleton

end PricedGrammars
