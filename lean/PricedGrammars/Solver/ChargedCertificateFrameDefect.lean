/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Solver.CertificateFrameShares
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.NonnegMatrix.AffineSupersolutionCertificate
import PricedGrammars.Classical.NonnegMatrix.WeightedContraction
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.ChargedNewton
import PricedGrammars.Solver.ChargedOneBitEnvelope
import PricedGrammars.Solver.TangentCalculus
import PricedGrammars.Solver.TangentSpectralMargin

/-!
# The bounded-depth certificate frame at a general charge and general shares: soundness and the
  depth-one defect

Work at a general charge `γ` and unnormalised shares `m`. At a supersolution `x` of the charged
operator at shares `Φ_{γ,m}`, on a skeleton, at a positive charge `γ` and positive
unnormalised shares `m`, the tangent map `D_x` is entrywise nonnegative with real spectral radius
below one. This module shows that the certificate frame of
`PricedGrammars.Solver.CertificateFrameShares` is
sound there: the gap `x − x⁺` between the state and its Newton step is the least fixed point of
the affine map `Ψ ↦ e_x + D_xΨ`, every feasible profile lies below it, and every mixed-depth
unrolling operator is a monotone contraction of a weighted sup-norm whose unique fixed point is
that gap. As a consequence the depth-one test everywhere, and more generally any mixed-depth test
everywhere, certifies the one-bit bound `2(x⁺ − Γ̄) ≤ ξ^rel_∞·Γ̄` with `ξ^rel_∞ = ‖x − Γ̄‖_{Γ̄}`.
It then studies the depth-one defect `Ψ_def`: its truncated sums telescope, its Neumann sum has a
closed form and a sign, and it is capped in terms of `ξ^rel_∞`.

## Main results

Soundness of the frame (supersolution, positive charge, positive unnormalised shares):

* `Skeleton.sub_newtonStep_isLeast_chargedFixedPoint` — for ANY reference `Γ`:
  `x − x⁺ = ξ − (x⁺ − Γ) = (I − D_x)⁻¹e_x` with `ξ = x − Γ`, it is the least fixed point of
  `Ψ ↦ e_x + D_xΨ`, and every feasible profile is below it.
* `Skeleton.chargedCertProfile_frame_bounds` — with `Γ̄` a nonnegative fixed point:
  `x⁺ − Γ̄ ≤ D_{Γ̄} ξ`, `0 ≤ Ψ₂ ≤ ξ`, and feasibility of `Ψ₂` gives `2(x⁺ − Γ̄) ≤ ξ^rel_∞·Γ̄`.
* `Skeleton.chargedDepthOp_monotone`, `Skeleton.chargedCertTotal_pos`,
  `Skeleton.chargedDepthOp_contraction`, `Skeleton.chargedDepthOp_newtonGap`,
  `Skeleton.eq_newtonGap_of_chargedDepthOp_eq`,
  `Skeleton.two_mul_newtonStep_sub_le_of_chargedMixedDepthRule` — for any reference `Γ` and any
  depth assignment `dep ≥ 1`: the unrolling operator of `dep` is monotone; `tot = (I − D_x)⁻¹𝟙` is
  positive; the factor `⨆ R, (1 − 1/tot R)` is below one (`Real.iSup_one_sub_one_div_lt_one`) and
  contracts `⨆ R, |u R − v R|/tot R`; the operator fixes `ξ − (x⁺ − Γ)` and has no other fixed
  point; and the mixed-depth test of `dep` at every rule gives `2(x⁺ − Γ) ≤ ξ^rel_∞·Γ`.

The depth-one defect:

* `Skeleton.chargedTruncSum_mulVec_chargedDepthOneDefect`,
  `Skeleton.chargedDepthRuleAt_iff_chargedTruncSum_mulVec_nonpos` — no hypothesis:
  `𝒮_K Ψ_def = Ψ₂ − 𝒮_K e_x − D_x^K Ψ₂` with `𝒮_K = Σ_{k<K} D_x^k`, and the depth-`K` test holds
  at `R` exactly when `(𝒮_K Ψ_def)(R) ≤ 0`.
* `Skeleton.eq_of_newtonStep_eq` — at a supersolution, a positive charge and
  positive unnormalised shares, `Γ̄` a nonnegative fixed point: if the Newton step does not
  move the state at `R`, the state already equals `Γ̄` at `R`.
* `Skeleton.inv_one_sub_mulVec_chargedDepthOneDefect`,
  `Skeleton.inv_one_sub_mulVec_chargedDepthOneDefect_nonpos`,
  `Skeleton.inv_one_sub_mulVec_chargedDepthOneDefect_eq_zero_iff` — same hypotheses:
  `(I − D_x)⁻¹Ψ_def = Ψ₂ − (ξ − (x⁺ − Γ̄)) ≤ 0`, with equality at `R` exactly when `ξ(R) = 0` or
  `x⁺(R) − Γ̄(R) = (D_Γ̄ ξ)(R)`.
* `Skeleton.chargedDepthRuleAt_one_of_ruleRatio_le`,
  `Skeleton.chargedDepthOneDefect_le_errorNorm_sq` — same hypotheses: the depth-one test
  holds at every `R` with `υ_R ≤ 1 + ξ^rel_∞/2`, and
  `Ψ_def(R) ≤ (ξ^rel_∞)²/(16(1 + ξ^rel_∞))·Γ̄(R)` at every rule.
* `Skeleton.iSup_one_sub_one_div_chargedCertTotal_lt_one` — the contraction factor of the charged
  depth operator is below one, at a positive charge, a share vector and a supersolution.

## Modeling decisions

* **Objects are those of `PricedGrammars.Solver.CertificateFrameShares`.** The residual,
  tangent map, Newton step, certificate profile, unrolling operator and total vector are read as
  defined there, at a general charge `γ` and unnormalised shares `m`: `Ψ₂` is `chargedCertProfile`,
  `Ψ_def` is `chargedDepthOneDefect`, `𝒮_K` is `chargedTruncSum`, `υ_R` is `ruleRatio`,
  `ξ^rel_∞` is `errorNorm Γ x`. No probability row is formed.
* **Standing hypotheses.** `G.IsPositiveCharge γ`, `G.IsUnnormalizedShares m` (positive
  unnormalised shares; a share vector supplies them through its first component) and
  `G.IsSupersolution γ m x`. They give `ρ(D_x) < 1` and an invertible `I − D_x`, so the junk
  values of `newtonStep` and `chargedCertTotal` are never met. The telescope of the depth-one
  defect is an identity of matrices and vectors and needs none of them: it holds at every state,
  every reference and every depth.
* **The reference vector.** The identities of the first and third soundness results hold for an
  arbitrary reference `Γ`; the bound `x⁺ − Γ ≤ D_Γ ξ` and `0 ≤ Ψ₂ ≤ ξ`, and the defect results
  other than the telescope, use that `Γ` is a nonnegative fixed point (`Γ ≤ x` and the exact
  gap between `Φ` and its tangent at `Γ`).
* **The contraction is stated with real suprema** over the finite rule type. On an empty rule
  type every supremum is `0`, and every statement holds trivially. It is the weighted max-norm
  contraction of `Matrix.iSup_abs_pow_apply_mulVec_div_le` at the weight `tot = 1 + D_x tot`,
  whose factor `⨆ R, (1 − 1/tot R)` is `Matrix.mulVec_le_iSup_mul_of_eq_one_add_mulVec`.
* The Neumann sum `Σ_k D_x^k` is written as the matrix inverse `(I − D_x)⁻¹`; at a supersolution
  `det (I − D_x)` is a unit, so its junk value is never met.
* The cap is obtained by bounding `D_xΨ₂` from below production by production
  (`Skeleton.mul_sub_le_tangentMap_mulVec_chargedCertProfile`), using only `Ψ₂ ≥ 0` and
  `Ψ₂ ≥ ξ − ξ^rel_∞·Γ/2`; the resulting one-variable bound is the arithmetic-geometric mean
  inequality.

## Scope

* The hypothesis that `x` is a supersolution is used throughout outside the telescope and the
  monotonicity of the unrolling operators (for `x ≥ 0` and the subcriticality of `D_x`); nothing is
  claimed at a general trial state.
* The one-bit conclusions are one-sided: a feasible certificate certifies the bound, and the
  failure of a certificate says nothing about the bound.
* The cap on the depth-one defect is an upper bound only; that it is attained, and that the
  depth-one test does fail on some grammar, are not proved here.
* The rule-ratio clause is one-sided: at `υ_R > 1 + ξ^rel_∞/2` nothing is said about the depth-one
  test.

## Tags

certificate frame, Newton step, supersolution, tangent map, depth-one defect, one-bit bound,
weighted sup-norm contraction
-/

@[expose] public section
section FrameSoundness

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The Newton gap is the least fixed point of the residual's affine map.** At a supersolution
`x`, with a positive charge and positive unnormalised shares, and for any reference `Γ`:
`x − x⁺ = ξ − (x⁺ − Γ) = (I − D_x)⁻¹e_x`; it is the least fixed point of `Ψ ↦ e_x + D_xΨ`; and every
feasible profile lies below it. Here `x⁺` is the Newton step from `x`, `ξ = x − Γ` the error, `e_x`
the residual and `D_x` the tangent map at `x`. -/
theorem sub_newtonStep_isLeast_chargedFixedPoint {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      x - G.newtonStep γ m x = errorVec Γ x - (G.newtonStep γ m x - Γ) ∧
      x - G.newtonStep γ m x = (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.residual γ m x ∧
      IsLeast {Ψ : V → ℝ | Ψ = G.residual γ m x + G.tangentMap γ m x *ᵥ Ψ}
        (x - G.newtonStep γ m x) ∧
      ∀ Ψ : V → ℝ, G.IsChargedFeasibleProfile γ m x Ψ →
        ∀ R, Ψ R ≤ errorVec Γ x R - (G.newtonStep γ m x R - Γ R) := by
  intro x hx
  have hD := ChargedSolveAnalytic.tangentMap_nonneg (G := G) (γ := γ) (fun R p => (hm R p).le) x
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hU := isUnit_det_one_sub_tangentMap hρ
  have hF := sub_newtonStep_eq_inv_one_sub_mulVec_residual hU
  have hfix : x - G.newtonStep γ m x =
      G.residual γ m x + G.tangentMap γ m x *ᵥ (x - G.newtonStep γ m x) := by
    have h1 : (1 - G.tangentMap γ m x) *ᵥ ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.residual γ m x) =
        G.residual γ m x := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
    rw [sub_mulVec, one_mulVec] at h1
    rw [hF]
    exact (sub_eq_iff_eq_add.mp h1)
  refine ⟨?_, hF, ⟨hfix, fun Ψ hΨ R => ?_⟩, fun Ψ hΨ R => ?_⟩
  · ext R
    simp only [Pi.sub_apply, errorVec_apply]
    ring
  · rw [hF]
    exact inv_one_sub_mulVec_le_of_affine_le hD hρ (fun i => (congrFun hΨ i).ge) R
  · have h := le_inv_one_sub_mulVec_of_le_add_mulVec hD hρ hΨ.2 R
    rw [← hF, Pi.sub_apply] at h
    rw [errorVec_apply]
    linarith

/-- **The certificate profile is between `0` and the error, and feasibility certifies one bit.**
At a supersolution `x` above a nonnegative fixed point `Γ`, with a positive charge and
positive unnormalised shares: `x⁺ − Γ ≤ D_Γ ξ`, `0 ≤ Ψ₂ ≤ ξ`, and if `Ψ₂` is feasible then
`2(x⁺ − Γ) ≤ ξ^rel_∞·Γ`, with `ξ^rel_∞ = errorNorm Γ x`. -/
theorem chargedCertProfile_frame_bounds {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ x : V → ℝ, G.IsSupersolution γ m x →
      (∀ R, G.newtonStep γ m x R - Γ R ≤ (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) ∧
      (∀ R, 0 ≤ G.chargedCertProfile γ m Γ x R) ∧
      (∀ R, G.chargedCertProfile γ m Γ x R ≤ errorVec Γ x R) ∧
      (G.IsChargedFeasibleProfile γ m x (G.chargedCertProfile γ m Γ x) →
        ∀ R, 2 * (G.newtonStep γ m x R - Γ R) ≤ errorNorm Γ x * Γ R) := by
  intro x hx
  have hm0 : ∀ R p, 0 ≤ m R p := fun R p => (hm R p).le
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hΓx := ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hx
  have hξ : ∀ R, 0 ≤ errorVec Γ x R := fun R => by
    rw [errorVec_apply]; linarith [hΓx R]
  have hJξ : ∀ R, 0 ≤ (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R :=
    Matrix.mulVec_nonneg (ChargedSolveAnalytic.tangentMap_nonneg hm0 Γ) hξ
  have hμ : 0 ≤ errorNorm Γ x := by
    rw [errorNorm_eq]; exact weightedSupNorm_nonneg _ _
  refine ⟨fun R => ?_, G.chargedCertProfile_nonneg γ m Γ x, fun R => ?_, fun hadm R => ?_⟩
  · have h1 := newtonStep_le_chargedPhiAtShares hm hx hρ R
    have h2 := congrFun (chargedPhiAtShares_eq_add_mulVec_sub_remainder hγ hm hΓ hx.1) R
    have h3 := remainder_nonneg (fun R p => (hγ R p).le) hm0 Γ hx.1 R
    have he : errorVec Γ x = x - Γ := rfl
    rw [he]
    simp only [Pi.add_apply, Pi.sub_apply] at h2
    linarith
  · rw [chargedCertProfile_apply]
    refine max_le ?_ (max_le (sub_le_self _ (hJξ R)) (hξ R))
    have := mul_nonneg hμ (hΓ.1 R)
    linarith
  · have h := (sub_newtonStep_isLeast_chargedFixedPoint hγ hm Γ x hx).2.2.2 _ hadm R
    have h2 := le_max_left (errorVec Γ x R - errorNorm Γ x * Γ R / 2)
      (max (errorVec Γ x R - (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) 0)
    rw [← chargedCertProfile_apply] at h2
    linarith

/-- **Every mixed-depth unrolling operator is monotone** (positive unnormalised shares). -/
theorem chargedDepthOp_monotone {γ m : G.ProdFun} (hm : G.IsUnnormalizedShares m) (x : V → ℝ)
    (dep : V → ℕ) : Monotone (G.chargedDepthOp γ m x dep) := by
  have hD : ∀ i j, 0 ≤ G.tangentMap γ m x i j :=
    ChargedSolveAnalytic.tangentMap_nonneg (G := G) (γ := γ) (fun R p => (hm R p).le) x
  intro u v huv R
  rw [chargedDepthOp_apply, chargedDepthOp_apply]
  exact (add_le_add_iff_left _).mpr
    (Matrix.mulVec_mono (Matrix.pow_apply_nonneg hD (dep R)) (fun j => huv j) R)

/-- The total vector `tot = (I − D_x)⁻¹𝟙` solves `tot = 𝟙 + D_x tot` at a supersolution `x`, with
`D_x` the tangent map there, at a positive charge and positive unnormalised shares. -/
theorem chargedCertTotal_eq_one_add_mulVec {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) :
    ∀ R, G.chargedCertTotal γ m x R = 1 + (G.tangentMap γ m x *ᵥ G.chargedCertTotal γ m x) R := by
  set D := G.tangentMap γ m x with hDdef
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hU := isUnit_det_one_sub_tangentMap hρ
  have haff : ∀ d : V → ℝ, (1 - D)⁻¹ *ᵥ d = d + D *ᵥ ((1 - D)⁻¹ *ᵥ d) := fun d => by
    have h1 : (1 - D) *ᵥ ((1 - D)⁻¹ *ᵥ d) = d := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
    rw [sub_mulVec, one_mulVec] at h1
    exact sub_eq_iff_eq_add.mp h1
  intro R
  have := congrFun (haff fun _ => 1) R
  simpa [chargedCertTotal_eq] using this

/-- The total vector is at least one at a supersolution, with a positive charge and
positive unnormalised shares. -/
theorem one_le_chargedCertTotal {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) : ∀ R, 1 ≤ G.chargedCertTotal γ m x R := by
  have hD : ∀ i j, 0 ≤ G.tangentMap γ m x i j :=
    ChargedSolveAnalytic.tangentMap_nonneg (G := G) (γ := γ) (fun R p => (hm R p).le) x
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  refine Matrix.one_le_of_eq_one_add_mulVec hD (fun R => ?_)
    (chargedCertTotal_eq_one_add_mulVec hγ hm hx)
  rw [chargedCertTotal_eq]
  exact Matrix.mulVec_nonneg (inv_one_sub_tangentMap_nonneg hm hρ) (fun _ => zero_le_one) R

/-- **The total vector is positive** at a supersolution, with a positive charge and
positive unnormalised shares. -/
theorem chargedCertTotal_pos {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) : ∀ R, 0 < G.chargedCertTotal γ m x R :=
  fun R => lt_of_lt_of_le one_pos (one_le_chargedCertTotal hγ hm hx R)

/-- **The powers of the tangent map contract the `tot`-weighted sup-norm.** At a supersolution, with
a positive charge and positive unnormalised shares, for a depth assignment `dep ≥ 1`:
`⨆ R, |(D_x^{dep R} y)(R)|/tot R ≤ c·⨆ R, |y R|/tot R` with `c = ⨆ R, (1 − 1/tot R)`, a factor below
one (`Skeleton.chargedCertTotal_pos`, `Real.iSup_one_sub_one_div_lt_one`). Here `D_x` is the tangent
map at the supersolution `x`, `tot = (I − D_x)⁻¹𝟙` the total vector and `y` any vector. -/
theorem iSup_abs_tangentMap_pow_mulVec_div_chargedCertTotal_le {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) {dep : V → ℕ} (hdep : IsDepthAssignment dep)
    (y : V → ℝ) :
    (⨆ R, |(G.tangentMap γ m x ^ dep R *ᵥ y) R| / G.chargedCertTotal γ m x R) ≤
      (⨆ R, (1 - 1 / G.chargedCertTotal γ m x R)) *
        ⨆ R, |y R| / G.chargedCertTotal γ m x R := by
  have hD : ∀ i j, 0 ≤ G.tangentMap γ m x i j :=
    ChargedSolveAnalytic.tangentMap_nonneg (G := G) (γ := γ) (fun R p => (hm R p).le) x
  have htot := chargedCertTotal_pos hγ hm hx
  exact Matrix.iSup_abs_pow_apply_mulVec_div_le hD htot
    (Real.iSup_one_sub_one_div_nonneg (one_le_chargedCertTotal hγ hm hx))
    (Real.iSup_one_sub_one_div_lt_one htot).le
    (Matrix.mulVec_le_iSup_mul_of_eq_one_add_mulVec htot
      (chargedCertTotal_eq_one_add_mulVec hγ hm hx)) dep hdep y

/-- **Every mixed-depth operator contracts the `tot`-weighted sup-norm** by the factor
`⨆ R, (1 − 1/tot R)`, at a supersolution, with a positive charge and positive unnormalised shares,
for a depth assignment `dep ≥ 1`. Here `tot` is the total vector at the supersolution. -/
theorem chargedDepthOp_contraction {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) {dep : V → ℕ} (hdep : IsDepthAssignment dep)
    (u v : V → ℝ) :
    (⨆ R, |G.chargedDepthOp γ m x dep u R - G.chargedDepthOp γ m x dep v R| /
        G.chargedCertTotal γ m x R) ≤
      (⨆ R, (1 - 1 / G.chargedCertTotal γ m x R)) *
        ⨆ R, |u R - v R| / G.chargedCertTotal γ m x R := by
  have hdiff : ∀ R, G.chargedDepthOp γ m x dep u R - G.chargedDepthOp γ m x dep v R =
      (G.tangentMap γ m x ^ dep R *ᵥ (u - v)) R := fun R => by
    rw [chargedDepthOp_apply, chargedDepthOp_apply, mulVec_sub, Pi.sub_apply]; ring
  simp only [hdiff]
  exact iSup_abs_tangentMap_pow_mulVec_div_chargedCertTotal_le hγ hm hx hdep (u - v)

/-- A vector whose `tot`-weighted sup-norm is at most `⨆ R, (1 − 1/tot R)` times itself vanishes
(at a supersolution, with a positive charge and positive unnormalised shares). -/
theorem eq_zero_of_iSup_abs_div_chargedCertTotal_le {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) (y : V → ℝ)
    (hy : (⨆ R, |y R| / G.chargedCertTotal γ m x R) ≤
      (⨆ R, (1 - 1 / G.chargedCertTotal γ m x R)) * ⨆ R, |y R| / G.chargedCertTotal γ m x R) :
    y = 0 := by
  have htot := chargedCertTotal_pos hγ hm hx
  have hc0 := Real.iSup_one_sub_one_div_nonneg (one_le_chargedCertTotal hγ hm hx)
  have hc1 := Real.iSup_one_sub_one_div_lt_one htot
  set tot := G.chargedCertTotal γ m x with htotdef
  have hL : 0 ≤ ⨆ R, |y R| / tot R :=
    Real.iSup_nonneg fun R => div_nonneg (abs_nonneg _) (htot R).le
  have hL0 : (⨆ R, |y R| / tot R) = 0 := by nlinarith
  funext R
  have h1 := Real.abs_le_iSup_abs_div_mul htot y R
  rw [hL0, zero_mul] at h1
  exact abs_nonpos_iff.mp h1

/-- **Every mixed-depth operator fixes the Newton gap.** At a supersolution `x`, with a positive
charge and positive unnormalised shares, for any reference `Γ` and depth assignment `dep`, the
unrolling operator of `dep` fixes `ξ − (x⁺ − Γ)`, with `ξ = x − Γ` the error and `x⁺` the Newton
step from `x`. -/
theorem chargedDepthOp_newtonGap {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) (dep : V → ℕ) :
    G.chargedDepthOp γ m x dep (errorVec Γ x - (G.newtonStep γ m x - Γ)) =
      errorVec Γ x - (G.newtonStep γ m x - Γ) := by
  set D := G.tangentMap γ m x with hDdef
  set F := errorVec Γ x - (G.newtonStep γ m x - Γ) with hFdef
  have hA := sub_newtonStep_isLeast_chargedFixedPoint hγ hm Γ x hx
  have hfix : F = G.residual γ m x + D *ᵥ F := by
    rw [hFdef, ← hA.1]; exact hA.2.2.1.1
  funext R
  rw [chargedDepthOp_apply, chargedTruncSum_eq, Matrix.eq_sum_range_add_pow_mulVec
    hfix (dep R) R, Matrix.sum_mulVec, Finset.sum_apply]

/-- **The Newton gap is the only fixed point of a mixed-depth operator.** At a supersolution `x`,
with a positive charge and positive unnormalised shares, for any reference `Γ` and depth assignment
`dep ≥ 1`, every fixed point of the unrolling operator of `dep` is `ξ − (x⁺ − Γ)`, with `ξ = x − Γ`
the error and `x⁺` the Newton step from `x`. -/
theorem eq_newtonGap_of_chargedDepthOp_eq {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) {dep : V → ℕ} (hdep : IsDepthAssignment dep)
    (u : V → ℝ) (hu : G.chargedDepthOp γ m x dep u = u) :
    u = errorVec Γ x - (G.newtonStep γ m x - Γ) := by
  have h := chargedDepthOp_contraction hγ hm hx hdep u
    (errorVec Γ x - (G.newtonStep γ m x - Γ))
  rw [hu, chargedDepthOp_newtonGap hγ hm Γ hx dep] at h
  exact sub_eq_zero.mp (eq_zero_of_iSup_abs_div_chargedCertTotal_le hγ hm hx _ h)

/-- **A mixed-depth test everywhere certifies the one-bit bound.** At a supersolution `x`, with a
positive charge and positive unnormalised shares, for any reference `Γ` and depth assignment
`dep ≥ 1`: the mixed-depth test of `dep` at every rule gives `2(x⁺ − Γ) ≤ ξ^rel_∞·Γ`, with `x⁺` the
Newton step from `x` and `ξ^rel_∞ = ‖x − Γ‖_Γ`. -/
theorem two_mul_newtonStep_sub_le_of_chargedMixedDepthRule {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    (Γ : V → ℝ) {x : V → ℝ} (hx : G.IsSupersolution γ m x) {dep : V → ℕ}
    (hdep : IsDepthAssignment dep) (hrule : G.ChargedMixedDepthRule γ m Γ x dep) (R : V) :
    2 * (G.newtonStep γ m x R - Γ R) ≤ errorNorm Γ x * Γ R := by
  have hD : ∀ i j, 0 ≤ G.tangentMap γ m x i j :=
    ChargedSolveAnalytic.tangentMap_nonneg (G := G) (γ := γ) (fun R p => (hm R p).le) x
  have htot := chargedCertTotal_pos hγ hm hx
  have hmix := iSup_abs_tangentMap_pow_mulVec_div_chargedCertTotal_le hγ hm hx hdep
  have hzero := eq_zero_of_iSup_abs_div_chargedCertTotal_le hγ hm hx
  have hTF := chargedDepthOp_newtonGap hγ hm Γ hx dep
  set D := G.tangentMap γ m x with hDdef
  set T := G.chargedDepthOp γ m x dep with hTdef
  set tot := G.chargedCertTotal γ m x with htotdef
  set F := errorVec Γ x - (G.newtonStep γ m x - Γ) with hFdef
  set c := ⨆ R, (1 - 1 / tot R) with hcdef
  have hdiff : ∀ u v R, T u R - T v R = (D ^ dep R *ᵥ (u - v)) R := fun u v R => by
    rw [hTdef, chargedDepthOp_apply, chargedDepthOp_apply, mulVec_sub, Pi.sub_apply]; ring
  have hR := (chargedMixedDepthRule_iff G γ m Γ x dep).mp hrule
  set P := G.chargedCertProfile γ m Γ x
  set wp : V → ℝ := fun j => max (P j - F j) 0
  have hwp : ∀ R, |wp R| ≤ |(D ^ dep R *ᵥ wp) R| := fun R => by
    have h1 : P R - F R ≤ (D ^ dep R *ᵥ (P - F)) R := by
      rw [← hdiff]; have := hR R; rw [← hTdef] at this; linarith [congrFun hTF R]
    have h2 : (D ^ dep R *ᵥ (P - F)) R ≤ (D ^ dep R *ᵥ wp) R :=
      Matrix.mulVec_mono (Matrix.pow_apply_nonneg hD _) (fun j => le_max_left _ _) R
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self ((D ^ dep R *ᵥ wp) R)]) (abs_nonneg _)
  have hle : (⨆ R, |wp R| / tot R) ≤ c * ⨆ R, |wp R| / tot R :=
    (Real.iSup_le (fun R => (div_le_div_of_nonneg_right (hwp R) (htot R).le).trans
      (le_ciSup (f := fun R => |(D ^ dep R *ᵥ wp) R| / tot R)
        (Set.finite_range _).bddAbove R))
      (Real.iSup_nonneg fun R => div_nonneg (abs_nonneg _) (htot R).le)).trans (hmix wp)
  have h1 : wp R = 0 := congrFun (hzero wp hle) R
  have hPF : P R ≤ F R := by have := le_max_left (P R - F R) 0; linarith
  have h2 := le_max_left (errorVec Γ x R - errorNorm Γ x * Γ R / 2)
    (max (errorVec Γ x R - (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) 0)
  rw [← chargedCertProfile_apply] at h2
  rw [hFdef, Pi.sub_apply, Pi.sub_apply] at hPF
  linarith

end Skeleton

end PricedGrammars

end FrameSoundness

section DepthOneDefect

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The depth-one defect at a state `x` is `(I − D_x)Ψ₂ − e_x` as a vector, with `D_x` the tangent
map at `x`, `Ψ₂` the certificate profile and `e_x` the residual. -/
lemma chargedDepthOneDefect_eq_one_sub_mulVec (γ m : G.ProdFun) (Γ x : V → ℝ) :
    G.chargedDepthOneDefect γ m Γ x =
      (1 - G.tangentMap γ m x) *ᵥ G.chargedCertProfile γ m Γ x - G.residual γ m x := by
  funext R
  rw [chargedDepthOneDefect_apply, sub_mulVec, one_mulVec]
  simp only [Pi.sub_apply]
  ring

/-- **The telescope of the depth-one defect.** At every state, reference and depth `K`:
`𝒮_K Ψ_def = Ψ₂ − 𝒮_K e_x − D_x^K Ψ₂`. Here `Ψ_def` is the depth-one defect, `Ψ₂` the certificate
profile, `e_x` the residual, `D_x` the tangent map at the state `x` and `𝒮_K = Σ_{k<K} D_x^k`. -/
theorem chargedTruncSum_mulVec_chargedDepthOneDefect (γ m : G.ProdFun) (Γ x : V → ℝ) (K : ℕ) :
    G.chargedTruncSum γ m x K *ᵥ G.chargedDepthOneDefect γ m Γ x =
      G.chargedCertProfile γ m Γ x - G.chargedTruncSum γ m x K *ᵥ G.residual γ m x -
        G.tangentMap γ m x ^ K *ᵥ G.chargedCertProfile γ m Γ x := by
  rw [chargedDepthOneDefect_eq_one_sub_mulVec, mulVec_sub, mulVec_mulVec, chargedTruncSum_eq,
    geom_sum_mul_neg, sub_mulVec, one_mulVec]
  abel

/-- **The depth-`K` test read off the telescope.** At every state, reference and depth `K`, the
depth-`K` test holds at `R` exactly when `(𝒮_K Ψ_def)(R) ≤ 0`, with `Ψ_def` the depth-one defect and
`𝒮_K = Σ_{k<K} D_x^k` the truncated sum of the tangent map `D_x` at the state `x`. -/
theorem chargedDepthRuleAt_iff_chargedTruncSum_mulVec_nonpos (γ m : G.ProdFun) (Γ x : V → ℝ)
    (K : ℕ) (R : V) :
    G.ChargedDepthRuleAt γ m Γ x K R ↔
      (G.chargedTruncSum γ m x K *ᵥ G.chargedDepthOneDefect γ m Γ x) R ≤ 0 := by
  rw [ChargedDepthRuleAt, chargedDepthOp_apply, chargedTruncSum_mulVec_chargedDepthOneDefect]
  simp only [Pi.sub_apply]
  constructor <;> intro h' <;> linarith

/-- **The Newton step moves the state wherever the state is off the fixed point.** At a
supersolution `x`, with a positive charge, positive unnormalised shares and `Γ` a nonnegative fixed
point: if the Newton step `x⁺` has `x⁺(R) = x(R)` then `x(R) = Γ(R)`. -/
theorem eq_of_newtonStep_eq {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) {R : V} (hR : G.newtonStep γ m x R = x R) :
    x R = Γ R := by
  have hm0 : ∀ R p, 0 ≤ m R p := fun R p => (hm R p).le
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hρW := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hΓ.isSupersolution
  have hA := sub_newtonStep_isLeast_chargedFixedPoint hγ hm Γ x hx
  have hΓx := ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hx
  have hT := ChargedSolveAnalytic.tangentMap_nonneg (G := G) (γ := γ) hm0 x
  have hJ := ChargedSolveAnalytic.tangentMap_nonneg (G := G) (γ := γ) hm0 Γ
  set F := x - G.newtonStep γ m x with hFdef
  have hF0 : ∀ S, 0 ≤ F S := fun S => by
    rw [hFdef, Pi.sub_apply]; linarith [newtonStep_le_self hm hx hρ S]
  have hfix : ∀ S, F S = G.residual γ m x S + (G.tangentMap γ m x *ᵥ F) S :=
    fun S => congrFun hA.2.2.1.1 S
  have he0 : ∀ S, 0 ≤ G.residual γ m x S := fun S => by
    rw [residual_apply]; linarith [hx.2 S]
  have hmaster := chargedPhiAtShares_eq_add_mulVec_sub_remainder hγ hm hΓ hx.1
  have hrem := remainder_nonneg (fun R p => (hγ R p).le) hm0 Γ hx.1
  -- a zero tangent entry at `x` is a zero tangent entry at `Γ`
  have hsupp : ∀ S S', G.tangentMap γ m x S S' = 0 → G.tangentMap γ m Γ S S' = 0 := by
    intro S S' h0
    have hΦ : 0 < G.chargedPhiAtShares γ m x S :=
      chargedPhiAtShares_pos hm fun p => ChargedSolveDynamics.prodCharge_pos hγ hx.1 p
    have hn : (0 : ℝ) < (G.n S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero S)
    rw [tangentMap_apply] at h0
    have hsum := (mul_eq_zero.mp h0).resolve_left (div_pos (pow_pos hΦ 2) hn).ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      div_nonneg (mul_nonneg (hm0 S p) (Nat.cast_nonneg _)) (sq_nonneg _)] at hsum
    rw [tangentMap_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p _ => ?_)
    have hp := hsum p (Finset.mem_univ p)
    have hc := ChargedSolveDynamics.prodCharge_pos hγ hx.1 p
    rw [div_eq_zero_iff] at hp
    rcases hp with hp | hp
    · rw [hp, zero_div]
    · exact absurd hp (pow_pos hc 2).ne'
  set y : V → ℝ := fun S => if F S = 0 then x S - Γ S else 0 with hydef
  have hy0 : ∀ S, 0 ≤ y S := fun S => by
    simp only [hydef]; split_ifs
    · linarith [hΓx S]
    · exact le_refl _
  have hyle : ∀ S, y S ≤ 0 + (G.tangentMap γ m Γ *ᵥ y) S := by
    intro S
    rw [zero_add]
    by_cases hS : F S = 0
    · have hfS := hfix S
      have hTF : 0 ≤ (G.tangentMap γ m x *ᵥ F) S := Matrix.mulVec_nonneg hT hF0 S
      have heS : G.residual γ m x S = 0 := by linarith [he0 S]
      have hTF0 : (G.tangentMap γ m x *ᵥ F) S = 0 := by linarith [he0 S]
      rw [mulVec, dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hT S j) (hF0 j)] at hTF0
      have hJy : (G.tangentMap γ m Γ *ᵥ (x - Γ)) S = (G.tangentMap γ m Γ *ᵥ y) S := by
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases mul_eq_zero.mp (hTF0 j (Finset.mem_univ j)) with h | h
        · rw [hsupp S j h, zero_mul, zero_mul]
        · simp only [hydef, h, if_true, Pi.sub_apply]
      have hm1 := congrFun hmaster S
      simp only [Pi.add_apply, Pi.sub_apply] at hm1
      rw [residual_apply] at heS
      simp only [hydef, hS, if_true]
      linarith [hrem S]
    · simp only [hydef, hS, if_false]
      exact Matrix.mulVec_nonneg hJ hy0 S
  have h := le_inv_one_sub_mulVec_of_le_add_mulVec hJ hρW hyle R
  have h0 : ((1 - G.tangentMap γ m Γ)⁻¹ *ᵥ fun _ : V => (0 : ℝ)) R = 0 := by
    simp [mulVec, dotProduct]
  rw [h0] at h
  have hFR : F R = 0 := by rw [hFdef, Pi.sub_apply, hR, sub_self]
  have hyR : y R = x R - Γ R := by simp only [hydef, hFR, if_true]
  linarith [hy0 R, hΓx R]

/-- **The Neumann sum of the depth-one defect in closed form.** At a supersolution `x`, with a
positive charge and positive unnormalised shares, for any reference `Γ`:
`(I − D_x)⁻¹Ψ_def = Ψ₂ − (ξ − (x⁺ − Γ))`. Here `D_x` is the tangent map at `x`, `Ψ_def` the
depth-one defect, `Ψ₂` the certificate profile, `ξ = x − Γ` the error and `x⁺` the Newton step from
`x`. -/
theorem inv_one_sub_mulVec_chargedDepthOneDefect {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) (Γ : V → ℝ)
    {x : V → ℝ} (hx : G.IsSupersolution γ m x) :
    (1 - G.tangentMap γ m x)⁻¹ *ᵥ G.chargedDepthOneDefect γ m Γ x =
      G.chargedCertProfile γ m Γ x - (errorVec Γ x - (G.newtonStep γ m x - Γ)) := by
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hU := isUnit_det_one_sub_tangentMap hρ
  have hA := sub_newtonStep_isLeast_chargedFixedPoint hγ hm Γ x hx
  rw [chargedDepthOneDefect_eq_one_sub_mulVec, mulVec_sub, mulVec_mulVec,
    nonsing_inv_mul _ hU, one_mulVec, ← hA.2.1, hA.1]

/-- The certificate profile lies below the Newton gap: `Ψ₂(R) ≤ ξ(R) − (x⁺(R) − Γ(R))`, at a
supersolution, with a positive charge, positive unnormalised shares and `Γ` a nonnegative fixed
point. Here `Ψ₂` is the certificate profile, `ξ = x − Γ` the error and `x⁺` the Newton step from the
supersolution `x`. -/
theorem chargedCertProfile_le_newtonGap {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) (R : V) :
    G.chargedCertProfile γ m Γ x R ≤ x R - Γ R - (G.newtonStep γ m x R - Γ R) := by
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hB := chargedCertProfile_frame_bounds hγ hm hΓ x hx
  have henv := errorNorm_newtonStep_le_and_le_min hγ hm hΓ hx
  set μ := errorNorm Γ x with hμdef
  set xp := G.newtonStep γ m x with hxpdef
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hxpΓ : xp R - Γ R ≤ errorNorm Γ xp * Γ R := by
    have h := abs_le_weightedSupNorm_mul Γ (errorVec Γ xp) (hΓpos R)
    rw [← errorNorm_eq, errorVec_apply] at h
    exact (le_abs_self _).trans h
  have hn1 : errorNorm Γ xp ≤ μ / 2 := henv.1.trans (henv.2.1.trans (min_le_left _ _))
  have hhalf : xp R - Γ R ≤ μ * Γ R / 2 := by
    have := mul_le_mul_of_nonneg_right hn1 (hΓpos R).le
    linarith
  have hxpx : ∀ R, xp R ≤ x R := newtonStep_le_self hm hx hρ
  rw [chargedCertProfile_apply, errorVec_apply]
  refine max_le (by linarith [hhalf]) (max_le ?_ (by linarith [hxpx R]))
  have := hB.1 R
  linarith

/-- **The Neumann sum of the depth-one defect is nonpositive**, at a supersolution, with
a positive charge, positive unnormalised shares and `Γ` a nonnegative fixed point. -/
theorem inv_one_sub_mulVec_chargedDepthOneDefect_nonpos {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) (R : V) :
    ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.chargedDepthOneDefect γ m Γ x) R ≤ 0 := by
  rw [inv_one_sub_mulVec_chargedDepthOneDefect hγ hm Γ hx]
  simp only [Pi.sub_apply, errorVec_apply]
  linarith [chargedCertProfile_le_newtonGap hγ hm hΓ hx R]

/-- **Where the Neumann sum of the depth-one defect vanishes.** At a supersolution `x`, with a
positive charge, positive unnormalised shares and `Γ` a nonnegative fixed point:
`((I − D_x)⁻¹Ψ_def)(R) = 0` exactly when `ξ(R) = 0` or `x⁺(R) − Γ(R) = (D_Γ ξ)(R)`. Here `Ψ_def` is
the depth-one defect, `ξ = x − Γ` the error, `x⁺` the Newton step from `x`, and `D_x` and `D_Γ` the
tangent maps at `x` and at `Γ`. -/
theorem inv_one_sub_mulVec_chargedDepthOneDefect_eq_zero_iff {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) (R : V) :
    ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.chargedDepthOneDefect γ m Γ x) R = 0 ↔
      (errorVec Γ x R = 0 ∨
        G.newtonStep γ m x R - Γ R = (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) := by
  have hρ := realRadius_tangentMap_lt_one_of_isSupersolution hγ hm hx
  have hB := chargedCertProfile_frame_bounds hγ hm hΓ x hx
  have hΓx := ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hx
  have henv := errorNorm_newtonStep_le_and_le_min hγ hm hΓ hx
  have hμ : 0 ≤ errorNorm Γ x := by rw [errorNorm_eq]; exact weightedSupNorm_nonneg _ _
  have hle := chargedCertProfile_le_newtonGap hγ hm hΓ hx R
  have hpt : ((1 - G.tangentMap γ m x)⁻¹ *ᵥ G.chargedDepthOneDefect γ m Γ x) R =
      G.chargedCertProfile γ m Γ x R - (x R - Γ R - (G.newtonStep γ m x R - Γ R)) := by
    rw [inv_one_sub_mulVec_chargedDepthOneDefect hγ hm Γ hx]
    simp only [Pi.sub_apply, errorVec_apply]
  set μ := errorNorm Γ x with hμdef
  set xp := G.newtonStep γ m x with hxpdef
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hxpΓ : ∀ R, xp R - Γ R ≤ errorNorm Γ xp * Γ R := fun R => by
    have h := abs_le_weightedSupNorm_mul Γ (errorVec Γ xp) (hΓpos R)
    rw [← errorNorm_eq, errorVec_apply] at h
    exact (le_abs_self _).trans h
  have hxpx : ∀ R, xp R ≤ x R := newtonStep_le_self hm hx hρ
  have hΓxp : ∀ R, Γ R ≤ xp R := le_newtonStep hγ hm hΓ hx.1 hρ
  rw [hpt, errorVec_apply]
  constructor
  · intro h0
    by_contra hcon
    obtain ⟨hξ, hJ⟩ := not_or.mp hcon
    have hb : x R - Γ R - (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R < x R - Γ R - (xp R - Γ R) := by
      rcases (hB.1 R).lt_or_eq with h | h
      · linarith
      · exact absurd h hJ
    have ha : x R - Γ R - μ * Γ R / 2 < x R - Γ R - (xp R - Γ R) := by
      rcases hμ.lt_or_eq with hpos | hzero
      · have hs := henv.2.2 hpos
        have h1 : errorNorm Γ xp * Γ R < μ / 2 * Γ R :=
          mul_lt_mul_of_pos_right (henv.1.trans_lt hs) (hΓpos R)
        linarith [hxpΓ R]
      · exfalso
        have h := abs_le_weightedSupNorm_mul Γ (errorVec Γ x) (hΓpos R)
        rw [← errorNorm_eq, ← hμdef, ← hzero, zero_mul, errorVec_apply] at h
        exact hξ (abs_nonpos_iff.mp h)
    have hP : G.chargedCertProfile γ m Γ x R = x R - Γ R - (xp R - Γ R) := by linarith
    rw [chargedCertProfile_apply, errorVec_apply] at hP
    have hF0 : x R - Γ R - (xp R - Γ R) = 0 := by
      rcases max_choice (x R - Γ R - μ * Γ R / 2)
        (max (x R - Γ R - (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) 0) with h | h
      · rw [h] at hP; linarith
      · rw [h] at hP
        rcases max_choice (x R - Γ R - (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) 0 with h' | h'
        · rw [h'] at hP; linarith
        · rw [h'] at hP; linarith
    have hxR : xp R = x R := by linarith
    exact hξ (sub_eq_zero.mpr (eq_of_newtonStep_eq hγ hm hΓ hx hxR))
  · intro h
    have hP0 := chargedCertProfile_nonneg G γ m Γ x R
    rcases h with h | h
    · have h1 : x R = Γ R := by linarith
      have h2 : xp R = Γ R := le_antisymm (h1 ▸ hxpx R) (hΓxp R)
      have := hle
      rw [h1, h2] at this ⊢
      linarith
    · have h1 : x R - Γ R - (xp R - Γ R) ≤ G.chargedCertProfile γ m Γ x R := by
        rw [chargedCertProfile_apply, errorVec_apply, h]
        exact le_max_of_le_right (le_max_left _ _)
      linarith [hle]

omit [DecidableEq V] in
/-- **A lower bound for the tangent image of the certificate profile.** At a supersolution `x`, with
a positive charge, positive unnormalised shares and `Γ` a nonnegative fixed point, writing
`φ = Φ_{γ,m}(x)(R)`, `μ = ‖x − Γ‖_Γ` for the error in the weighted norm, `D_x` for the tangent map
at `x` and `Ψ₂` for the certificate profile: `φ·(φ − (1 + μ/2)·Γ(R)) ≤ (1 + μ)·Γ(R)·(D_xΨ₂)(R)`. -/
theorem mul_sub_le_tangentMap_mulVec_chargedCertProfile {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ} (hx : G.IsSupersolution γ m x)
    (R : V) :
    G.chargedPhiAtShares γ m x R *
        (G.chargedPhiAtShares γ m x R - (1 + errorNorm Γ x / 2) * Γ R) ≤
      (1 + errorNorm Γ x) * Γ R *
        (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R := by
  set μ := errorNorm Γ x with hμdef
  set φ := G.chargedPhiAtShares γ m x R with hφdef
  set P := G.chargedCertProfile γ m Γ x with hPdef
  have hμ : 0 ≤ μ := by rw [hμdef, errorNorm_eq]; exact weightedSupNorm_nonneg _ _
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hΓx := ChargedSolveDynamics.le_of_isSupersolution hγ hm hΓ hx
  have hξ : ∀ S, x S - Γ S ≤ μ * Γ S := fun S => by
    have h := abs_le_weightedSupNorm_mul Γ (errorVec Γ x) (hΓpos S)
    rw [← errorNorm_eq, errorVec_apply] at h
    exact (le_abs_self _).trans h
  have hn : (0 : ℝ) < (G.n R : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hAx : ∀ p : G.Production R, 0 < G.prodCharge γ x p :=
    fun p => ChargedSolveDynamics.prodCharge_pos hγ hx.1 p
  have hBW : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p :=
    fun p => ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 p
  have hφpos : 0 < φ := chargedPhiAtShares_pos hm hAx
  have hφ : φ = (G.n R : ℝ) / ∑ p, m R p * (G.prodCharge γ x p)⁻¹ :=
    chargedPhiAtShares_apply
  have hΓR : Γ R = (G.n R : ℝ) / ∑ p, m R p * (G.prodCharge γ Γ p)⁻¹ := by
    rw [← hΓ.2 R]; exact chargedPhiAtShares_apply
  have hsx : ∑ p, m R p * (G.prodCharge γ x p)⁻¹ = (G.n R : ℝ) / φ := by
    have hs0 : ∑ p, m R p * (G.prodCharge γ x p)⁻¹ ≠ 0 := fun h => by
      rw [h, div_zero] at hφ; linarith
    rw [eq_div_iff hφpos.ne', hφ, mul_div_cancel₀ _ hs0]
  have hsΓ : ∑ p, m R p * (G.prodCharge γ Γ p)⁻¹ = (G.n R : ℝ) / Γ R := by
    have hs0 : ∑ p, m R p * (G.prodCharge γ Γ p)⁻¹ ≠ 0 := fun h => by
      have := hΓpos R
      rw [h, div_zero] at hΓR; linarith
    rw [eq_div_iff (hΓpos R).ne', hΓR, mul_div_cancel₀ _ hs0]
  have hTexp : (G.tangentMap γ m x *ᵥ P) R = φ ^ 2 / (G.n R : ℝ) *
      ∑ p, m R p * (∑ S, (G.mult R p S : ℝ) * P S) / (G.prodCharge γ x p) ^ 2 := by
    simp only [mulVec, dotProduct, tangentMap_apply, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => ?_
    ring
  set c := 1 + μ / 2 with hcdef
  have hper : ∀ p : G.Production R, m R p * (G.prodCharge γ Γ p)⁻¹ - c * (m R p * (G.prodCharge γ x
      p)⁻¹)
      ≤ (1 + μ) * (m R p * (∑ S, (G.mult R p S : ℝ) * P S) / (G.prodCharge γ x p) ^ 2) := by
    intro p
    set A := G.prodCharge γ x p with hAdef
    set B := G.prodCharge γ Γ p with hBdef
    set Pp := ∑ S, (G.mult R p S : ℝ) * P S with hPpdef
    set sx := ∑ S, (G.mult R p S : ℝ) * x S with hsxdef
    set sW := ∑ S, (G.mult R p S : ℝ) * Γ S with hsΓdef
    have hA : A = γ R p + sx := rfl
    have hB : B = γ R p + sW := rfl
    have hApos : 0 < A := hAx p
    have hBpos : 0 < B := hBW p
    have hγp : 0 < γ R p := hγ R p
    have hsΓ0 : 0 ≤ sW := Finset.sum_nonneg fun S _ =>
      mul_nonneg (Nat.cast_nonneg _) (hΓpos S).le
    have hPp0 : 0 ≤ Pp := Finset.sum_nonneg fun S _ =>
      mul_nonneg (Nat.cast_nonneg _) (chargedCertProfile_nonneg G γ m Γ x S)
    have hPp1 : sx - sW - μ / 2 * sW ≤ Pp := by
      have e : ∀ S, (G.mult R p S : ℝ) * (x S - Γ S - μ * Γ S / 2) =
          (G.mult R p S : ℝ) * x S - (G.mult R p S : ℝ) * Γ S -
            μ / 2 * ((G.mult R p S : ℝ) * Γ S) := fun S => by ring
      have h := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (show x S - Γ S - μ * Γ S / 2 ≤ P S by
          rw [hPdef, chargedCertProfile_apply, errorVec_apply]; exact le_max_left _ _)
          (Nat.cast_nonneg (G.mult R p S))
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
      exact h
    have hsx : sx - sW ≤ μ * sW := by
      have e : ∀ S, (G.mult R p S : ℝ) * (x S - Γ S) =
          (G.mult R p S : ℝ) * x S - (G.mult R p S : ℝ) * Γ S := fun S => by ring
      have e2 : ∀ S, (G.mult R p S : ℝ) * (μ * Γ S) = μ * ((G.mult R p S : ℝ) * Γ S) :=
        fun S => by ring
      have h := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hξ S) (Nat.cast_nonneg (G.mult R p S))
      simp only [e, e2, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
      exact h
    have h2 : (A - c * B) * A ≤ (1 + μ) * Pp * B := by
      rcases le_or_gt (A - c * B) 0 with hneg | hpos
      · nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + μ) hPp0) hBpos.le]
      · have h3 : A - c * B ≤ Pp := by rw [hA, hB, hcdef]; nlinarith
        have h4 : A ≤ (1 + μ) * B := by rw [hA, hB]; nlinarith
        nlinarith
    have h5 : (A - c * B) / (A * B) ≤ (1 + μ) * Pp / A ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h6 : B⁻¹ - c * A⁻¹ = (A - c * B) / (A * B) := by
      field_simp
    have h7 := mul_le_mul_of_nonneg_left (h6 ▸ h5) (hm R p).le
    calc m R p * B⁻¹ - c * (m R p * A⁻¹) = m R p * (B⁻¹ - c * A⁻¹) := by ring
      _ ≤ m R p * ((1 + μ) * Pp / A ^ 2) := h7
      _ = (1 + μ) * (m R p * Pp / A ^ 2) := by ring
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hper p
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsx, hsΓ] at hsum
  have hk := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ φ ^ 2 * Γ R / (G.n R : ℝ) by have := hΓpos R; positivity)
  have hl : φ ^ 2 * Γ R / (G.n R : ℝ) * ((G.n R : ℝ) / Γ R - c * ((G.n R : ℝ) / φ)) =
      φ * (φ - c * Γ R) := by
    have := hΓpos R
    field_simp
  rw [hl] at hk
  rw [hTexp]
  calc φ * (φ - c * Γ R) ≤ _ := hk
    _ = _ := by ring

omit [DecidableEq V] in
/-- The depth-one defect at a supersolution `x` is at most the positive part of
`Φ_{γ,m}(x)(R) − (1 + ξ^rel_∞/2)·Γ(R) − (D_x Ψ₂)(R)` (positive charge, positive unnormalised shares,
`Γ` a nonnegative fixed point). Here `ξ^rel_∞ = ‖x − Γ‖_Γ`, `D_x` is the tangent map at `x` and `Ψ₂`
the certificate profile. -/
theorem chargedDepthOneDefect_le_max {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V
        → ℝ}
    (hx : G.IsSupersolution γ m x) (R : V) :
    G.chargedDepthOneDefect γ m Γ x R ≤
      max (G.chargedPhiAtShares γ m x R - (1 + errorNorm Γ x / 2) * Γ R -
        (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R) 0 := by
  have hm0 : ∀ R p, 0 ≤ m R p := fun R p => (hm R p).le
  have hmaster := chargedPhiAtShares_eq_add_mulVec_sub_remainder hγ hm hΓ hx.1
  have hrem := remainder_nonneg (fun R p => (hγ R p).le) hm0 Γ hx.1
  have hT0 : ∀ R, 0 ≤ (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R :=
    Matrix.mulVec_nonneg (ChargedSolveAnalytic.tangentMap_nonneg hm0 x)
      (chargedCertProfile_nonneg G γ m Γ x)
  set μ := errorNorm Γ x with hμdef
  have hm1 := congrFun hmaster R
  simp only [Pi.add_apply, Pi.sub_apply] at hm1
  have he : 0 ≤ G.residual γ m x R := by rw [residual_apply]; linarith [hx.2 R]
  have hM1 := le_max_left (G.chargedPhiAtShares γ m x R - (1 + μ / 2) * Γ R -
      (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R) 0
  have hM2 := le_max_right (G.chargedPhiAtShares γ m x R - (1 + μ / 2) * Γ R -
      (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R) 0
  rw [chargedDepthOneDefect_apply, chargedCertProfile_apply, errorVec_apply]
  rw [residual_apply] at he ⊢
  have := hT0 R
  have := hrem R
  set M := max (G.chargedPhiAtShares γ m x R - (1 + μ / 2) * Γ R -
      (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R) 0
  have key : max (x R - Γ R - μ * Γ R / 2)
      (max (x R - Γ R - (G.tangentMap γ m Γ *ᵥ (x - Γ)) R) 0) ≤
      x R - G.chargedPhiAtShares γ m x R +
        (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R + M :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have hξv : errorVec Γ x = x - Γ := rfl
  rw [hξv]
  linarith

/-- **Where the depth-one test holds.** At a supersolution `x`, with a positive charge, positive
unnormalised shares and `Γ` a nonnegative fixed point: the depth-one test holds at every rule `R`
whose rule ratio `υ_R = Φ_{γ,m}(x)(R)/Γ(R)` is at most `1 + ξ^rel_∞/2`, with `ξ^rel_∞ = ‖x − Γ‖_Γ`.
-/
theorem chargedDepthRuleAt_one_of_ruleRatio_le {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) {R : V} (hR : G.ruleRatio γ m Γ x R ≤ 1 + errorNorm Γ x / 2) :
    G.ChargedDepthRuleAt γ m Γ x 1 R := by
  have hm0 : ∀ R p, 0 ≤ m R p := fun R p => (hm R p).le
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hT0 : ∀ R, 0 ≤ (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R :=
    Matrix.mulVec_nonneg (ChargedSolveAnalytic.tangentMap_nonneg hm0 x)
      (chargedCertProfile_nonneg G γ m Γ x)
  rw [chargedDepthRuleAt_one_iff]
  rw [ruleRatio_apply, div_le_iff₀ (hΓpos R)] at hR
  refine (chargedDepthOneDefect_le_max hγ hm hΓ hx R).trans (max_le ?_ le_rfl)
  linarith [hT0 R]

omit [DecidableEq V] in
/-- **The cap on the depth-one defect.** At a supersolution `x`, with a positive charge,
positive unnormalised shares and `Γ` a nonnegative fixed point, with
`μ = ξ^rel_∞ = errorNorm Γ x`: the depth-one defect is at most `μ²/(16(1 + μ))·Γ(R)` at every
rule. -/
theorem chargedDepthOneDefect_le_errorNorm_sq {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) (R : V) :
    G.chargedDepthOneDefect γ m Γ x R ≤
      errorNorm Γ x ^ 2 / (16 * (1 + errorNorm Γ x)) * Γ R := by
  have hμ : 0 ≤ errorNorm Γ x := by rw [errorNorm_eq]; exact weightedSupNorm_nonneg _ _
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ
  have hbranch := chargedDepthOneDefect_le_max hγ hm hΓ hx R
  set μ := errorNorm Γ x with hμdef
  refine hbranch.trans (max_le ?_ (by have := hΓpos R; positivity))
  have hlow := mul_sub_le_tangentMap_mulVec_chargedCertProfile hγ hm hΓ hx R
  rw [← hμdef] at hlow
  set φ := G.chargedPhiAtShares γ m x R
  set t := (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R
  set w := Γ R
  have hw : 0 < w := hΓpos R
  have h1 : w * ((φ - (1 + μ / 2) * w - t) * (16 * (1 + μ))) ≤ w * (μ ^ 2 * w) := by
    nlinarith [sq_nonneg ((φ - (1 + μ / 2) * w) - ((1 + μ) * w - φ))]
  have h2 := le_of_mul_le_mul_left h1 hw
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- At a positive charge, a share vector and a supersolution, the contraction factor
`⨆ R, (1 − 1/tot R)` of the charged depth operator is below one, with `tot` the total vector. -/
theorem iSup_one_sub_one_div_chargedCertTotal_lt_one {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {x : V → ℝ}
    (hx : G.IsSupersolution γ m x) : ⨆ R, (1 : ℝ) - (1 : ℝ) / G.chargedCertTotal γ m x R < (1 : ℝ)
        :=
  Real.iSup_one_sub_one_div_lt_one (chargedCertTotal_pos hγ hm.1 hx)

end Skeleton

end PricedGrammars

end DepthOneDefect
