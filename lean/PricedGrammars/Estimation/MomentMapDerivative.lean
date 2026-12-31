/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.SoftmaxChartSmooth
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Solver.SolveSensitivity

/-!
# The derivative of the solved charges in the share logits

At a positive charge `γ`, on a productive skeleton, the solved charges
`Γ̄(η) = Γ̄_{γ,σ(η)}` (the moment map: the from-zero solves at the softmax shares of the
logits `η`) are differentiable at every logit vector, and their derivative along a logit direction
`dη` is the closed-form logit tangent `(I − J)⁻¹·∂_mΦ(Γ̄)·(Dσ(η)·dη)`. Along the coordinate
direction of a production `p` of a rule `R`, the multiplier differential of the softmax direction is
concentrated on `R`, where it is the logit source `P(p|R)·(Γ̄(p) − Γ̄(R))`; so each column of the
residual Jacobian is the resolvent column of `R` times that source, its entry at a start `s` is the
solver visitation from `s` times the source, and the columns of one rule sum to zero.

## Main results

* `Skeleton.shareDeriv_eq_softmaxDifferential`,
  `Skeleton.shareBlockCLM_apply_eq_softmaxDifferential` — the derivative of the share
  softmax is the explicit softmax differential.
* `Skeleton.hasFDerivAt_momentMap`, `Skeleton.fderiv_momentMap_apply` — the moment
  map is differentiable and its derivative is the logit tangent.
* `Skeleton.shareDifferential_softmaxDifferential_apply`,
  `Skeleton.shareDifferential_softmaxDifferential_prodBasis` — the multiplier differential
  along a softmax direction is the logit source contracted with the direction; along a coordinate
  direction it is the one-hot vector of the rule carrying the source.
* `Skeleton.sum_logitSource` — the logit source of a rule sums to zero.
* `Skeleton.residualJacobian_apply_eq_mulVec`, `Skeleton.residualJacobian_apply_eq_mul`,
  `Skeleton.residualJacobian_apply_eq_solverVisitation_mul`,
  `Skeleton.sum_residualJacobian` — the columns of the residual Jacobian.
* `Skeleton.cutIf_residualJacobian_columns` — the four column statements on either
  arm of an admissible grammar.

## Modeling decisions

* **General skeleton first.** Every derivative statement is proved on an arbitrary skeleton `H`,
  productive, at a positive charge `γ`; the admissible-grammar statement instantiates
  it at the priced skeleton `G.cutIf cut`.
* **Pricing coordinates.** The objects are the charge, the softmax shares, the solved charges and
  their differentials; the pricing output enters only through the logit source, as an output.
* **Decidable equality of productions is an argument**, as in the definitions of the coordinate
  directions and the residual Jacobian.

## Scope

First derivatives in the logits only, at a positive charge on a productive skeleton.
No second-order information and no bound on the size of the derivative.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### The derivative of the share softmax -/

/-- The softmax block contracted against a logit direction is the explicit softmax differential
`σ_p·(dη_p − n_R⁻¹·Σ_q σ_q·dη_q)`, with `σ` the softmax shares at `η` and `n_R` the production count
of the rule `R` of `p`. -/
theorem shareDeriv_eq_softmaxDifferential (G : Skeleton V) (η dη : G.ProdFun) :
    ChartBJacobian.shareDeriv G η dη = G.softmaxDifferential η dη := by
  funext R p
  have hn : (G.n R : ℝ) ≠ 0 := by
    have : 0 < G.n R := Fintype.card_pos_iff.mpr ⟨p⟩
    exact_mod_cast this.ne'
  have hsum : (∑ q : G.Production R, G.softmaxShare η R q * dη R q) / (G.n R : ℝ) =
      ∑ r : G.Production R, dη R r * SoftmaxVisitation.softmaxProb G η R r := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ChartBJacobian.softmaxShare_eq]
    field_simp
  rw [softmaxDifferential_apply, hsum, ChartBJacobian.softmaxShare_eq]
  simp only [ChartBJacobian.shareDeriv, SoftmaxVisitation.softmaxDeriv]
  ring

/-- The derivative of the share softmax, applied to a logit direction, is the explicit
softmax differential. -/
theorem shareBlockCLM_apply_eq_softmaxDifferential (G : Skeleton V) (η dη : G.ProdFun) :
    SoftmaxChartSmooth.shareBlockCLM G η dη = G.softmaxDifferential η dη := by
  rw [SoftmaxChartSmooth.shareBlockCLM_apply, shareDeriv_eq_softmaxDifferential]

/-! ### The derivative of the moment map -/

section Moment

variable {H : Skeleton V}

/-- **The moment map is differentiable.** On a productive skeleton, at a positive
charge, the solved charges `η ↦ Γ̄_{γ,σ(η)}` have at every logit vector the derivative "the
derivative of the joint solve at `(γ, σ(η))` along the charge direction `0` and the share direction
given by the softmax derivative". -/
theorem hasFDerivAt_momentMap (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) :
    HasFDerivAt (H.momentMap γ)
      ((fderiv ℝ (fun q : H.ProdFun × H.ProdFun => H.chargedLfp q.1 q.2)
          (γ, H.softmaxShare η)).comp
        ((0 : H.ProdFun →L[ℝ] H.ProdFun).prod (SoftmaxChartSmooth.shareBlockCLM H η))) η := by
  have hS : DifferentiableAt ℝ (fun q : H.ProdFun × H.ProdFun => H.chargedLfp q.1 q.2)
      (γ, H.softmaxShare η) :=
    (ChargedSolveAnalytic.analyticAt_chargedLfp hG hγ
      (H.softmaxShare_pos η)).differentiableAt
  have hin : HasFDerivAt (fun η' : H.ProdFun => (γ, H.softmaxShare η'))
      ((0 : H.ProdFun →L[ℝ] H.ProdFun).prod (SoftmaxChartSmooth.shareBlockCLM H η)) η :=
    (hasFDerivAt_const γ η).prodMk (SoftmaxChartSmooth.hasFDerivAt_softmaxShare H η)
  exact hS.hasFDerivAt.comp η hin

/-- The moment map is differentiable at every logit vector, on a productive skeleton at a positive
charge. -/
theorem differentiableAt_momentMap (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) :
    DifferentiableAt ℝ (H.momentMap γ) η :=
  (hasFDerivAt_momentMap hG hγ η).differentiableAt

/-- **The derivative of the moment map is the logit tangent**: `DΓ̄(η)·dη = (I −
J)⁻¹·∂_mΦ(Γ̄)·(Dσ(η)·dη)`. Here `H` is productive and `γ` a positive charge. -/
theorem fderiv_momentMap_apply [DecidableEq V] (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η dη : H.ProdFun) :
    fderiv ℝ (H.momentMap γ) η dη = H.logitTangent γ η dη := by
  rw [(hasFDerivAt_momentMap hG hγ η).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, _root_.zero_apply,
    SolveSensitivity.fderiv_chargedLfp_share hG hγ (H.softmaxShare_pos η),
    shareBlockCLM_apply_eq_softmaxDifferential, logitTangent_eq_shareDifferential]

end Moment

/-! ### The logit source -/

section Source

variable {H : Skeleton V}

/-- **The harmonic identity at the softmax shares**: at a rule, the from-zero solve is the harmonic
mean of the solved charges through the productions under the shares, `Σ_q σ_q/Γ̄(q) = n_R/Γ̄(R)`.
Here `H` is productive and `γ` a positive charge. -/
theorem sum_softmaxShare_mul_inv_prodCharge (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) {R : V} (p : H.Production R) :
    ∑ q : H.Production R, H.softmaxShare η R q *
        (H.prodCharge γ (H.chargedLfp γ (H.softmaxShare η)) q)⁻¹ =
      (H.n R : ℝ) / H.chargedLfp γ (H.softmaxShare η) R := by
  have hW :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          (H.softmaxShare_pos η) hG
  have hnR : H.n R ≠ 0 := (Fintype.card_pos_iff.mpr ⟨p⟩).ne'
  have hpos : 0 < ∑ q : H.Production R, H.softmaxShare η R q *
      (H.prodCharge γ (H.chargedLfp γ (H.softmaxShare η)) q)⁻¹ :=
    sum_mul_inv_prodCharge_pos (H.softmaxShare_pos η)
      (fun q => ChargedSolveDynamics.prodCharge_pos hγ hW.1 q)
  have hfix := hW.2 R
  rw [chargedPhiAtShares] at hfix
  rw [← hfix]
  field_simp

/-- The from-zero solve of a rule is strictly positive at the softmax shares, on a productive
skeleton at a positive charge. -/
theorem chargedLfp_softmaxShare_pos (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) {R : V} (p : H.Production R) :
    0 < H.chargedLfp γ (H.softmaxShare η) R := by
  have hW :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          (H.softmaxShare_pos η) hG
  have hnR : H.n R ≠ 0 := (Fintype.card_pos_iff.mpr ⟨p⟩).ne'
  rw [← hW.2 R]
  exact chargedPhiAtShares_pos (H.softmaxShare_pos η)
    (fun q => ChargedSolveDynamics.prodCharge_pos hγ hW.1 q)

/-- **The multiplier differential along a softmax direction** is the logit source contracted with
the direction: `Σ_p ∂_{m_p}Φ(Γ̄)(R)·(Dσ(η)·e)_p = Σ_p P(p|R)·(Γ̄(p) − Γ̄(R))·e_p`. Here `H` is
productive and `γ` a positive charge. -/
theorem shareDifferential_softmaxDifferential_apply (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η e : H.ProdFun) (R : V) :
    H.shareDifferential γ (H.softmaxShare η) (H.chargedLfp γ (H.softmaxShare η))
        (H.softmaxDifferential η e) R =
      ∑ p : H.Production R, H.logitSource γ (H.softmaxShare η) R p * e R p := by
  obtain ⟨p₀⟩ : Nonempty (H.Production R) := inferInstance
  have hΓ :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          (H.softmaxShare_pos η) hG
  have hn : (H.n R : ℝ) ≠ 0 := by
    have : 0 < H.n R := Fintype.card_pos_iff.mpr ⟨p₀⟩
    exact_mod_cast this.ne'
  have hΓR := chargedLfp_softmaxShare_pos hG hγ η p₀
  have hkey := sum_softmaxShare_mul_inv_prodCharge hG hγ η p₀
  set m := H.softmaxShare η with hm
  set Γ := H.chargedLfp γ m with hΓdef
  have hw : ∀ q : H.Production R, 0 < H.prodCharge γ Γ q :=
    fun q => ChargedSolveDynamics.prodCharge_pos hγ hΓ.1 q
  set S := ∑ q : H.Production R, m R q * e R q with hS
  have hL : H.shareDifferential γ m Γ (H.softmaxDifferential η e) R =
      Γ R ^ 2 / (H.n R : ℝ) * (S / (H.n R : ℝ)) *
          ∑ q : H.Production R, m R q * (H.prodCharge γ Γ q)⁻¹ -
        Γ R ^ 2 / (H.n R : ℝ) * ∑ q : H.Production R, m R q * e R q / H.prodCharge γ Γ q := by
    simp only [shareDifferential_apply, sharePartial_apply, softmaxDifferential_apply, hΓ.2 R]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := (hw q).ne'
    rw [← hm, ← hS]
    field_simp
    ring
  have hR' : ∑ p : H.Production R, H.logitSource γ m R p * e R p =
      Γ R / (H.n R : ℝ) * S -
        Γ R ^ 2 / (H.n R : ℝ) * ∑ q : H.Production R, m R q * e R q / H.prodCharge γ Γ q := by
    rw [hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := (hw q).ne'
    rw [logitSource_apply, pricingOutput_apply, prodChargeFun_apply]
    change m R q * Γ R / ((H.n R : ℝ) * H.prodCharge γ Γ q) * (H.prodCharge γ Γ q - Γ R) * e R q = _
    field_simp
  rw [hL, hR', hkey]
  field_simp

/-- **The logit source of a rule sums to zero**: `Σ_p P(p|R)·(Γ̄(p) − Γ̄(R)) = 0`. Here `H` is
productive and `γ` a positive charge. -/
theorem sum_logitSource (hG : H.Productive) {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    (η : H.ProdFun) (R : V) :
    ∑ p : H.Production R, H.logitSource γ (H.softmaxShare η) R p = 0 := by
  have h := shareDifferential_softmaxDifferential_apply hG hγ η (fun _ _ => 1) R
  simp only [mul_one] at h
  rw [← h, shareDifferential_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hnR : H.n R ≠ 0 := (Fintype.card_pos_iff.mpr ⟨p⟩).ne'
  have hn : (H.n R : ℝ) ≠ 0 := by exact_mod_cast hnR
  rw [softmaxDifferential_apply]
  simp only [mul_one]
  rw [H.softmaxShare_isShareNormalized η R, div_self hn, sub_self, mul_zero, mul_zero]

end Source

/-! ### The columns of the residual Jacobian -/

section Columns

variable [DecidableEq V]

/-- Contracting a production function with the coordinate direction of `⟨R₀, p₀⟩` at a rule `R`
reads its value at `p₀` when `R = R₀`, and `0` otherwise. -/
theorem sum_mul_prodBasis (G : Skeleton V) [DecidableEq (Σ R : V, G.Production R)]
    (f : G.ProdFun) (R₀ : V) (p₀ : G.Production R₀) (R : V) :
    ∑ p : G.Production R, f R p * G.prodBasis ⟨R₀, p₀⟩ R p = (Pi.single R₀ (f R₀ p₀) : V → ℝ) R
        := by
  by_cases hR : R = R₀
  · subst hR
    rw [Pi.single_eq_same, Finset.sum_eq_single p₀]
    · simp [prodBasis_eq, Sigma.curry]
    · intro q _ hq
      have hne : (⟨R, q⟩ : Σ R : V, G.Production R) ≠ ⟨R, p₀⟩ := fun h => hq (sigma_mk_injective h)
      simp [prodBasis_eq, Sigma.curry, hne]
    · intro h
      exact absurd (Finset.mem_univ p₀) h
  · rw [Pi.single_eq_of_ne hR]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hne : (⟨R, q⟩ : Σ R : V, G.Production R) ≠ ⟨R₀, p₀⟩ := fun h => hR (congrArg Sigma.fst h)
    simp [prodBasis_eq, Sigma.curry, hne]

variable {H : Skeleton V} [DecidableEq (Σ R : V, H.Production R)]

/-- **The multiplier differential along a coordinate softmax direction** is concentrated on the rule
of the production, where it is the logit source: `∂_mΦ(Γ̄)·(Dσ(η)·e_p) = e_R·P(p|R)·(Γ̄(p) −
Γ̄(R))`. Here `H` is productive and `γ` a positive charge. -/
theorem shareDifferential_softmaxDifferential_prodBasis (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (R : V) (p : H.Production R) :
    H.shareDifferential γ (H.softmaxShare η) (H.chargedLfp γ (H.softmaxShare η))
        (H.softmaxDifferential η (H.prodBasis ⟨R, p⟩)) =
      Pi.single R (H.logitSource γ (H.softmaxShare η) R p) := by
  funext T
  rw [shareDifferential_softmaxDifferential_apply hG hγ, sum_mul_prodBasis]

/-- **A column of the residual Jacobian** is the resolvent applied to the one-hot vector of the rule
carrying the logit source: `J_res[·, p] = (I − J)⁻¹·e_R·P(p|R)·(Γ̄(p) − Γ̄(R))`. Here `H` is
productive and `γ` a positive charge. -/
theorem residualJacobian_apply_eq_mulVec (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (S R : V) (p : H.Production R) :
    H.residualJacobian γ η S ⟨R, p⟩ =
      ((1 - H.solverJacobian γ (H.softmaxShare η))⁻¹ *ᵥ
        Pi.single R (H.logitSource γ (H.softmaxShare η) R p)) S := by
  rw [residualJacobian_apply, fderiv_momentMap_apply hG hγ,
    logitTangent_eq_shareDifferential, shareDifferential_softmaxDifferential_prodBasis hG hγ]

/-- An entry of the residual Jacobian is a resolvent entry times the logit source: `J_res[S, p] = (I
− J)⁻¹[S, R]·P(p|R)·(Γ̄(p) − Γ̄(R))`. Here `H` is productive and `γ` a positive charge. -/
theorem residualJacobian_apply_eq_mul (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (S R : V) (p : H.Production R) :
    H.residualJacobian γ η S ⟨R, p⟩ =
      (1 - H.solverJacobian γ (H.softmaxShare η))⁻¹ S R *
        H.logitSource γ (H.softmaxShare η) R p := by
  rw [residualJacobian_apply_eq_mulVec hG hγ]
  simp [mulVec, dotProduct, Pi.single_apply]

omit [DecidableEq (Σ R : V, H.Production R)] in
/-- The solver visitation from `s` reads the row `s` of the resolvent of the solver Jacobian `J`:
`u_s(R) = (I − J)⁻¹[s, R]`. -/
theorem solverVisitation_apply_eq (γ m : H.ProdFun) (s R : V) :
    H.solverVisitation γ m s R = (1 - H.solverJacobian γ m)⁻¹ s R := by
  have h : (1 - (H.solverJacobian γ m)ᵀ) = (1 - H.solverJacobian γ m)ᵀ := by
    rw [transpose_sub, transpose_one]
  rw [solverVisitation_eq, h, ← transpose_nonsing_inv]
  simp [mulVec, dotProduct, Pi.single_apply]

/-- **The derivative of a solved charge at a start `s`** along a coordinate logit direction is the
solver visitation from `s` times the logit source: `∂Γ̄(s)/∂η_p = u_s(R)·P(p|R)·(Γ̄(p) − Γ̄(R))`.
Here `H` is productive and `γ` a positive charge. -/
theorem residualJacobian_apply_eq_solverVisitation_mul (hG : H.Productive)
    {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (s R : V) (p : H.Production R) :
    H.residualJacobian γ η s ⟨R, p⟩ =
      H.solverVisitation γ (H.softmaxShare η) s R * H.logitSource γ (H.softmaxShare η) R p := by
  rw [residualJacobian_apply_eq_mul hG hγ, solverVisitation_apply_eq]

omit [DecidableEq V] in
/-- **The columns of one rule sum to zero** (gauge): `Σ_p J_res[S, p] = 0` for `p` ranging over the
productions of a rule `R`, at every charge `γ` and all logits `η`: the moment map does not move
along a gauge direction, and where it is not differentiable the residual Jacobian is the zero
matrix. -/
theorem sum_residualJacobian (γ η : H.ProdFun) (S R : V) :
    ∑ p : H.Production R, H.residualJacobian γ η S ⟨R, p⟩ = 0 := by
  classical
  have hv : ∑ p : H.Production R, H.prodBasis ⟨R, p⟩ =
      H.gaugeShift 0 (Pi.single R (1 : ℝ)) := by
    funext T q
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [prodBasis_eq, Sigma.curry, Pi.single_apply, gaugeShift_apply, Pi.zero_apply,
      zero_add]
    by_cases hT : T = R
    · subst hT
      simp
    · simp [hT]
  have h0 : fderiv ℝ (H.momentMap γ) η (H.gaugeShift 0 (Pi.single R (1 : ℝ))) = 0 := by
    by_cases hd : DifferentiableAt ℝ (H.momentMap γ) η
    · have h : (fun t : ℝ => H.momentMap γ (η + t • H.gaugeShift 0 (Pi.single R (1 : ℝ)))) =
          fun _ => H.momentMap γ η := by
        funext t
        rw [← H.momentMap_gaugeShift γ η (t • Pi.single R (1 : ℝ))]
        congr 1
        funext T q
        simp
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const
        (H.gaugeShift 0 (Pi.single R (1 : ℝ)))).const_add η
      have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ =>
        η + t • H.gaugeShift 0 (Pi.single R (1 : ℝ))) (l := H.momentMap γ)
        (l' := fderiv ℝ (H.momentMap γ) η) (by simpa using hd.hasFDerivAt) h1
      rw [one_smul] at h2
      exact h2.unique (by simpa only [Function.comp_def, h] using hasDerivAt_const (0 : ℝ) _)
    · rw [fderiv_zero_of_not_differentiableAt hd]
      rfl
  simp only [residualJacobian_apply]
  rw [← Finset.sum_apply, ← map_sum, hv, h0, Pi.zero_apply]

end Columns

/-! ### The admissible grammar, on either arm -/

section Accepted

variable [DecidableEq V]

/-- **The columns of the residual Jacobian at an admissible grammar**, on either arm (the priced
skeleton `G.cutIf cut`): the multiplier differential along the coordinate softmax
direction of `p` is the one-hot vector of its rule `R` carrying the logit source
`P(p|R)·(Γ̄(p) − Γ̄(R))`; the column of `p` is the resolvent applied to it; its entry at the start
`s` is the solver visitation from `s` times the source; and the columns of each rule sum to
zero. -/
theorem cutIf_residualJacobian_columns {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (η : G.ProdFun) :
    (∀ R (p : G.Production R),
      (G.cutIf cut).shareDifferential γ ((G.cutIf cut).softmaxShare η)
          ((G.cutIf cut).momentMap γ η)
          ((G.cutIf cut).softmaxDifferential η ((G.cutIf cut).prodBasis ⟨R, p⟩)) =
        Pi.single R
          ((G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p)) ∧
    (∀ (S R : V) (p : G.Production R),
      (G.cutIf cut).residualJacobian γ η S ⟨R, p⟩ =
        ((1 - (G.cutIf cut).solverJacobian γ ((G.cutIf cut).softmaxShare η))⁻¹ *ᵥ
          Pi.single R
            ((G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p)) S) ∧
    (∀ R (p : G.Production R),
      (G.cutIf cut).residualJacobian γ η s ⟨R, p⟩ =
        (G.cutIf cut).solverVisitation γ ((G.cutIf cut).softmaxShare η) s R *
          (G.cutIf cut).logitSource γ ((G.cutIf cut).softmaxShare η) R p) ∧
    (∀ S R : V, ∑ p : G.Production R, (G.cutIf cut).residualJacobian γ η S ⟨R, p⟩ = 0) := by
  have hG := G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  exact ⟨fun R p => shareDifferential_softmaxDifferential_prodBasis hG hγ η R p,
    fun S R p => residualJacobian_apply_eq_mulVec hG hγ η S R p,
    fun R p => residualJacobian_apply_eq_solverVisitation_mul hG hγ η s R p,
    fun S R => sum_residualJacobian (H := G.cutIf cut) γ η S R⟩

end Accepted

end Skeleton

end PricedGrammars
