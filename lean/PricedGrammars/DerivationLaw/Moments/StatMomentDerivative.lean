/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareTuning
import Mathlib.Analysis.Calculus.Deriv.Prod
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# The derivative of a statistic's mean vector in the share logits

For a real (signed) per-production statistic `y`, the mean vector `φ^y(η)` is the accumulated
value of `y` under the chart output `P = chart γ (σ(η))` (the `statMomentMap`).
At a positive charge on a productive skeleton it is differentiable in the logits, it
is linear in `y`, it is the solved-charge vector `Γ̄(η)` at `y = γ`, and its derivative along the
coordinate direction of a production `p` of a rule `R` is
`∂φ^y(s)/∂η_p = v_s(R)·P(p|R)·(y_φ(p) − φ^y(R)·Γ̄(p)/Γ̄(R)) + Σ_S g_s(S)·∂Γ̄(S)/∂η_p`, with `v_s`
the tree-law visitation from `s`, `y_φ(p) = y(p) + Σ_S c_p(S)·φ^y(S)` the conditional mean of the
statistic, and `g_s(S) = v_s(S)·φ^y(S)/Γ̄(S) − Σ_{R'} v_s(R') Σ_{q∈R'} P(q|R')·y_φ(q)·c_q(S)/Γ̄(q)`.

## Main definitions

* `Skeleton.logitChartTangent` — the derivative of the chart output `P(q|T)` along a logit
  direction, in closed form.

## Main results

* `Skeleton.expectedCharge_linear` — the expected charge `Γ̄^y_Q` of a law is
  linear in the charge slot at a subcritical law.
* `Skeleton.statMomentMap_linear`, `Skeleton.statMomentMap_self` — the statistic
  moment map is linear in the statistic and is the moment map at the charge itself.
* `Skeleton.differentiableAt_statMomentMap` — it is differentiable in the logits for every
  signed statistic.
* `Skeleton.statJacobian_linear`, `Skeleton.statJacobian_self` — its Jacobian is
  linear in the statistic and is the residual Jacobian at the charge itself.
* `Skeleton.hasDerivAt_chart_line`, `Skeleton.fderiv_statMomentMap_apply_eq` — the
  chart output and the affine identity `φ^y = d^y + M·φ^y` differentiated along a logit direction.
* `Skeleton.meanTreeLawVisitation_softmaxShare_eq`, `Skeleton.apply_eq_dotProduct_of_affine`
  — the tree-law visitation solves `v_s = 𝟙_s + Mᵀ·v_s`, and reads a solution of `x = b + M·x` at
  `s` as `v_s·b`.
* `Skeleton.statJacobian_apply_eq` — the first-moment gradient formula.
* `Skeleton.cutIf_statJacobian` — the three statements on either arm of an admissible
  grammar.

## Modeling decisions

* **Signed statistics.** The analyticity of the expected charge is at a positive
  charge; a signed statistic is the difference of two positive ones (`y + c` and `c` with
  `c = |y| + 1`), and the expected charge is linear in the charge slot at a subcritical
  law.
* **Differentiation through the fixed point.** The formula is obtained by differentiating the
  affine identity `φ^y = d^y + M·φ^y` of the expected charge and the pricing identity
  `P(p|R) = m_p·Γ̄(R)/(n_R·Γ̄(p))` along the coordinate line, then contracting with the mean
  tree-law visitation, which solves `v_s = 𝟙_s + Mᵀ·v_s`.
* **Pricing coordinates.** The statistic is read under the chart output (the pricing's
  output).

## Scope

First derivatives only, at a positive charge on a productive skeleton.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Linearity of the expected charge in the charge slot -/

/-- **The expected charge is linear in the charge slot** at a subcritical law:
`Γ̄^{a·y + b·y'}_Q = a·Γ̄^y_Q + b·Γ̄^{y'}_Q`. -/
theorem expectedCharge_linear (G : Skeleton V) {Q : G.ProdFun} (hQ : G.IsSubcriticalLaw Q)
    (y y' : G.ProdFun) (a b : ℝ) :
    G.expectedCharge (fun R p => a * y R p + b * y' R p) Q =
      a • G.expectedCharge y Q + b • G.expectedCharge y' Q := by
  symm
  refine (G.affine_iff_eq_expectedCharge hQ _).mp fun R => ?_
  have h1 := congrFun (ChargedChartBijection.expectedCharge_eq_affine hQ y) R
  have h2 := congrFun (ChargedChartBijection.expectedCharge_eq_affine hQ y') R
  simp only [Pi.add_apply] at h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, chargePerNode_apply, mulVec, dotProduct]
    at h1 h2 ⊢
  rw [h1, h2]
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring_nf

variable {H : Skeleton V}

/-! ### The statistic moment map -/

/-- The chart output at the softmax shares is a proper, strictly positive, subcritical law. Here the
skeleton is productive and the charge is positive. -/
theorem chart_softmaxShare_mem (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) :
    H.IsProperLaw (H.chart γ (H.softmaxShare η)) ∧
      H.IsPositiveLaw (H.chart γ (H.softmaxShare η)) ∧
        H.IsSubcriticalLaw (H.chart γ (H.softmaxShare η)) :=
  ChargedChartBijection.chart_mem hG hγ
    ⟨H.softmaxShare_pos η, H.softmaxShare_isShareNormalized η⟩

/-- **The statistic moment map is linear in the statistic.** Here `H` is productive and `γ` a
positive charge. -/
theorem statMomentMap_linear (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (y y' : H.ProdFun) (a b : ℝ) :
    H.statMomentMap γ (fun R p => a * y R p + b * y' R p) =
      a • H.statMomentMap γ y + b • H.statMomentMap γ y' := by
  funext η
  rw [statMomentMap_eq, expectedCharge_linear H (chart_softmaxShare_mem hG hγ η).2.2]
  rfl

/-- **At the charge itself the statistic moment map is the moment map**: `φ^γ = Γ̄`. Here `H` is
productive and `γ` a positive charge. -/
theorem statMomentMap_self (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) :
    H.statMomentMap γ γ = H.momentMap γ := by
  funext η
  rw [statMomentMap_eq, momentMap_eq]
  exact H.expectedCharge_chart hG hγ ⟨H.softmaxShare_pos η,
      H.softmaxShare_isShareNormalized η⟩

/-- The expected charge of the chart output at a positive charge slot is differentiable in the
logits. Here the skeleton is productive and the charge `γ` of the chart is positive, as is the
charge `c` in the slot. -/
theorem differentiableAt_expectedCharge_chart_softmaxShare (hG : H.Productive)
    {γ c : H.ProdFun} (hγ : H.IsPositiveCharge γ) (hc : H.IsPositiveCharge c) (η : H.ProdFun) :
    DifferentiableAt ℝ (fun η' => H.expectedCharge c (H.chart γ (H.softmaxShare η'))) η := by
  have hmem := chart_softmaxShare_mem hG hγ η
  have hdoor := ChargedSolveAnalytic.analyticAt_expectedCharge hc hmem.2.1 hmem.2.2
  have hchart := (ChargedSolveAnalytic.analyticOnNhd_chart_charge hG hγ
    (H.softmaxShare η) (H.softmaxShare_pos η)).comp
      (SoftmaxChartSmooth.analyticAt_softmaxShare H η)
  exact (AnalyticAt.comp (f := fun η' => H.chart γ (H.softmaxShare η')) hdoor
    hchart).differentiableAt

/-- **The statistic moment map is differentiable in the logits**, for every signed statistic. Here
`H` is productive and `γ` a positive charge. -/
theorem differentiableAt_statMomentMap (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (y : H.ProdFun) (η : H.ProdFun) :
    DifferentiableAt ℝ (H.statMomentMap γ y) η := by
  set c : H.ProdFun := fun R p => |y R p| + 1 with hcdef
  have hc : H.IsPositiveCharge c := fun R p => by
    have := abs_nonneg (y R p)
    simp only [hcdef]
    linarith
  have hyc : H.IsPositiveCharge (fun R p => y R p + c R p) := fun R p => by
    have := neg_abs_le (y R p)
    simp only [hcdef]
    linarith
  have hsplit : H.statMomentMap γ y =
      H.statMomentMap γ (fun R p => (1 : ℝ) * (y R p + c R p) + (-1) * c R p) := by
    congr 1
    funext R p
    ring
  rw [hsplit, statMomentMap_linear hG hγ]
  exact ((differentiableAt_expectedCharge_chart_softmaxShare hG hγ hyc η).const_smul _).add
    ((differentiableAt_expectedCharge_chart_softmaxShare hG hγ hc η).const_smul _)

section Flat

variable [DecidableEq (Σ R : V, H.Production R)]

/-- **The statistic Jacobian is linear in the statistic.** Here `H` is productive and `γ` a positive
charge. -/
theorem statJacobian_linear (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η y y' : H.ProdFun) (a b : ℝ) :
    H.statJacobian γ (fun R p => a * y R p + b * y' R p) η =
      a • H.statJacobian γ y η + b • H.statJacobian γ y' η := by
  ext S e
  rw [statJacobian_apply, statMomentMap_linear hG hγ,
    fderiv_add ((differentiableAt_statMomentMap hG hγ y η).const_smul a)
      ((differentiableAt_statMomentMap hG hγ y' η).const_smul b),
    fderiv_const_smul (differentiableAt_statMomentMap hG hγ y η),
    fderiv_const_smul (differentiableAt_statMomentMap hG hγ y' η)]
  simp [statJacobian_apply]

/-- **At the charge itself the statistic Jacobian is the residual Jacobian.** Here `H` is productive
and `γ` a positive charge. -/
theorem statJacobian_self (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) :
    H.statJacobian γ γ η = H.residualJacobian γ η := by
  ext S e
  rw [statJacobian_apply, residualJacobian_apply, statMomentMap_self hG hγ]

end Flat

/-! ### Differentiating along a logit line -/

omit [DecidableEq V] in
/-- **The chart tangent** along a logit direction `e` at logits `η`: the derivative of
`P(q|T) = m_q·Γ̄(T)/(n_T·Γ̄(q))` along `e`, written with the softmax differential `dm`, the
derivative `dΓ̄` of the from-zero solve along `e`, and `dΓ̄(q) = Σ_S c_q(S)·dΓ̄(S)`:
`((dm_q·Γ̄(T) + m_q·dΓ̄(T))·n_T·Γ̄(q) − m_q·Γ̄(T)·n_T·dΓ̄(q)) / (n_T·Γ̄(q))²`. JUNK VALUES: `0`
where `Γ̄(q) = 0`; `dΓ̄` is `0` where the from-zero solve is not differentiable. -/
noncomputable def logitChartTangent (γ η e : H.ProdFun) : H.ProdFun :=
  fun T q =>
    ((H.softmaxDifferential η e T q * H.momentMap γ η T +
          H.softmaxShare η T q * fderiv ℝ (H.momentMap γ) η e T) *
        ((H.n T : ℝ) * H.prodChargeFun γ (H.momentMap γ η) T q) -
      H.softmaxShare η T q * H.momentMap γ η T *
        ((H.n T : ℝ) * ∑ S, (H.mult T q S : ℝ) * fderiv ℝ (H.momentMap γ) η e S)) /
      ((H.n T : ℝ) * H.prodChargeFun γ (H.momentMap γ η) T q) ^ 2

omit [DecidableEq V] in
/-- Along the logit line `t ↦ η + t·e`, a map with derivative `L` at `η` has derivative `L e` at
`t = 0`. -/
theorem hasDerivAt_logitLine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : H.ProdFun → F} {L : H.ProdFun →L[ℝ] F} {η : H.ProdFun} (hf : HasFDerivAt f L η)
    (e : H.ProdFun) :
    HasDerivAt (fun t : ℝ => f (η + t • e)) (L e) 0 := by
  have hl : HasDerivAt (fun t : ℝ => η + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add η
  have hf0 : HasFDerivAt f L (η + (0 : ℝ) • e) := by simpa using hf
  exact hf0.comp_hasDerivAt (0 : ℝ) hl

omit [DecidableEq V] in
/-- Along a logit line, a map differentiable at `η` has derivative its differential at the
direction, coordinate by coordinate. -/
theorem hasDerivAt_line_apply {f : H.ProdFun → V → ℝ} {η : H.ProdFun}
    (hf : DifferentiableAt ℝ f η) (e : H.ProdFun) (S : V) :
    HasDerivAt (fun t : ℝ => f (η + t • e) S) (fderiv ℝ f η e S) 0 :=
  hasDerivAt_pi.mp (hasDerivAt_logitLine hf.hasFDerivAt e) S

omit [DecidableEq V] in
/-- **The chart output moves along a logit line with the chart tangent.** Here `H` is productive and
`γ` a positive charge. -/
theorem hasDerivAt_chart_line (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η e : H.ProdFun) (T : V) (q : H.Production T) :
    HasDerivAt (fun t : ℝ => H.chart γ (H.softmaxShare (η + t • e)) T q)
      (H.logitChartTangent γ η e T q) 0 := by
  have hW := differentiableAt_momentMap hG hγ η
  have hm : HasDerivAt (fun t : ℝ => H.softmaxShare (η + t • e) T q)
      (H.softmaxDifferential η e T q) 0 := by
    have h := hasDerivAt_logitLine (SoftmaxChartSmooth.hasFDerivAt_softmaxShare H η) e
    rw [shareBlockCLM_apply_eq_softmaxDifferential] at h
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h T) q
  have hWT := hasDerivAt_line_apply hW e T
  have hw : HasDerivAt
      (fun t : ℝ => (H.n T : ℝ) * (γ T q + ∑ S, (H.mult T q S : ℝ) * H.momentMap γ (η + t • e) S))
      ((H.n T : ℝ) * ∑ S, (H.mult T q S : ℝ) * fderiv ℝ (H.momentMap γ) η e S) 0 :=
    ((HasDerivAt.fun_sum fun S _ => (hasDerivAt_line_apply hW e S).const_mul _).const_add
      _).const_mul _
  have hnT : (H.n T : ℝ) ≠ 0 := by
    have : 0 < H.n T := Fintype.card_pos_iff.mpr ⟨q⟩
    exact_mod_cast this.ne'
  have hw0 : (H.n T : ℝ) * (γ T q + ∑ S, (H.mult T q S : ℝ) * H.momentMap γ (η + (0 : ℝ) • e) S)
      ≠ 0 := by
    have hWfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
      (H.softmaxShare_pos (η + (0 : ℝ) • e)) hG
    exact mul_ne_zero hnT (ChargedSolveDynamics.prodCharge_pos hγ hWfix.1 q).ne'
  have h := (hm.fun_mul hWT).fun_div hw hw0
  simp only [zero_smul, add_zero] at h
  exact h

/-- **The affine identity differentiated along a logit direction**: with `dφ` the derivative of
`φ^y` along `e`, `dφ(T) = Σ_q dP(q|T)·y_φ(q) + Σ_q P(q|T)·Σ_S c_q(S)·dφ(S)`, `dP` the chart tangent.
Here `H` is productive and `γ` a positive charge. -/
theorem fderiv_statMomentMap_apply_eq (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η e y : H.ProdFun) (T : V) :
    fderiv ℝ (H.statMomentMap γ y) η e T =
      ∑ q : H.Production T, H.logitChartTangent γ η e T q *
          H.prodChargeFun y (H.statMomentMap γ y η) T q +
        ∑ q : H.Production T, H.chart γ (H.softmaxShare η) T q *
          ∑ S, (H.mult T q S : ℝ) * fderiv ℝ (H.statMomentMap γ y) η e S := by
  have hφ := differentiableAt_statMomentMap hG hγ y η
  have hL := hasDerivAt_line_apply hφ e T
  have hid : (fun t : ℝ => H.statMomentMap γ y (η + t • e) T) = fun t : ℝ =>
      ∑ q : H.Production T, H.chart γ (H.softmaxShare (η + t • e)) T q *
        (y T q + ∑ S, (H.mult T q S : ℝ) * H.statMomentMap γ y (η + t • e) S) := by
    funext t
    rw [statMomentMap_eq]
    exact (ChargedChartBijection.sum_mul_prodChargeAtExpected
      (chart_softmaxShare_mem hG hγ (η + t • e)).2.2 y T).symm
  rw [hid] at hL
  have hR := HasDerivAt.fun_sum (u := Finset.univ) fun q _ =>
    (hasDerivAt_chart_line hG hγ η e T q).fun_mul
      ((HasDerivAt.fun_sum (u := Finset.univ) fun S _ =>
        (hasDerivAt_line_apply hφ e S).const_mul (H.mult T q S : ℝ)).const_add (y T q))
  simp only [zero_smul, add_zero] at hR
  rw [hL.unique hR, ← Finset.sum_add_distrib]
  rfl

/-- **The affine identity of the statistic moment map**: `φ^y(T) = Σ_q P(q|T)·y_φ(q)`. Here `H` is
productive and `γ` a positive charge. -/
theorem statMomentMap_eq_sum (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η y : H.ProdFun) (T : V) :
    H.statMomentMap γ y η T = ∑ q : H.Production T, H.chart γ (H.softmaxShare η) T q *
      H.prodChargeFun y (H.statMomentMap γ y η) T q := by
  rw [statMomentMap_eq]
  exact (ChargedChartBijection.sum_mul_prodChargeAtExpected
    (chart_softmaxShare_mem hG hγ η).2.2 y T).symm

/-- **The tree-law visitation solves its affine equation** at the softmax shares: `v_s = 𝟙_s +
Mᵀ·v_s`, `M` the mean matrix of the chart output. Here `H` is productive and `γ` a positive charge.
-/
theorem meanTreeLawVisitation_softmaxShare_eq (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η : H.ProdFun) (s : V) :
    H.meanTreeLawVisitation γ (H.softmaxShare η) s = Pi.single s 1 +
      (H.meanMat γ (H.softmaxShare η) (H.chargedLfp γ (H.softmaxShare η)))ᵀ *ᵥ
        H.meanTreeLawVisitation γ (H.softmaxShare η) s := by
  have hsub := (chart_softmaxShare_mem hG hγ η).2.2
  have hsum : ∀ i j : V, Summable fun k =>
      ((H.meanMat γ (H.softmaxShare η) (H.chargedLfp γ (H.softmaxShare η)))ᵀ ^ k) i j := by
    intro i j
    simp only [← transpose_pow, transpose_apply]
    exact Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub j i
  rw [meanTreeLawVisitation_eq]
  exact Matrix.neumannSolve_eq hsum _

/-- **Reading a solution of an affine system at one coordinate through the adjoint**: if
`x = b + M·x` and `v = 𝟙_s + Mᵀ·v`, then `x(s) = v·b`. -/
theorem apply_eq_dotProduct_of_affine {M : Matrix V V ℝ} {x b v : V → ℝ} (s : V)
    (hx : x = b + M *ᵥ x) (hv : v = Pi.single s 1 + Mᵀ *ᵥ v) :
    x s = v ⬝ᵥ b := by
  have hs : x s = Pi.single s 1 ⬝ᵥ x := by
    simp [dotProduct, Pi.single_apply]
  have he : (Pi.single s 1 : V → ℝ) = v - Mᵀ *ᵥ v := by
    rw [eq_sub_iff_add_eq]
    exact hv.symm
  have hb : b = x - M *ᵥ x := by
    rw [eq_sub_iff_add_eq]
    exact hx.symm
  rw [hs, he, sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec, ← dotProduct_sub, ← hb]

section SoftmaxVisitation

variable [DecidableEq (Σ R : V, H.Production R)]

/-- **The source of the differentiated affine identity** along the coordinate direction of a
production `p` of a rule `R`, at a rule `T`: `Σ_q dP(q|T)·y_φ(q) = 𝟙_R(T)·P(p|R)·(y_φ(p) −
φ^y(R)·Γ̄(p)/Γ̄(R)) + φ^y(T)·dΓ̄(T)/Γ̄(T) − Σ_q P(q|T)·y_φ(q)·(Σ_S c_q(S)·dΓ̄(S))/Γ̄(q)`, with `dΓ̄`
the column of `p` of the residual Jacobian. Here `H` is productive and `γ` a positive charge. -/
theorem sum_logitChartTangent_prodBasis (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η y : H.ProdFun) (R : V) (p : H.Production R) (T : V) :
    ∑ q : H.Production T, H.logitChartTangent γ η (H.prodBasis ⟨R, p⟩) T q *
        H.prodChargeFun y (H.statMomentMap γ y η) T q =
      (Pi.single R (H.chart γ (H.softmaxShare η) R p *
          (H.prodChargeFun y (H.statMomentMap γ y η) R p -
            H.statMomentMap γ y η R * H.prodChargeFun γ (H.momentMap γ η) R p /
              H.momentMap γ η R)) : V → ℝ) T +
        H.statMomentMap γ y η T * H.residualJacobian γ η T ⟨R, p⟩ / H.momentMap γ η T -
        ∑ q : H.Production T, H.chart γ (H.softmaxShare η) T q *
          H.prodChargeFun y (H.statMomentMap γ y η) T q *
          (∑ S, (H.mult T q S : ℝ) * H.residualJacobian γ η S ⟨R, p⟩) /
          H.prodChargeFun γ (H.momentMap γ η) T q := by
  have hne : Nonempty (H.Production T) :=
    Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (H.n_ne_zero T))
  obtain ⟨q₀⟩ := hne
  have hWfix :=
      ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
          (H.softmaxShare_pos η) hG
  have hn : (H.n T : ℝ) ≠ 0 := by
    have : 0 < H.n T := Fintype.card_pos_iff.mpr ⟨q₀⟩
    exact_mod_cast this.ne'
  have hWT : H.momentMap γ η T ≠ 0 := (chargedLfp_softmaxShare_pos hG hγ η q₀).ne'
  have hw : ∀ q : H.Production T, H.prodChargeFun γ (H.momentMap γ η) T q ≠ 0 :=
    fun q => (ChargedSolveDynamics.prodCharge_pos hγ hWfix.1 q).ne'
  have hQ : ∀ (T' : V) (q : H.Production T'), H.chart γ (H.softmaxShare η) T' q =
      H.softmaxShare η T' q * H.momentMap γ η T' /
        ((H.n T' : ℝ) * H.prodChargeFun γ (H.momentMap γ η) T' q) := fun _ _ => rfl
  set e := H.prodBasis ⟨R, p⟩ with he
  set avg := (∑ r : H.Production T, H.softmaxShare η T r * e T r) / (H.n T : ℝ) with havg
  have hterm : ∀ q : H.Production T, H.logitChartTangent γ η e T q *
      H.prodChargeFun y (H.statMomentMap γ y η) T q =
        H.chart γ (H.softmaxShare η) T q
            * H.prodChargeFun y (H.statMomentMap γ y η) T q * e T q +
        (H.residualJacobian γ η T ⟨R, p⟩ / H.momentMap γ η T - avg) *
          (H.chart γ (H.softmaxShare η) T q * H.prodChargeFun y (H.statMomentMap γ y η) T q) -
        H.chart γ (H.softmaxShare η) T q * H.prodChargeFun y (H.statMomentMap γ y η) T q *
          (∑ S, (H.mult T q S : ℝ) * H.residualJacobian γ η S ⟨R, p⟩) /
          H.prodChargeFun γ (H.momentMap γ η) T q := by
    intro q
    have hwq := hw q
    have hdW : ∀ S, fderiv ℝ (H.momentMap γ) η e S = H.residualJacobian γ η S ⟨R, p⟩ :=
      fun S => rfl
    simp only [logitChartTangent, softmaxDifferential_apply, hdW, hQ]
    rw [← havg]
    field_simp
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← statMomentMap_eq_sum hG hγ, sum_mul_prodBasis H
      (fun T' q =>
          H.chart γ (H.softmaxShare η) T' q * H.prodChargeFun y (H.statMomentMap γ y η) T' q)]
  have havg' : avg = (Pi.single R (H.softmaxShare η R p) : V → ℝ) T / (H.n T : ℝ) := by
    rw [havg, sum_mul_prodBasis H (H.softmaxShare η)]
  rw [havg']
  by_cases hTR : T = R
  · subst hTR
    simp only [Pi.single_eq_same]
    have hwp := hw p
    rw [hQ]
    field_simp
    ring
  · simp only [Pi.single_eq_of_ne hTR]
    ring

/-- **The first-moment gradient** of a signed statistic: with `v_s` the tree-law visitation from
`s`, `P` the chart output, `Γ̄(·)` the solved charges through the productions, `Γ̄` the solved
charges, `y_φ` the conditional mean of the statistic and `dΓ̄ = ∂Γ̄/∂η_p` the column of `p` of the
residual Jacobian, `∂φ^y(s)/∂η_p = v_s(R)·P(p|R)·(y_φ(p) − φ^y(R)·Γ̄(p)/Γ̄(R)) + Σ_S g_s(S)·dΓ̄(S)`
with `g_s(S) = v_s(S)·φ^y(S)/Γ̄(S) − Σ_{R'} v_s(R') Σ_{q∈R'} P(q|R')·y_φ(q)·c_q(S)/Γ̄(q)`. Here `H`
is productive and `γ` a positive charge. -/
theorem statJacobian_apply_eq (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η y : H.ProdFun) (s R : V) (p : H.Production R) :
    H.statJacobian γ y η s ⟨R, p⟩ =
      H.meanTreeLawVisitation γ (H.softmaxShare η) s R * H.chart γ (H.softmaxShare η) R p *
          (H.prodChargeFun y (H.statMomentMap γ y η) R p -
            H.statMomentMap γ y η R * H.prodChargeFun γ (H.momentMap γ η) R p /
              H.momentMap γ η R) +
        ∑ S : V,
          (H.meanTreeLawVisitation γ (H.softmaxShare η) s S * H.statMomentMap γ y η S /
              H.momentMap γ η S -
            ∑ R' : V, H.meanTreeLawVisitation γ (H.softmaxShare η) s R' *
              ∑ q : H.Production R', H.chart γ (H.softmaxShare η) R' q *
                H.prodChargeFun y (H.statMomentMap γ y η) R' q * (H.mult R' q S : ℝ) /
                H.prodChargeFun γ (H.momentMap γ η) R' q) *
          H.residualJacobian γ η S ⟨R, p⟩ := by
  set e := H.prodBasis ⟨R, p⟩ with he
  set b : V → ℝ := fun T => ∑ q : H.Production T, H.logitChartTangent γ η e T q *
    H.prodChargeFun y (H.statMomentMap γ y η) T q with hbdef
  have hx : (fun T => fderiv ℝ (H.statMomentMap γ y) η e T) =
      b + H.meanMat γ (H.softmaxShare η) (H.chargedLfp γ (H.softmaxShare η)) *ᵥ
        (fun T => fderiv ℝ (H.statMomentMap γ y) η e T) := by
    funext T
    rw [fderiv_statMomentMap_apply_eq hG hγ η e y T]
    simp only [Pi.add_apply, hbdef, mulVec, dotProduct, meanMat_apply, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => ?_
    rw [← chart_eq]
    ring
  have hkey := apply_eq_dotProduct_of_affine s hx
    (meanTreeLawVisitation_softmaxShare_eq hG hγ η s)
  have hb : ∀ T, b T = _ := fun T => sum_logitChartTangent_prodBasis hG hγ η y R p T
  rw [statJacobian_apply, hkey, dotProduct]
  simp_rw [hb, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single R (fun T _ hT => by rw [Pi.single_eq_of_ne hT, mul_zero])
    (fun h => absurd (Finset.mem_univ R) h), Pi.single_eq_same]
  simp only [sub_mul, Finset.sum_sub_distrib]
  have hB : ∑ S : V, H.meanTreeLawVisitation γ (H.softmaxShare η) s S *
      (H.statMomentMap γ y η S * H.residualJacobian γ η S ⟨R, p⟩ / H.momentMap γ η S) =
      ∑ S : V, H.meanTreeLawVisitation γ (H.softmaxShare η) s S * H.statMomentMap γ y η S /
        H.momentMap γ η S * H.residualJacobian γ η S ⟨R, p⟩ :=
    Finset.sum_congr rfl fun S _ => by ring
  have hC : ∑ T : V, H.meanTreeLawVisitation γ (H.softmaxShare η) s T *
      ∑ q : H.Production T, H.chart γ (H.softmaxShare η) T q *
        H.prodChargeFun y (H.statMomentMap γ y η) T q *
        (∑ S, (H.mult T q S : ℝ) * H.residualJacobian γ η S ⟨R, p⟩) /
        H.prodChargeFun γ (H.momentMap γ η) T q =
      ∑ S : V, (∑ R' : V, H.meanTreeLawVisitation γ (H.softmaxShare η) s R' *
        ∑ q : H.Production R', H.chart γ (H.softmaxShare η) R' q *
          H.prodChargeFun y (H.statMomentMap γ y η) R' q * (H.mult R' q S : ℝ) /
          H.prodChargeFun γ (H.momentMap γ η) R' q) * H.residualJacobian γ η S ⟨R, p⟩ := by
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => ?_
    ring
  rw [hB, hC]
  ring

end SoftmaxVisitation

/-! ### The admissible grammar, on either arm -/

section Accepted

/-- **The first-moment gradients at an admissible grammar**, on either arm (the priced skeleton
`G.cutIf cut`): the gradient formula for every signed statistic, linearity of the
statistic Jacobian in the statistic, and its reduction to the residual Jacobian at the charge
itself. -/
theorem cutIf_statJacobian {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    [DecidableEq (Σ R : V, (G.cutIf cut).Production R)] (η : G.ProdFun) :
    (∀ (y : G.ProdFun) (R : V) (p : G.Production R),
      (G.cutIf cut).statJacobian γ y η s ⟨R, p⟩ =
        (G.cutIf cut).meanTreeLawVisitation γ ((G.cutIf cut).softmaxShare η) s R *
          (G.cutIf cut).chart γ ((G.cutIf cut).softmaxShare η) R p *
          ((G.cutIf cut).prodChargeFun y ((G.cutIf cut).statMomentMap
              γ y η) R p -
            (G.cutIf cut).statMomentMap γ y η R *
              (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap γ η) R p /
              (G.cutIf cut).momentMap γ η R) +
        ∑ S : V,
          ((G.cutIf cut).meanTreeLawVisitation γ ((G.cutIf cut).softmaxShare η) s S *
              (G.cutIf cut).statMomentMap γ y η S /
              (G.cutIf cut).momentMap γ η S -
            ∑ R' : V, (G.cutIf cut).meanTreeLawVisitation γ
                ((G.cutIf cut).softmaxShare η) s R' *
              ∑ q : G.Production R', (G.cutIf cut).chart γ
                  ((G.cutIf cut).softmaxShare η) R' q *
                (G.cutIf cut).prodChargeFun y
                  ((G.cutIf cut).statMomentMap γ y η) R' q *
                ((G.cutIf cut).mult R' q S : ℝ) /
                (G.cutIf cut).prodChargeFun γ ((G.cutIf cut).momentMap
                    γ η) R' q) *
          (G.cutIf cut).residualJacobian γ η S ⟨R, p⟩) ∧
    (∀ (y y' : G.ProdFun) (a b : ℝ),
      (G.cutIf cut).statJacobian γ (fun R p => a * y R p + b * y' R p) η =
        a • (G.cutIf cut).statJacobian γ y η +
          b • (G.cutIf cut).statJacobian γ y' η) ∧
    (G.cutIf cut).statJacobian γ γ η = (G.cutIf cut).residualJacobian γ η := by
  have hG := G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  exact ⟨fun y R p => statJacobian_apply_eq hG hγ η y s R p,
    fun y y' a b => statJacobian_linear hG hγ η y y' a b,
    statJacobian_self hG hγ η⟩

end Accepted

end Skeleton

end PricedGrammars
