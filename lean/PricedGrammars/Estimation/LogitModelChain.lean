/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.ChartCoordinates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.Calculus.PositiveDerivative
import PricedGrammars.Estimation.GaussNewtonLocalConvergence
import PricedGrammars.Estimation.LogitChartAnalytic
import PricedGrammars.Estimation.LogitCountGradient
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Logits as a smooth function of parameters: the pricing output, the chain rule, the gradient

Let a model produce the share logits `η(θ) ∈ G.ProdFun` from parameters `θ` in any real normed
space `E`. At an admissible charge, on either priced skeleton, the drawn rows at the share vector
`σ(η(θ))` (`σ` the share softmax) are as smooth in `θ` as `η` is, every value prices safely, and
the derivative follows the chain rule through the smooth logit chart. For a count log-likelihood
`LL_cnt(θ) = Σ_T Σ_p cnt(p)·ln P_{γ,σ(η(θ))}(p|T)`, the derivative in `θ` along `w` is the logit
gradient at `η(θ)` paired with `Dη(θ)·w`: the model's Jacobian, transposed, applied to the logit
gradient.

## Main results

* `Skeleton.contDiff_drawnChart_softmaxShare_comp` — admissible charge, either arm, `η` of class
  `C^n` (any `n`, analytic included): `θ ↦ P_{γ,σ(η(θ))}` is of class `C^n`; at every `θ` the
  shares are a share vector priced safely (fixed point; proper, strictly positive, subcritical
  rows); for `n ≠ 0` the derivative is `D(P ∘ σ)(η(θ)) ∘ Dη(θ)`.
* `Skeleton.fderiv_apply_eq_sum_of_hasDerivAt_prodBasis` — a real function on the logit space,
  differentiable at a point, has derivative the sum of its coordinate partial derivatives
  multiplied by the coordinates of the direction.
* `Skeleton.fderiv_sum_mul_log_drawnChart_comp` — admissible charge, either arm, every count
  vector (no sign or flow condition), `η` differentiable at `θ`: the count log-likelihood is
  differentiable at `θ`, with derivative along `w` equal to
  `Σ_R Σ_q (Dη(θ)·w)(q)·∂LL_cnt/∂η_q (η(θ))`, the partial derivatives in the closed form of
  `Skeleton.cutIf_countLogLik_logitGradient`.
* `Skeleton.hasDerivAt_countLogLik_add_smul`, `Skeleton.hasDerivAt_log_emLikelihood_add_smul` — the
  derivative of the count log-likelihood, and of the log of the observed likelihood, along a
  direction `e` of the logits is `Σ e·g`, `g` the vector of partial derivatives.
* `Skeleton.exists_lt_countLogLik_add_smul`, `Skeleton.exists_lt_log_emLikelihood_add_smul` — a
  short enough step along a direction with `Σ e·g > 0` raises the log-likelihood strictly.
* `Skeleton.exists_lt_countLogLik_gradientStep`, `Skeleton.exists_lt_log_emLikelihood_gradientStep`
  — so does a short enough gradient step, wherever the gradient is not zero.

## Modeling decisions

* The parameters range over any real normed space; the logits are `G.ProdFun` with its product
  norm. Smoothness is `ContDiff ℝ n` with `n : WithTop ℕ∞`, so the analytic case is included.
* The partial derivative along the coordinate of `q` is the derivative at `0` along the
  coordinate direction `G.prodBasis ⟨R, q⟩`, as in `Skeleton.cutIf_countLogLik_logitGradient`;
  the gradient form is written as the pairing of the direction `Dη(θ)·w` with those partial
  derivatives, which is the transposed Jacobian applied to the gradient.

## Scope

* The rule type is finite. The countable form is not stated here.
* The length of an ascending step depends on the point: no length fixed in advance is given, and
  nothing is proved about the convergence of iterated steps. The steps are steps in the logits.
* Smoothness in the charge is not treated; the charge is fixed.

## Tags

share logits, share softmax, chain rule, parametrised model, gradient, count log-likelihood
-/

@[expose] public section

open scoped BigOperators Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Smooth logits give a smooth pricing output.** At an admissible charge, on either priced
skeleton, for every parameter space `E` and every `n`-times continuously differentiable map
`η : E → G.ProdFun` into the share logits: the drawn rows at the share vector `σ(η(θ))` are
`n`-times continuously differentiable in `θ`; at every `θ`, `σ(η(θ))` is a share vector, the
from-zero solves at it are a fixed point and the drawn rows are proper, strictly
positive and subcritical; and for `n ≠ 0` the derivative is the chain rule
`D(P ∘ σ)(η(θ)) ∘ Dη(θ)`. -/
theorem contDiff_drawnChart_softmaxShare_comp {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {η : E → G.ProdFun} (hη : ContDiff ℝ n η) :
    ContDiff ℝ n (fun θ => G.drawnChart cut γ (G.softmaxShare (η θ))) ∧
    (∀ θ, G.IsShareVector (G.softmaxShare (η θ)) ∧
      (G.cutIf cut).IsNonnegFixedPoint γ (G.softmaxShare (η θ))
          ((G.cutIf cut).chargedLfp γ (G.softmaxShare (η θ))) ∧
      G.IsProperLaw (G.drawnChart cut γ (G.softmaxShare (η θ))) ∧
      G.IsPositiveLaw (G.drawnChart cut γ (G.softmaxShare (η θ))) ∧
      G.IsSubcriticalLaw (G.drawnChart cut γ (G.softmaxShare (η θ)))) ∧
    (n ≠ 0 → ∀ θ, fderiv ℝ (fun θ => G.drawnChart cut γ (G.softmaxShare (η θ))) θ =
      (fderiv ℝ (fun ζ => G.drawnChart cut γ (G.softmaxShare ζ)) (η θ)).comp (fderiv ℝ η θ)) := by
  have hc := contDiff_drawnChart_softmaxShare (n := n) hadm cut
  have hsv : ∀ θ, G.IsShareVector (G.softmaxShare (η θ)) :=
    fun θ => ⟨G.softmaxShare_pos _, G.softmaxShare_isShareNormalized _⟩
  refine ⟨hc.comp hη, fun θ => ⟨hsv θ, ?_, G.drawnChart_safe hadm cut (hsv θ)⟩, fun hn θ => ?_⟩
  · exact ChargedLfp.isNonnegFixedPoint_chargedLfp
      hadm.charge_pos (hsv θ).1 (G.cutIf_productive cut hadm.productive)
  exact fderiv_comp θ ((hc.differentiable hn) (η θ)) ((hη.differentiable hn) θ)

omit [DecidableEq V] in
/-- A real function on the logit space differentiable at `ζ`, whose partial derivatives along the
coordinate directions are `g`, has derivative `v ↦ Σ_R Σ_q v(q)·g(q)` at `ζ`. -/
theorem fderiv_apply_eq_sum_of_hasDerivAt_prodBasis {G : Skeleton V}
    [DecidableEq (Σ R : V, G.Production R)] {F : G.ProdFun → ℝ} {ζ g : G.ProdFun}
    (hF : DifferentiableAt ℝ F ζ)
    (hg : ∀ R (q : G.Production R),
      HasDerivAt (fun t : ℝ => F (ζ + t • G.prodBasis ⟨R, q⟩)) (g R q) 0)
    (v : G.ProdFun) :
    fderiv ℝ F ζ v = ∑ R, ∑ q : G.Production R, v R q * g R q := by
  have hb : ∀ a : Σ R : V, G.Production R, fderiv ℝ F ζ (G.prodBasis a) = g a.1 a.2 := by
    rintro ⟨R, q⟩
    have hline : HasDerivAt (fun t : ℝ => ζ + t • G.prodBasis ⟨R, q⟩) (G.prodBasis ⟨R, q⟩) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (G.prodBasis ⟨R, q⟩)).const_add ζ
    have hcomp := (by simpa using hF.hasFDerivAt : HasFDerivAt F (fderiv ℝ F ζ)
      (ζ + (0 : ℝ) • G.prodBasis ⟨R, q⟩)).comp_hasDerivAt (0 : ℝ) hline
    exact hcomp.unique (hg R q)
  have hv : v = ∑ a : Σ R : V, G.Production R, v a.1 a.2 • G.prodBasis a :=
    sigmaCurry_eq_sum_prodBasis (H := G) (fun a => v a.1 a.2)
  conv_lhs => rw [hv, map_sum]
  simp_rw [map_smul, hb, smul_eq_mul]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma]

/-- **The gradient of a count log-likelihood in the parameters.** At an admissible charge, on either
priced skeleton, for every count vector `cnt` and every map `η : E → G.ProdFun` into the share
logits differentiable at `θ`: the count log-likelihood `θ ↦ Σ_T Σ_p cnt(p)·ln P_{γ,σ(η(θ))}(p|T)` is
differentiable at `θ`, and its derivative along `w` is the logit gradient at `η(θ)` paired with
`Dη(θ)·w`: the model's Jacobian, transposed, applied to the logit gradient
`cnt(q) − cnt(R)·σ_q/n_R + P(q|R)·(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹·ld)(R)`,
`ld(S) = cnt(S)/Γ̄(S) − Σ_T Σ_p cnt(p)·c_p(S)/Γ̄(p)`, all at `σ(η(θ))`, `J` the solver Jacobian
there. -/
theorem fderiv_sum_mul_log_drawnChart_comp {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : E → G.ProdFun} {θ : E}
    (hη : DifferentiableAt ℝ η θ) (cnt : G.ProdFun) :
    DifferentiableAt ℝ (fun θ => ∑ T, ∑ p : G.Production T, cnt T p *
      Real.log (G.drawnChart cut γ (G.softmaxShare (η θ)) T p)) θ ∧
    ∀ w : E, fderiv ℝ (fun θ => ∑ T, ∑ p : G.Production T, cnt T p *
        Real.log (G.drawnChart cut γ (G.softmaxShare (η θ)) T p)) θ w =
      ∑ R, ∑ q : G.Production R, fderiv ℝ η θ w R q *
        (cnt R q - G.ruleMass cnt R * G.softmaxShare (η θ) R q / G.n R +
          G.drawnChart cut γ (G.softmaxShare (η θ)) R q *
            ((G.cutIf cut).prodChargeFun γ
                ((G.cutIf cut).chargedLfp γ (G.softmaxShare (η θ))) R q -
              (G.cutIf cut).chargedLfp γ (G.softmaxShare (η θ)) R) *
            ((1 - ((G.cutIf cut).solverJacobian γ (G.softmaxShare (η θ)))ᵀ)⁻¹ *ᵥ fun S =>
              G.ruleMass cnt S / (G.cutIf cut).chargedLfp γ (G.softmaxShare (η θ)) S -
                ∑ T, ∑ p : G.Production T, cnt T p * ((G.cutIf cut).mult T p S : ℝ) /
                  (G.cutIf cut).prodChargeFun γ
                    ((G.cutIf cut).chargedLfp γ (G.softmaxShare (η θ))) T p) R) := by
  classical
  have hc : Differentiable ℝ fun ζ : G.ProdFun => G.drawnChart cut γ (G.softmaxShare ζ) :=
    (contDiff_drawnChart_softmaxShare (n := 1) hadm cut).differentiable one_ne_zero
  have hF : ∀ ζ : G.ProdFun, DifferentiableAt ℝ (fun ζ : G.ProdFun => ∑ T,
      ∑ p : G.Production T, cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare ζ) T p)) ζ := by
    intro ζ
    have hpos := (G.drawnChart_safe hadm cut
      ⟨G.softmaxShare_pos ζ, G.softmaxShare_isShareNormalized ζ⟩).2.1
    refine DifferentiableAt.fun_sum fun T _ => DifferentiableAt.fun_sum fun p _ => ?_
    refine (differentiableAt_const _).mul (DifferentiableAt.log ?_ (hpos T p).ne')
    exact differentiableAt_pi.1 (differentiableAt_pi.1 (hc ζ) T) p
  have hcomp := (hF (η θ)).comp θ hη
  refine ⟨hcomp, fun w => ?_⟩
  rw [show (fun θ => ∑ T, ∑ p : G.Production T, cnt T p *
      Real.log (G.drawnChart cut γ (G.softmaxShare (η θ)) T p)) = (fun ζ : G.ProdFun => ∑ T,
      ∑ p : G.Production T, cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare ζ) T p)) ∘ η
      from rfl, fderiv_comp θ (hF (η θ)) hη, ContinuousLinearMap.comp_apply]
  rw [fderiv_apply_eq_sum_of_hasDerivAt_prodBasis (hF (η θ))
    (cutIf_countLogLik_logitGradient hadm cut (η θ) cnt).1]

end Skeleton

end PricedGrammars

/-! ### A short enough step along an ascent direction -/

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- The sum of the squares of a nonzero production function is positive. -/
theorem sum_mul_self_pos {G : Skeleton V} {g : G.ProdFun} (hg : g ≠ 0) :
    0 < ∑ R, ∑ q : G.Production R, g R q * g R q := by
  have h0 : ∀ R (q : G.Production R), 0 ≤ g R q * g R q := fun R q => mul_self_nonneg _
  refine lt_of_le_of_ne (Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun q _ => h0 R q)
    fun h => hg ?_
  funext R q
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun R _ =>
    Finset.sum_nonneg fun q _ => h0 R q).1 h.symm R (Finset.mem_univ R)
  exact mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => h0 R q).1 h1 q (Finset.mem_univ q))

variable [DecidableEq V] {G : Skeleton V} {s : V} {γ : G.ProdFun}
  [DecidableEq (Σ R : V, G.Production R)]

/-- **The derivative of a count log-likelihood along a direction of the logits.** At an admissible
charge, on either arm, for every count vector `cnt` (no sign or flow condition), logits `η` and
direction `e`: if `g(q)` is the partial derivative at `η` along the coordinate of `q`, then
`t ↦ LL_cnt(η + t·e)` has derivative `Σ_R Σ_q e(q)·g(q)` at `0`. -/
theorem hasDerivAt_countLogLik_add_smul (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (cnt η e : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => ∑ T, ∑ p : G.Production T,
      cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)) T p))
      (g R q) 0) :
    HasDerivAt (fun t : ℝ => ∑ T, ∑ p : G.Production T,
      cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • e)) T p))
      (∑ R, ∑ q : G.Production R, e R q * g R q) 0 := by
  have hF := (fderiv_sum_mul_log_drawnChart_comp (θ := η) hadm cut
    (differentiableAt_id (𝕜 := ℝ)) cnt).1
  simp only [id_eq] at hF
  have hline : HasDerivAt (fun t : ℝ => η + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add η
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [fderiv_apply_eq_sum_of_hasDerivAt_prodBasis hF hg e] at h
  exact h

/-- **The derivative of the log of the observed likelihood along a direction of the logits.** At an
admissible charge, on either arm, for observation data, logits `η` and direction `e`: if `g(q)` is
the partial derivative at `η` along the coordinate of `q`, then the log of the observed likelihood
at `σ(η + t·e)` has derivative `Σ_R Σ_q e(q)·g(q)` at `t = 0`. -/
theorem hasDerivAt_log_emLikelihood_add_smul (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) (η e : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => Real.log (cond cut
      (G.cutEmLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)))
      (G.emLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩))))) (g R q) 0) :
    HasDerivAt (fun t : ℝ => Real.log (cond cut
      (G.cutEmLikelihood γ d (G.softmaxShare (η + t • e)))
      (G.emLikelihood γ d (G.softmaxShare (η + t • e)))))
      (∑ R, ∑ q : G.Production R, e R q * g R q) 0 := by
  have hc := (cutIf_countLogLik_logitGradient hadm cut η (G.expectedCountsUnder
    (d.posteriorMix (cond cut (G.cutRepricedMeasure γ (G.softmaxShare η) s)
      (G.repricedMeasure γ (G.softmaxShare η) s))))).1
  refine cutIf_hasDerivAt_log_emLikelihood_of_countLogLik hadm cut d η e
    (hasDerivAt_countLogLik_add_smul hadm cut _ η e fun R q => ?_)
  rw [(hg R q).unique (cutIf_hasDerivAt_log_emLikelihood_of_countLogLik hadm cut d η _ (hc R q))]
  exact hc R q

/-- **A short enough step along an ascent direction raises the count log-likelihood.** At an
admissible charge, on either arm, for every count vector: if `g` is the vector of partial
derivatives at the logits `η` and `Σ e·g > 0`, there is `t₀ > 0` with
`LL_cnt(η) < LL_cnt(η + t·e)` for every `0 < t < t₀`. -/
theorem exists_lt_countLogLik_add_smul (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (cnt η e : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => ∑ T, ∑ p : G.Production T,
      cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)) T p))
      (g R q) 0)
    (he : 0 < ∑ R, ∑ q : G.Production R, e R q * g R q) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ∑ T, ∑ p : G.Production T, cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare η) T p) <
        ∑ T, ∑ p : G.Production T,
          cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • e)) T p) := by
  simpa using HasDerivAt.exists_forall_lt_of_pos
    (hasDerivAt_countLogLik_add_smul hadm cut cnt η e hg) he

/-- **A short enough step along an ascent direction raises the observed likelihood.** At an
admissible charge, on either arm, for observation data: if `g` is the vector of partial derivatives
of the log of the observed likelihood at the logits `η` and `Σ e·g > 0`, there is `t₀ > 0` such that
it is strictly larger at `σ(η + t·e)` than at `σ(η)` for every `0 < t < t₀`. -/
theorem exists_lt_log_emLikelihood_add_smul (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) (η e : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => Real.log (cond cut
      (G.cutEmLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)))
      (G.emLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩))))) (g R q) 0)
    (he : 0 < ∑ R, ∑ q : G.Production R, e R q * g R q) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      Real.log (cond cut (G.cutEmLikelihood γ d (G.softmaxShare η))
        (G.emLikelihood γ d (G.softmaxShare η))) <
      Real.log (cond cut (G.cutEmLikelihood γ d (G.softmaxShare (η + t • e)))
        (G.emLikelihood γ d (G.softmaxShare (η + t • e)))) := by
  simpa using HasDerivAt.exists_forall_lt_of_pos
    (hasDerivAt_log_emLikelihood_add_smul hadm cut d η e hg) he

/-- **A short enough gradient step raises the count log-likelihood.** At an admissible charge, on
either arm, for every count vector: where the gradient `g` at the share logits `η` is not zero there
is `t₀ > 0` with `LL_cnt(η) < LL_cnt(η + t·g)` for every `0 < t < t₀`. -/
theorem exists_lt_countLogLik_gradientStep (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (cnt η : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => ∑ T, ∑ p : G.Production T,
      cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)) T p))
      (g R q) 0) (hg0 : g ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ∑ T, ∑ p : G.Production T, cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare η) T p) <
        ∑ T, ∑ p : G.Production T,
          cnt T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • g)) T p) :=
  exists_lt_countLogLik_add_smul hadm cut cnt η g hg (sum_mul_self_pos hg0)

/-- **A short enough gradient step raises the observed likelihood.** At an admissible charge, on
either arm, for observation data: where the gradient `g` of the log of the observed likelihood at
the share logits `η` is not zero there is `t₀ > 0` such that it is strictly larger at `σ(η + t·g)`
than at `σ(η)` for every `0 < t < t₀`. -/
theorem exists_lt_log_emLikelihood_gradientStep (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    (d : G.ObservationData s) (η : G.ProdFun) {g : G.ProdFun}
    (hg : ∀ R (q : G.Production R), HasDerivAt (fun t : ℝ => Real.log (cond cut
      (G.cutEmLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)))
      (G.emLikelihood γ d (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩))))) (g R q) 0)
    (hg0 : g ≠ 0) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      Real.log (cond cut (G.cutEmLikelihood γ d (G.softmaxShare η))
        (G.emLikelihood γ d (G.softmaxShare η))) <
      Real.log (cond cut (G.cutEmLikelihood γ d (G.softmaxShare (η + t • g)))
        (G.emLikelihood γ d (G.softmaxShare (η + t • g)))) :=
  exists_lt_log_emLikelihood_add_smul hadm cut d η g hg (sum_mul_self_pos hg0)

end Skeleton

end PricedGrammars
