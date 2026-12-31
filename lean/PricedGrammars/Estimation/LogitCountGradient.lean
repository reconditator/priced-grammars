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
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.DerivationLaw.Moments.StatMomentDerivative
import PricedGrammars.Estimation.MapEMConvergence
import PricedGrammars.Estimation.MomentMapDerivative
import PricedGrammars.Estimation.PlugInEfficiency
import PricedGrammars.Estimation.ShareEMConvergence
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.ShareFisherInformation

/-!
# The logit gradient of a count log-likelihood

At a positive charge `γ` and share logits `η`, with drawn rows `P = P_{γ,σ(η)}` (`σ` the
share softmax), the count log-likelihood of a count vector `cnt` on the productions is
`LL_cnt(η) = Σ_R Σ_{p∈R} cnt(p)·ln P(p|R)`. Writing
`ln P(p|R) = ln σ_p + ln Γ̄(R) − ln n_R − ln Γ̄(p)`, its partial derivative in the logit `η_q` of a
production `q` of a rule `R` is the observed count less the share-predicted count plus one adjoint
solve:
`∂LL_cnt/∂η_q = cnt(q) − cnt(R)·σ_q/n_R + P(q|R)·(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹·ld)(R)`, with `J`
the solver Jacobian and `ld(S) = cnt(S)/Γ̄(S) − Σ_T Σ_p cnt(p)·c_p(S)/Γ̄(p)`. These partial
derivatives sum to zero over each rule (the gauge). For observation data, the derivative of the log
of the observed likelihood along any logit line is that of the count log-likelihood at the
expected counts of the posterior mixture (Fisher's identity).

## Main results

* `Skeleton.hasDerivAt_log_chart_line` — at a positive charge on a productive skeleton,
  the log of a chart output moves along a logit line by `dσ/σ + dΓ̄(R)/Γ̄(R) − dΓ̄(p)/Γ̄(p)`.
* `Skeleton.hasDerivAt_sum_mul_log_chart_prodBasis` — under the same hypotheses, the count
  log-likelihood of any real count vector has the partial derivative above in every logit.
* `Skeleton.sum_countGradient_eq_zero` — at a positive charge on a productive skeleton, the
  gradient expression sums to zero over each rule, whatever vector stands in the adjoint slot.
* `Skeleton.cutIf_countLogLik_logitGradient` — both statements at an admissible grammar, on
  either arm (the priced skeleton `G.cutIf cut`), rows the drawn rows `drawnChart`.
* `Skeleton.cutIf_hasDerivAt_log_emLikelihood_of_countLogLik` — Fisher's identity along a logit
  line, at an admissible grammar, on either arm, for any observation data and any direction.

## Modeling decisions

* **Objects.** The rows are the chart output `chart γ (softmaxShare η)` (on the priced skeleton,
  `drawnChart`), the solved charges `Γ̄` are `chargedLfp` (equivalently `momentMap`),
  `J` is `solverJacobian`, `cnt(R)` is `ruleMass`, and `c_p(S)` is `mult`. The partial derivative
  in `η_q` is the derivative at `0` of the function of `t` along `η + t·e_q`, `e_q = prodBasis`.
* **Counts.** The count vector is any real vector: neither a sign nor flow conservation is used.
* **The adjoint solve.** The derivative of the solved charges along `e_q` is the column
  `(I − J)⁻¹·𝟙_R·P(q|R)(Γ̄(q) − Γ̄(R))` of the residual Jacobian; contracting it against `ld` is
  read through the transposed resolvent `(I − Jᵀ)⁻¹`.
* **Fisher's identity** is proved in the local share coordinates `simplexCoords` (where the
  observation masses are differentiated by the score identity) and carried to the logit line
  through the curve `t ↦ simplexCoords (σ(η + t·e))`, whose shares are `σ(η + t·e)` at every `t`.
  The observed likelihood is `emLikelihood` (or `cutEmLikelihood` on the cut arm) and the law at a
  share vector is `repricedMeasure` (or `cutRepricedMeasure`), selected by `cond`.
* **Pricing coordinates.** The laws here are the derivation laws of the pricing output at a share
  vector and their posterior mixtures given the observations; nothing edits a probability.

## Scope

First derivatives only. The count-gradient statements need a positive charge on a productive
skeleton; the admissible-grammar statements hold on either arm.
Fisher's identity is stated as a transfer of a derivative along a logit line: it gives the
derivative of the log observed likelihood wherever the count log-likelihood at the posterior counts
has one (which `Skeleton.cutIf_countLogLik_logitGradient` supplies along every coordinate logit).
No claim is made about ascent or convergence of a gradient step.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

section CountGradient

variable {H : Skeleton V}

omit [DecidableEq V] in
/-- **The log of a drawn row along a logit line.** At a positive charge `γ` on a productive
skeleton, for logits `η`, a direction `e` and a production `p` of a rule `T`,
`t ↦ ln P_{γ,σ(η + t·e)}(p|T)` has derivative at `0` equal to
`dσ_p/σ_p + dΓ̄(T)/Γ̄(T) − (Σ_S c_p(S)·dΓ̄(S))/Γ̄(p)`, with `dσ` the softmax differential and `dΓ̄`
the derivative of the solved charges along `e`. -/
theorem hasDerivAt_log_chart_line (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η e : H.ProdFun) (T : V) (p : H.Production T) :
    HasDerivAt (fun t : ℝ => Real.log (H.chart γ (H.softmaxShare (η + t • e)) T p))
      (H.softmaxDifferential η e T p / H.softmaxShare η T p +
        fderiv ℝ (H.momentMap γ) η e T / H.momentMap γ η T -
        (∑ S, (H.mult T p S : ℝ) * fderiv ℝ (H.momentMap γ) η e S) /
          H.prodChargeFun γ (H.momentMap γ η) T p) 0 := by
  have hWfix := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
    (H.softmaxShare_pos η) hG
  have hn : (H.n T : ℝ) ≠ 0 := by
    have : 0 < H.n T := Fintype.card_pos_iff.mpr ⟨p⟩
    exact_mod_cast this.ne'
  have hWT : H.momentMap γ η T ≠ 0 := (chargedLfp_softmaxShare_pos hG hγ η p).ne'
  have hw : H.prodChargeFun γ (H.momentMap γ η) T p ≠ 0 :=
    (ChargedSolveDynamics.prodCharge_pos hγ hWfix.1 p).ne'
  have hσ : H.softmaxShare η T p ≠ 0 := (H.softmaxShare_pos η T p).ne'
  have hQ : H.chart γ (H.softmaxShare η) T p =
      H.softmaxShare η T p * H.momentMap γ η T /
        ((H.n T : ℝ) * H.prodChargeFun γ (H.momentMap γ η) T p) := rfl
  have hQ0 : H.chart γ (H.softmaxShare (η + (0 : ℝ) • e)) T p ≠ 0 := by
    rw [zero_smul, add_zero, hQ]
    exact div_ne_zero (mul_ne_zero hσ hWT) (mul_ne_zero hn hw)
  have h := (hasDerivAt_chart_line hG hγ η e T p).log hQ0
  rw [zero_smul, add_zero] at h
  convert h using 1
  rw [hQ]
  simp only [logitChartTangent]
  field_simp

/-- **The count log-likelihood moves with one adjoint solve along a coordinate logit.** At a
positive charge on a productive skeleton, for logits `η`, every count vector `cnt` and every
production `q` of a rule `R`, `t ↦ Σ_T Σ_p cnt(p)·ln P_{γ,σ(η + t·e_q)}(p|T)` has derivative at `0`
equal to `cnt(q) − cnt(R)·σ_q/n_R + P(q|R)·(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹·ld)(R)`, with
`ld(S) = cnt(S)/Γ̄(S) − Σ_T Σ_p cnt(p)·c_p(S)/Γ̄(p)` and `J` the solver Jacobian. -/
theorem hasDerivAt_sum_mul_log_chart_prodBasis [DecidableEq (Σ R : V, H.Production R)]
    (hG : H.Productive) {γ : H.ProdFun} (hγ : H.IsPositiveCharge γ)
    (η cnt : H.ProdFun) (R : V) (q : H.Production R) :
    HasDerivAt (fun t : ℝ => ∑ T, ∑ p : H.Production T, cnt T p *
        Real.log (H.chart γ (H.softmaxShare (η + t • H.prodBasis ⟨R, q⟩)) T p))
      (cnt R q - H.ruleMass cnt R * H.softmaxShare η R q / H.n R +
        H.chart γ (H.softmaxShare η) R q *
          (H.prodChargeFun γ (H.chargedLfp γ (H.softmaxShare η)) R q -
            H.chargedLfp γ (H.softmaxShare η) R) *
          ((1 - (H.solverJacobian γ (H.softmaxShare η))ᵀ)⁻¹ *ᵥ fun S =>
            H.ruleMass cnt S / H.chargedLfp γ (H.softmaxShare η) S -
              ∑ T, ∑ p : H.Production T, cnt T p * (H.mult T p S : ℝ) /
                H.prodChargeFun γ (H.chargedLfp γ (H.softmaxShare η)) T p) R) 0 := by
  set e := H.prodBasis ⟨R, q⟩ with he
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun T _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (hasDerivAt_log_chart_line hG hγ η e T p).const_mul (cnt T p)
  refine hsum.congr_deriv ?_
  set dW : V → ℝ := fderiv ℝ (H.momentMap γ) η e with hdW
  set σ := H.softmaxShare η with hσdef
  set W := H.momentMap γ η with hWdef
  set J := H.solverJacobian γ σ with hJ
  set ℓ := H.logitSource γ σ R q with hℓ
  set ld : V → ℝ := fun S => H.ruleMass cnt S / W S -
    ∑ T, ∑ p : H.Production T, cnt T p * (H.mult T p S : ℝ) / H.prodChargeFun γ W T p
    with hld
  have hWeq : W = H.chargedLfp γ σ := momentMap_eq H γ η
  have hdσ : ∀ T (p : H.Production T), H.softmaxDifferential η e T p / σ T p =
      e T p - (∑ r : H.Production T, σ T r * e T r) / H.n T := by
    intro T p
    rw [softmaxDifferential_apply, mul_div_cancel_left₀ _ (H.softmaxShare_pos η T p).ne']
  have hdWS : ∀ S, dW S = ((1 - J)⁻¹ *ᵥ Pi.single R ℓ) S := fun S =>
    residualJacobian_apply_eq_mulVec hG hγ η S R q
  have hsplit : ∀ T (p : H.Production T), cnt T p *
      (H.softmaxDifferential η e T p / σ T p + dW T / W T -
        (∑ S, (H.mult T p S : ℝ) * dW S) / H.prodChargeFun γ W T p) =
      cnt T p * e T p - cnt T p * ((∑ r : H.Production T, σ T r * e T r) / H.n T) +
        cnt T p * (dW T / W T - (∑ S, (H.mult T p S : ℝ) * dW S) /
          H.prodChargeFun γ W T p) := by
    intro T p
    rw [hdσ]
    ring
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have E1 : ∑ T, ∑ p : H.Production T, cnt T p * e T p = cnt R q := by
    simp only [he, sum_mul_prodBasis H cnt R q]
    simp [Pi.single_apply]
  have E2 : ∑ T, ∑ p : H.Production T, cnt T p * ((∑ r, σ T r * e T r) / H.n T) =
      H.ruleMass cnt R * σ R q / H.n R := by
    simp only [he, sum_mul_prodBasis H σ R q, ← Finset.sum_mul]
    rw [Finset.sum_eq_single R (fun T _ hT => by simp [hT]) (by simp)]
    simp [ruleMass_apply, mul_div_assoc]
  have E3 : ∑ T, ∑ p : H.Production T, cnt T p * (dW T / W T -
      (∑ S, (H.mult T p S : ℝ) * dW S) / H.prodChargeFun γ W T p) = ∑ S, dW S * ld S := by
    simp only [hld, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ruleMass_apply,
      Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
  have E4 : ∑ S, dW S * ld S = ℓ * ((1 - Jᵀ)⁻¹ *ᵥ ld) R := by
    have h : ∑ S, dW S * ld S = ld ⬝ᵥ ((1 - J)⁻¹ *ᵥ Pi.single R ℓ) := by
      simp only [dotProduct, hdWS, mul_comm]
    rw [h, dotProduct_mulVec, dotProduct_single, ← mulVec_transpose, transpose_nonsing_inv,
      transpose_sub, transpose_one, mul_comm]
  rw [E1, E2, E3, E4, hℓ, logitSource_apply, ← chart_eq, ← hWeq]

omit [DecidableEq V] in
/-- **The logit gradient of a count log-likelihood sums to zero over each rule** (the gauge): at a
positive charge on a productive skeleton, for logits `η` with softmax shares `σ`, every rule `R`,
every count vector `cnt` and every vector `X` on the rules,
`Σ_{q∈R} [cnt(q) − cnt(R)·σ_q/n_R + P(q|R)·(Γ̄(q) − Γ̄(R))·X(R)] = 0`. -/
theorem sum_countGradient_eq_zero (hG : H.Productive) {γ : H.ProdFun}
    (hγ : H.IsPositiveCharge γ) (η cnt : H.ProdFun) (X : V → ℝ) (R : V) :
    ∑ q : H.Production R, (cnt R q - H.ruleMass cnt R * H.softmaxShare η R q / H.n R +
      H.chart γ (H.softmaxShare η) R q *
        (H.prodChargeFun γ (H.chargedLfp γ (H.softmaxShare η)) R q -
          H.chargedLfp γ (H.softmaxShare η) R) * X R) = 0 := by
  have hn : (H.n R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : ∑ q : H.Production R, H.chart γ (H.softmaxShare η) R q *
      (H.prodChargeFun γ (H.chargedLfp γ (H.softmaxShare η)) R q -
        H.chargedLfp γ (H.softmaxShare η) R) = 0 := by
    simp_rw [chart_eq, ← logitSource_apply]
    exact sum_logitSource hG hγ η R
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h3, zero_mul, add_zero,
    ← Finset.sum_div, ← Finset.mul_sum, H.softmaxShare_isShareNormalized η R, mul_div_assoc,
    div_self hn, mul_one, ruleMass_apply, sub_self]

/-- **The logit gradient of a count log-likelihood at an admissible grammar**, on either arm (the
priced skeleton `G.cutIf cut`, rows the drawn rows): for every count vector `cnt` (no sign or flow
condition) and every production `q` of a rule `R`, the count log-likelihood
`LL_cnt(η) = Σ_T Σ_p cnt(p)·ln P_{γ,σ(η)}(p|T)` has partial derivative in `η_q` equal to
`cnt(q) − cnt(R)·σ_q/n_R + P(q|R)·(Γ̄(q) − Γ̄(R))·((I − Jᵀ)⁻¹·ld)(R)`, with
`ld(S) = cnt(S)/Γ̄(S) − Σ_T Σ_p cnt(p)·c_p(S)/Γ̄(p)` and `J` the solver Jacobian; and these partial
derivatives sum to zero over each rule. -/
theorem cutIf_countLogLik_logitGradient {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) [DecidableEq (Σ R : V, G.Production R)]
    (η cnt : G.ProdFun) :
    (∀ R (q : G.Production R),
      HasDerivAt (fun t : ℝ => ∑ T, ∑ p : G.Production T, cnt T p *
          Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • G.prodBasis ⟨R, q⟩)) T p))
        (cnt R q - G.ruleMass cnt R * G.softmaxShare η R q / G.n R +
          G.drawnChart cut γ (G.softmaxShare η) R q *
            ((G.cutIf cut).prodChargeFun γ
                ((G.cutIf cut).chargedLfp γ (G.softmaxShare η)) R q -
              (G.cutIf cut).chargedLfp γ (G.softmaxShare η) R) *
            ((1 - ((G.cutIf cut).solverJacobian γ (G.softmaxShare η))ᵀ)⁻¹ *ᵥ fun S =>
              G.ruleMass cnt S / (G.cutIf cut).chargedLfp γ (G.softmaxShare η) S -
                ∑ T, ∑ p : G.Production T, cnt T p * ((G.cutIf cut).mult T p S : ℝ) /
                  (G.cutIf cut).prodChargeFun γ
                    ((G.cutIf cut).chargedLfp γ (G.softmaxShare η)) T p) R) 0) ∧
    ∀ R, ∑ q : G.Production R, (cnt R q - G.ruleMass cnt R * G.softmaxShare η R q / G.n R +
          G.drawnChart cut γ (G.softmaxShare η) R q *
            ((G.cutIf cut).prodChargeFun γ
                ((G.cutIf cut).chargedLfp γ (G.softmaxShare η)) R q -
              (G.cutIf cut).chargedLfp γ (G.softmaxShare η) R) *
            ((1 - ((G.cutIf cut).solverJacobian γ (G.softmaxShare η))ᵀ)⁻¹ *ᵥ fun S =>
              G.ruleMass cnt S / (G.cutIf cut).chargedLfp γ (G.softmaxShare η) S -
                ∑ T, ∑ p : G.Production T, cnt T p * ((G.cutIf cut).mult T p S : ℝ) /
                  (G.cutIf cut).prodChargeFun γ
                    ((G.cutIf cut).chargedLfp γ (G.softmaxShare η)) T p) R) = 0 := by
  have hG := G.cutIf_productive cut hadm.productive
  have hγ : (G.cutIf cut).IsPositiveCharge γ := hadm.charge_pos
  let _ : DecidableEq (Σ R : V, (G.cutIf cut).Production R) :=
    ‹DecidableEq (Σ R : V, G.Production R)›
  exact ⟨fun R q => hasDerivAt_sum_mul_log_chart_prodBasis hG hγ η cnt R q,
    fun R => sum_countGradient_eq_zero hG hγ η cnt _ R⟩

end CountGradient

section FisherIdentity

open MeasureTheory Filter

/-- **Fisher's identity along a logit line**, at an admissible grammar, on either arm (the law at
a share vector is the law of the priced skeleton `G.cutIf cut`). For observation data `d`, logits
`η` and a direction `e`, write `N` for the expected counts of the posterior mixture of the law at
`σ(η)`. Whenever the count log-likelihood `t ↦ Σ_T Σ_p N(p)·ln P_{γ,σ(η + t·e)}(p|T)` has
derivative `D` at `0`, so has the log of the observed likelihood `t ↦ ln L(σ(η + t·e))`. -/
theorem cutIf_hasDerivAt_log_emLikelihood_of_countLogLik {G : Skeleton V} {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (d : G.ObservationData s)
    (η e : G.ProdFun) {D : ℝ}
    (hD : HasDerivAt (fun t : ℝ => ∑ T, ∑ p : G.Production T,
        G.expectedCountsUnder (d.posteriorMix (cond cut
          (G.cutRepricedMeasure γ (G.softmaxShare η) s) (G.repricedMeasure γ (G.softmaxShare η) s)))
          T p * Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • e)) T p)) D 0) :
    HasDerivAt (fun t : ℝ => Real.log (cond cut
        (G.cutEmLikelihood γ d (G.softmaxShare (η + t • e)))
        (G.emLikelihood γ d (G.softmaxShare (η + t • e))))) D 0 := by
  classical
  set m := G.softmaxShare η with hmdef
  have hm : G.IsShareVector m := ⟨G.softmaxShare_pos η, G.softmaxShare_isShareNormalized η⟩
  have hlaw := G.arm_repricedMeasure_eq_shareLaw cut γ m s
  set N := G.expectedCountsUnder (d.posteriorMix (cond cut
    (G.cutRepricedMeasure γ m s) (G.repricedMeasure γ m s))) with hN
  set ϑ0 := G.simplexCoords m with hϑ0
  -- the curve of local coordinates along the logit line
  set c : ℝ → G.CoordIdx → ℝ := fun t => G.simplexCoords (G.softmaxShare (η + t • e)) with hcdef
  have hcd : DifferentiableAt ℝ c 0 := by
    have hl : DifferentiableAt ℝ (fun t : ℝ => η + t • e) 0 :=
      (differentiableAt_const η).add (differentiableAt_id.smul_const e)
    have hσ : DifferentiableAt ℝ (fun θ : G.ProdFun => G.softmaxShare θ) (η + (0 : ℝ) • e) :=
      (SoftmaxChartSmooth.hasFDerivAt_softmaxShare G _).differentiableAt
    exact (differentiable_simplexCoords _).comp 0 (hσ.comp 0 hl)
  have hc : HasDerivAt c (deriv c 0) 0 := hcd.hasDerivAt
  have hc0 : c 0 = ϑ0 := by simp only [hcdef, zero_smul, add_zero, hϑ0, hmdef]
  have hcs : ∀ t, G.coordShares (c t) = G.softmaxShare (η + t • e) := fun t =>
    coordShares_simplexCoords (G.softmaxShare_isShareNormalized _)
  -- the two derivatives in the coordinates agree (Fisher's identity)
  obtain ⟨hFd, hFf⟩ := hasFDerivAt_log_observationLikelihood_coordShares hadm cut d hm
  obtain ⟨hCd, hCf⟩ := hasFDerivAt_sum_mul_log_drawnChart_coordShares hadm cut hm N
  have hD12 : fderiv ℝ (fun ϑ => Real.log
        (d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s))) ϑ0 =
      fderiv ℝ (fun ϑ => ∑ R, ∑ p : G.Production R,
        N R p * Real.log (G.drawnChart cut γ (G.coordShares ϑ) R p)) ϑ0 := by
    refine ContinuousLinearMap.ext fun δ => ?_
    rw [clm_apply_eq_sum_single (fderiv ℝ (fun ϑ => Real.log
        (d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s))) ϑ0) δ,
      clm_apply_eq_sum_single (fderiv ℝ (fun ϑ => ∑ R, ∑ p : G.Production R,
        N R p * Real.log (G.drawnChart cut γ (G.coordShares ϑ) R p)) ϑ0) δ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hFf b, hCf b, integral_score_posteriorMix_eq_sum hadm cut d hm b, hN, ← hlaw]
  -- along the curve
  have hFc := hFd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hCc := hCd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hCeq : ((fun ϑ => ∑ R, ∑ p : G.Production R,
      N R p * Real.log (G.drawnChart cut γ (G.coordShares ϑ) R p)) ∘ c) =
      fun t : ℝ => ∑ T, ∑ p : G.Production T, N T p *
        Real.log (G.drawnChart cut γ (G.softmaxShare (η + t • e)) T p) := by
    funext t
    simp only [Function.comp_apply, hcs]
  rw [hCeq] at hCc
  have hFeq : ((fun ϑ => Real.log
      (d.observationLikelihood (G.shareLaw cut γ (G.coordShares ϑ) s))) ∘ c) =
      fun t : ℝ => Real.log (cond cut
        (G.cutEmLikelihood γ d (G.softmaxShare (η + t • e)))
        (G.emLikelihood γ d (G.softmaxShare (η + t • e)))) := by
    funext t
    simp only [Function.comp_apply, hcs]
    exact congrArg Real.log (arm_emLikelihood_eq_observationLikelihood_shareLaw cut γ d _).symm
  rw [hFeq] at hFc
  rw [hD.unique hCc, ← hD12]
  exact hFc

end FisherIdentity

end Skeleton

end PricedGrammars
