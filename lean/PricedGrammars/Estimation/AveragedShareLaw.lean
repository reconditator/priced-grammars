/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.LogitChartAnalytic
import PricedGrammars.Estimation.ShareLocalAsymptoticNormality
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareSoftmax

/-!
# Laws on share vectors: the mean of the shares and the averaged derivation law

Let `π` be any probability law on the share space `G.ProdFun` (Borel structure of the product
topology) that is carried by share vectors. This file proves two facts about such a law on a
finite skeleton. The mean of the shares, `∫ m dπ(m)`, is again a share vector, so it prices
safely at every admissible charge. And the derivation law obtained by drawing a share vector by
`π` and then a derivation from the pricing at those shares, `π.bind (m ↦ P_{γ,m})`, is a
probability law on the derivations from the start: a drawn derivation finishes with probability
one. No hypothesis on `π` beyond being carried by share vectors is used, and none on the skeleton
beyond admissibility of the charge.

## Main results

* `Skeleton.isShareVector_integral` — `π` a probability law carried by share vectors: the mean
  `∫ m dπ(m)` is a share vector.
* `Skeleton.integral_pricesSafely` — the same `π`; at every admissible charge, on either priced
  skeleton, the from-zero solves at the mean are a fixed point and the drawn rows are
  proper, strictly positive and subcritical.
* `Skeleton.aemeasurable_shareLaw` — at an admissible charge, the derivation law at the shares is
  almost everywhere measurable in the shares under any law carried by share vectors.
* `Skeleton.isProbabilityMeasure_bind_shareLaw` — admissible charge, either arm, `π` a
  probability law carried by share vectors: `π.bind (m ↦ G.shareLaw cut γ m s)` has total mass one.

## Modeling decisions

* A law on share vectors is a `Measure G.ProdFun` with the Borel structure of the product
  topology on the shares; "carried by share vectors" is `∀ᵐ m ∂π, G.IsShareVector m`. Its mean is
  the Bochner integral of the identity, which exists because every share is bounded by the
  out-degree of its rule (`Skeleton.abs_le_n_of_isShareVector`).
* The averaged law is `Measure.bind`: the law of a derivation drawn at a share vector drawn by
  `π`. It is a law that is read, not a pricing output: it is not claimed to be the derivation law
  of any one share vector, and nothing is installed from it.
* `G.shareLaw cut γ m s` is the zero measure off the proper drawn rows; at a share vector it is the
  derivation law of the drawn rows. Measurability is proved through a formula that agrees with it
  at every share vector: the sum of point masses at the drawn rows of the shares whose share
  logits are `log m`, continuous in the shares through the smooth logit chart.

## Scope

* The rule type is finite. The countable form is not stated here.
* Nothing is claimed here about the expected size of the averaged law; in particular it is not
  claimed finite. It can be infinite, on one skeleton at the unit charge
  (`AveragedSizeWitness.uniformSegmentLaw_witness`), although at an admissible charge the
  derivation law at every share vector has finite expected size
  (`Skeleton.lintegral_nodeCount_shareLaw_ne_top`).
* The averaged law is not claimed to be the derivation law of a grammar.

## Tags

share vector, law on shares, mean of shares, averaged derivation law, Giry monad
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- Under a probability law carried by share vectors, every coordinate is integrable. -/
theorem integrable_eval_of_ae_isShareVector {G : Skeleton V} {π : Measure G.ProdFun}
    [IsProbabilityMeasure π] (hπ : ∀ᵐ m ∂π, G.IsShareVector m) (R : V) (p : G.Production R) :
    Integrable (fun m : G.ProdFun => m R p) π :=
  Integrable.of_bound ((continuous_apply p).comp (continuous_apply R)).aestronglyMeasurable
    (G.n R : ℝ) (hπ.mono fun _ hm => by
      rw [Real.norm_eq_abs]; exact abs_le_n_of_isShareVector hm R p)

/-- Under a probability law carried by share vectors, the identity is integrable. -/
theorem integrable_id_of_ae_isShareVector {G : Skeleton V} {π : Measure G.ProdFun}
    [IsProbabilityMeasure π] (hπ : ∀ᵐ m ∂π, G.IsShareVector m) :
    Integrable (fun m : G.ProdFun => m) π :=
  Integrable.of_eval fun R => Integrable.of_eval fun p =>
    integrable_eval_of_ae_isShareVector hπ R p

/-- The coordinates of the mean of a probability law carried by share vectors are the means of the
coordinates. -/
theorem integral_id_apply_of_ae_isShareVector {G : Skeleton V} {π : Measure G.ProdFun}
    [IsProbabilityMeasure π] (hπ : ∀ᵐ m ∂π, G.IsShareVector m) (R : V) (p : G.Production R) :
    (∫ m, m ∂π) R p = ∫ m, m R p ∂π := by
  rw [eval_integral (fun R => Integrable.of_eval fun p =>
    integrable_eval_of_ae_isShareVector hπ R p) R,
    eval_integral (fun p => integrable_eval_of_ae_isShareVector hπ R p) p]

/-- **The mean of the shares is a share vector.** Under any probability law carried by share
vectors, the mean `∫ m dπ(m)` is a share vector. -/
theorem isShareVector_integral {G : Skeleton V} {π : Measure G.ProdFun}
    [IsProbabilityMeasure π] (hπ : ∀ᵐ m ∂π, G.IsShareVector m) :
    G.IsShareVector (∫ m, m ∂π) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · rw [integral_id_apply_of_ae_isShareVector hπ]
    rw [integral_pos_iff_support_of_nonneg_ae (hπ.mono fun m hm => (hm.1 R p).le)
      (integrable_eval_of_ae_isShareVector hπ R p)]
    have h : ∀ᵐ m ∂π, m ∈ Function.support fun m : G.ProdFun => m R p :=
      hπ.mono fun m hm => (hm.1 R p).ne'
    have h' : (Function.support fun m : G.ProdFun => m R p) =ᵐ[π] Set.univ :=
      Filter.eventuallyEq_univ.mpr h
    rw [measure_congr h']
    simp
  · simp_rw [integral_id_apply_of_ae_isShareVector hπ]
    rw [← integral_finsetSum _ fun p _ => integrable_eval_of_ae_isShareVector hπ R p]
    rw [integral_congr_ae (g := fun _ => (G.n R : ℝ)) (hπ.mono fun m hm => hm.2 R)]
    simp

variable [DecidableEq V]

/-- **The mean of the shares prices safely.** Under any probability law carried by share vectors,
the mean `∫ m dπ(m)` is a share vector, and at every admissible charge, on either priced skeleton,
the from-zero solves at the mean are a fixed point and the drawn rows are proper,
strictly positive and subcritical. -/
theorem integral_pricesSafely (G : Skeleton V) (s : V) {π : Measure G.ProdFun}
    [IsProbabilityMeasure π] (hπ : ∀ᵐ m ∂π, G.IsShareVector m) :
    G.IsShareVector (∫ m, m ∂π) ∧
    ∀ (cut : Bool) (γ : G.ProdFun), G.IsAdmissibleGrammar s γ →
      (G.cutIf cut).IsNonnegFixedPoint γ (∫ m, m ∂π)
          ((G.cutIf cut).chargedLfp γ (∫ m, m ∂π)) ∧
        G.IsProperLaw (G.drawnChart cut γ (∫ m, m ∂π)) ∧
        G.IsPositiveLaw (G.drawnChart cut γ (∫ m, m ∂π)) ∧
        G.IsSubcriticalLaw (G.drawnChart cut γ (∫ m, m ∂π)) :=
  ⟨isShareVector_integral hπ, fun cut _ hadm =>
    ⟨ChargedLfp.isNonnegFixedPoint_chargedLfp hadm.charge_pos
        (isShareVector_integral hπ).1 (G.cutIf_productive cut hadm.productive),
      G.drawnChart_safe hadm cut (isShareVector_integral hπ)⟩⟩

/-- **The derivation law is almost surely measurable in the shares.** At an admissible charge, on
either priced skeleton, the map from shares to the derivation law at those shares agrees, at every
share vector, with a measurable map of the shares; so it is almost everywhere measurable under any
law carried by share vectors. -/
theorem aemeasurable_shareLaw {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {π : Measure G.ProdFun}
    (hπ : ∀ᵐ m ∂π, G.IsShareVector m) :
    AEMeasurable (fun m => G.shareLaw cut γ m s) π := by
  have hh : Continuous fun ζ : G.ProdFun => G.drawnChart cut γ (G.softmaxShare ζ) :=
    (contDiff_drawnChart_softmaxShare (n := 0) hadm cut).continuous
  have hlog : Measurable fun m : G.ProdFun => fun R (p : G.Production R) => Real.log (m R p) :=
    measurable_pi_lambda _ fun R => measurable_pi_lambda _ fun p =>
      Real.measurable_log.comp ((measurable_pi_apply p).comp (measurable_pi_apply R))
  have hL : ∀ τ : G.Derivation s, Measurable fun m : G.ProdFun =>
      G.logLik (G.drawnChart cut γ (G.softmaxShare fun R p => Real.log (m R p))) τ := by
    intro τ
    have hc : Continuous fun f : G.ProdFun => τ.pathStat f :=
      continuous_multiset_sum _ fun q _ => (continuous_apply q.2).comp (continuous_apply q.1)
    exact hc.measurable.comp (hlog.comp (hh.measurable.comp hlog))
  refine ⟨fun m => Measure.sum fun τ : G.Derivation s => ENNReal.ofReal (Real.exp
    (G.logLik (G.drawnChart cut γ (G.softmaxShare fun R p => Real.log (m R p))) τ)) •
      Measure.dirac τ, ?_, hπ.mono fun m hm => ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul]
    exact Measurable.tsum fun τ =>
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hL τ))).mul_const _
  · simp only
    rw [softmaxShare_log_eq G hm.1 hm.2]
    conv_lhs => rw [← Measure.sum_smul_dirac (G.shareLaw cut γ m s)]
    congr 1
    funext τ
    rw [shareLaw_singleton hadm cut hm τ]
    rfl

/-- **The averaged derivation law is a probability law.** Draw a share vector by any probability
law `π` carried by share vectors, then a derivation from its pricing at an admissible charge, on
either priced skeleton: the resulting law on derivations from `s` has total mass one, so a drawn
derivation finishes with probability one. -/
theorem isProbabilityMeasure_bind_shareLaw {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {π : Measure G.ProdFun}
    [IsProbabilityMeasure π] (hπ : ∀ᵐ m ∂π, G.IsShareVector m) :
    IsProbabilityMeasure (π.bind fun m => G.shareLaw cut γ m s) := by
  have hae : AEMeasurable (fun m => G.shareLaw cut γ m s) π :=
    aemeasurable_shareLaw hadm cut hπ
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hae]
  rw [lintegral_congr_ae (g := fun _ => (1 : ℝ≥0∞)) (hπ.mono fun m hm =>
    ((anchoredFlow_instances G s γ hadm cut).2.2.1 m hm).1.measure_univ)]
  simp

end Skeleton

end PricedGrammars
