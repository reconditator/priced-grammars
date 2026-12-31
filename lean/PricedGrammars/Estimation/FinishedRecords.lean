/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.PointwiseDerivationLaw
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Sweep.CutSkeletonLaw

/-!
# Records of a law given that its derivations finish

Let `Q` be a proper strictly positive law on a productive skeleton. The start `s` then finishes
with positive probability `q_s` (`Skeleton.extinctionVector_pos_of_productive`), possibly below
one (a supercritical `Q`). The derivations of `Q` that finish, recorded one by one, are draws of
the law that gives every finite derivation `τ` from `s` the mass `Q(τ)/q_s`. This module shows
that this law gives every derivation its likelihood under the conditioned rows `Q_fin`
(`Skeleton.extinctionDualRows`), which are a proper strictly positive law on the whole skeleton,
and is their derivation law when they are subcritical; that then it is the law priced by the
share vector read off `Q_fin` by the chart, on either arm, so the plug-in and pooled share
estimates of the records converge to that share vector almost surely; and that when some cyclic
component of `Q_fin` has block radius one, no share vector at any positive charge prices `Q_fin`.
The skeleton is productive throughout (admissible where the chart enters).

## Main results

* `Skeleton.isProperLaw_extinctionDualRows`, `Skeleton.isPositiveLaw_extinctionDualRows` — on a
  productive skeleton, the conditioned rows of a proper strictly positive law are a
  proper strictly positive law.
* `Skeleton.finished_records` — on a productive skeleton, at a proper strictly positive `Q`, the
  pointwise law `τ ↦ Q(τ)/q_s` is a probability measure, gives every derivation its likelihood under
  `Q_fin`, and is the derivation law of `Q_fin` whenever `Q_fin` is subcritical.
* `Skeleton.finished_records_import` — at an admissible grammar and charge and a proper strictly
  positive `Q`, on either arm, when `Q_fin` is subcritical: the chart's read-off of `Q_fin` is a
  share vector, its drawn rows are `Q_fin`, the law it prices is the pointwise law of the records,
  and for independent draws of that law the plug-in and pooled estimates (unweighted, any base share
  vector) converge almost surely to it.
* `Skeleton.drawnChart_ne_of_componentRadius_eq_one` — at an admissible grammar, rows with a
  cyclic component of block radius one are the drawn rows of no share vector, at any positive
  charge and on either arm.

## Modeling decisions

* The law of the records is written out as the pointwise law
  `Measure.sum fun τ => ENNReal.ofReal (τ.prob Q / q_s) • Measure.dirac τ`
  (`Skeleton.isProbabilityMeasure_sum_smul_dirac`): it is defined at every proper `Q`,
  supercritical included, and needs no subcritical rows.
* The estimates are those of the unweighted corpora `Skeleton.Corpus.ofSeq` of the first `n`
  draws; the two arms are selected by `cond cut`, the cut arm reading the cut skeleton
  `Skeleton.cutIf`.
* "Prices" is `Skeleton.drawnChart`: the drawn rows of a share vector at a charge.

## Scope

* The conditioned rows are shown proper and strictly positive only on a productive
  skeleton and at a strictly positive `Q`.
* The identification with the derivation law and the convergence of the estimates are stated
  only when `Q_fin` is subcritical. When `Q_fin` has a critical component this module proves only
  that no share vector prices it; the behaviour of the estimates there is not covered.

## Tags

conditioning on finishing, supercritical law, records, share estimates, consistency
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The conditioned rows are a proper law** on a productive skeleton, at a proper
strictly positive law. -/
theorem isProperLaw_extinctionDualRows (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    G.IsProperLaw (G.extinctionDualRows Q) :=
  ⟨extinctionDualRows_nonneg hQ, fun R =>
    sum_extinctionDualRows hQ (extinctionVector_pos_of_productive hprod hQ hQpos R)⟩

/-- **The conditioned rows are strictly positive** on a productive skeleton, at a
proper strictly positive law. -/
theorem isPositiveLaw_extinctionDualRows (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    G.IsPositiveLaw (G.extinctionDualRows Q) := by
  intro R p
  have hq := extinctionVector_pos_of_productive hprod hQ hQpos
  rw [extinctionDualRows_apply]
  exact div_pos (mul_pos (hQpos R p) (Finset.prod_pos fun S _ => pow_pos (hq S) _)) (hq R)

variable [DecidableEq V]

/-- **The records of a law given finishing.** On a productive skeleton, at a proper
strictly positive law `Q`, with `q_s > 0` the probability that a derivation from `s` finishes: the
conditioned rows `Q_fin` are a proper strictly positive law; the pointwise law `τ ↦ Q(τ)/q_s` on
the derivations from `s` is a probability measure giving every derivation its likelihood under
`Q_fin`; and when `Q_fin` is subcritical it is the derivation law of `Q_fin`. -/
theorem finished_records (hprod : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {s : V} :
    G.IsProperLaw (G.extinctionDualRows Q) ∧ G.IsPositiveLaw (G.extinctionDualRows Q) ∧
    IsProbabilityMeasure (Measure.sum fun τ : G.Derivation s =>
      ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) • Measure.dirac τ) ∧
    (∀ τ : G.Derivation s,
      (Measure.sum fun σ : G.Derivation s =>
        ENNReal.ofReal (σ.prob Q / G.extinctionVector Q s) • Measure.dirac σ) {τ} =
        ENNReal.ofReal (τ.prob (G.extinctionDualRows Q))) ∧
    (G.IsSubcriticalLaw (G.extinctionDualRows Q) →
      ∀ hfin : G.IsProperLaw (G.extinctionDualRows Q),
        G.derivationMeasure (G.extinctionDualRows Q) hfin s =
          Measure.sum fun τ : G.Derivation s =>
            ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) • Measure.dirac τ) := by
  have hpt : ∀ τ : G.Derivation s,
      ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) =
        ENNReal.ofReal (τ.prob (G.extinctionDualRows Q)) := fun τ => by
    rw [prob_extinctionDualRows hQ]
  refine ⟨isProperLaw_extinctionDualRows hprod hQ hQpos,
    isPositiveLaw_extinctionDualRows hprod hQ hQpos,
    isProbabilityMeasure_sum_smul_dirac (tsum_ofReal_prob_div_extinctionVector hQ
      (extinctionVector_pos_of_productive hprod hQ hQpos s)),
    fun τ => by rw [Measure.sum_smul_dirac_singleton, hpt], fun hsub hfin => ?_⟩
  rw [derivationMeasure_eq_sum_smul_dirac hfin hsub s]
  simp only [hpt]

/-- **A subcritical conditioned law is priced, and its records are consistent data.** At an
admissible grammar and charge `γ`, on either arm, at a proper strictly positive law `Q` whose
conditioned rows `Q_fin` are subcritical: the
chart's read-off `m = χ_γ⁻¹(Q_fin)` of the priced skeleton is a share vector, its drawn rows are
`Q_fin`, the law it prices from `s` is the pointwise law `τ ↦ Q(τ)/q_s` of the records; and for
independent draws of that law, almost surely the plug-in and the pooled share estimates of the
first `n` draws (unweighted, any base share vector `m0`) converge to `m` at every production. -/
theorem finished_records_import {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw (G.extinctionDualRows Q)) :
    G.IsShareVector ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q)) ∧
    G.drawnChart cut γ ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q)) =
      G.extinctionDualRows Q ∧
    G.shareLaw cut γ ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q)) s =
      (Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) • Measure.dirac τ) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      (τ : ℕ → Ω → G.Derivation s), G.IsDataSample P τ (Measure.sum fun σ : G.Derivation s =>
        ENNReal.ofReal (σ.prob Q / G.extinctionVector Q s) • Measure.dirac σ) →
      ∀ᵐ ω ∂P, ∀ R (p : G.Production R),
        Tendsto (fun n => cond cut
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPlugInEstimate
              γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).plugInEstimate
              γ m0) R p) atTop
          (𝓝 ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q) R p)) ∧
        Tendsto (fun n => cond cut
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).cutPooledEstimate
              γ m0)
            ((Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pooledEstimate
              γ m0) R p) atTop
          (𝓝 ((G.cutIf cut).chartInv γ (G.extinctionDualRows Q) R p)) := by
  have hfinP := isProperLaw_extinctionDualRows hadm.productive hQ hQpos
  have hfinQ := isPositiveLaw_extinctionDualRows hadm.productive hQ hQpos
  set H := G.cutIf cut
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hHsub : H.IsSubcriticalLaw (G.extinctionDualRows Q) :=
    G.isSubcriticalLaw_cutIf cut hfinP.1 hsub
  have hm : G.IsShareVector (H.chartInv γ (G.extinctionDualRows Q)) :=
    ChargedChartBijection.isShareVector_chartInv hγ hfinP hfinQ hHsub
  have hchart : G.drawnChart cut γ (H.chartInv γ (G.extinctionDualRows Q)) =
      G.extinctionDualRows Q := by
    exact (drawnChart_eq G cut γ _).trans
      (ChargedChartBijection.chart_chartInv hγ hfinP hfinQ hHsub)
  have hlaw : G.shareLaw cut γ (H.chartInv γ (G.extinctionDualRows Q)) s =
      (Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) • Measure.dirac τ) := by
    have hsafe := drawnChart_safe hadm cut hm
    refine Measure.ext_of_singleton fun τ => ?_
    rw [shareLaw_of_isProperLaw G cut γ _ s hsafe.1,
      RootConditioning.derivationMeasure_singleton G hsafe.1 hsafe.2.2,
      Measure.sum_smul_dirac_singleton, hchart, prob_extinctionDualRows hQ]
  refine ⟨hm, hchart, hlaw, fun P τ hdata => ?_⟩
  rw [← hlaw] at hdata
  filter_upwards [ae_tendsto_plugIn G s γ hadm cut _ m0 hm hm0 P τ hdata,
    pooled_strong_consistency G s γ hadm cut _ m0 hm hm0 P τ hdata] with ω h1 h2
  exact fun R p => ⟨h1 R p, h2.2.2.1 R p⟩

/-- **Rows with a critical cyclic component are priced by no share vector.** At an admissible
grammar, if some cyclic component of `G` carries block radius one under the rows `Q`, then for
every positive charge, every share vector and either arm, the drawn rows differ from `Q`: drawn
rows are subcritical, and a block radius never exceeds the spectral radius.

Kept, though the proof does not read it: that `C` is a cyclic component. A critical component is a
cyclic component of block radius one; no block of rules at all has radius one under drawn rows. -/
theorem drawnChart_ne_of_componentRadius_eq_one {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun}
    (hcrit : ∃ C, C ∈ Condensation.cycComponents G ∧ (G.meanMatrix Q).componentRadius C = 1) :
    ∀ (cut' : Bool) (γ' m' : G.ProdFun), G.IsPositiveCharge γ' → G.IsShareVector m' →
      G.drawnChart cut' γ' m' ≠ Q := by
  intro cut' γ' m' hγ' hm' heq
  obtain ⟨C, -, hC⟩ := hcrit
  have hadm' : G.IsAdmissibleGrammar s γ' :=
    ⟨hadm.preconditioned, hadm.productive, hγ'.isActiveCharge s⟩
  have hsafe := drawnChart_safe hadm' cut' hm'
  rw [heq] at hsafe
  have hlt := (Matrix.realRadius_lt_one_iff _).2 hsafe.2.2
  have hle := Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hsafe.1.1) C
  linarith

end Skeleton

end PricedGrammars
