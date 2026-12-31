/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CutSkeletonChartRadius

/-!
# The drawn rows of a share vector are safe, and their law is a derivation law

At an admissible charge and a share vector `m`, on either arm (the grammar itself, or its cut
skeleton), the drawn rows `drawnChart cut γ m` are a proper, strictly positive and subcritical
assignment on the grammar. Consequently the law at `(γ, m)` is a probability measure, equal to the
derivation law of the offspring law built from the drawn rows, and a data sample from it is exactly
an independent sequence of draws from that derivation law.

## Main results

* `Skeleton.drawnChart_safe` — the drawn rows are proper, positive and subcritical on `G`.
* `Skeleton.isSubcritical_lawOf_drawnChart` — the offspring law of the drawn rows is
  subcritical.
* `Skeleton.shareLaw_eq_derivPMF` — the law at `(γ, m)` is the derivation law of the drawn
  rows.
* `Skeleton.isProbabilityMeasure_shareLaw` — it is a probability measure.
* `Skeleton.IsDataSample.hasLaw_derivPMF` — a data sample has the derivation law at every
  draw.

## Modeling decisions

* **The arm is a Boolean.** The drawn rows are the chart of the priced skeleton; the full arm is
  the chart theory of `G`, the cut arm is the chart theory of the cut skeleton, whose image is the
  set of proper, positive, subcritical assignments on `G`.

## Scope

* Only the facts named above; the limit theorems for corpora drawn from the law are elsewhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The drawn rows are safe.** At an admissible charge and a share vector, on either arm, the
drawn rows are a proper, strictly positive and subcritical assignment on the grammar. -/
theorem drawnChart_safe {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    G.IsProperLaw (G.drawnChart cut γ m) ∧ G.IsPositiveLaw (G.drawnChart cut γ m) ∧
      G.IsSubcriticalLaw (G.drawnChart cut γ m) := by
  cases cut
  · exact ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  · exact (G.bijOn_chart_cutGraph hadm.productive (γ := γ) hadm.charge_pos).mapsTo hm

/-- The offspring law of the drawn rows of a share vector is subcritical. Here `G` is admissible
from `s` at the charge `γ`. -/
theorem isSubcritical_lawOf_drawnChart {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    DerivationLaw.IsSubcritical (ResidualLedger.lawOf G (G.drawnChart cut γ m)) :=
  ScoreRay.isSubcritical_lawOf (drawnChart_safe hadm cut hm).1.1
    (fun R => (drawnChart_safe hadm cut hm).1.2 R) (drawnChart_safe hadm cut hm).2.2

/-- **The law at a share vector is a derivation law.** At an admissible charge and a share vector,
on either arm, the law at `(γ, m)` from any rule is the derivation law of the offspring law of the
drawn rows. -/
theorem shareLaw_eq_derivPMF {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (R : V) :
    G.shareLaw cut γ m R =
      (DerivationLaw.derivPMF (ResidualLedger.lawOf G (G.drawnChart cut γ m))
        (isSubcritical_lawOf_drawnChart hadm cut hm) R).toMeasure := by
  rw [G.shareLaw_of_isProperLaw cut γ m R (drawnChart_safe hadm cut hm).1]
  exact G.derivationMeasure_eq_toMeasure_derivPMF _ (drawnChart_safe hadm cut hm).2.2 R

/-- The law at a share vector is a probability measure. Here `G` is admissible from `s` at the
charge `γ`. -/
theorem isProbabilityMeasure_shareLaw {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    (R : V) : IsProbabilityMeasure (G.shareLaw cut γ m R) := by
  rw [shareLaw_eq_derivPMF hadm cut hm R]
  infer_instance

/-- **A data sample draws from the derivation law.** A data sample from the law at a share vector
has, at every draw, the derivation law of the drawn rows, and its draws are independent. Here `G` is
admissible from `s` at the charge `γ`. -/
theorem IsDataSample.hasLaw_derivPMF {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : ℕ → Ω → G.Derivation s}
    (hdata : G.IsDataSample P τ (G.shareLaw cut γ m s)) :
    (∀ i, HasLaw (τ i) (DerivationLaw.derivPMF (ResidualLedger.lawOf G (G.drawnChart cut γ m))
        (isSubcritical_lawOf_drawnChart hadm cut hm) s).toMeasure P) ∧ iIndepFun τ P := by
  refine ⟨fun i => ?_, hdata.indep⟩
  rw [← shareLaw_eq_derivPMF hadm cut hm s]
  exact hdata.hasLaw i

/-- **The drawn rows are a bijection, on either arm.** At an admissible grammar, the drawn rows map
the share vectors bijectively onto the proper, strictly positive, subcritical assignments of the
grammar. -/
theorem bijOn_drawnChart {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) : Set.BijOn (G.drawnChart cut γ) {m |
    G.IsShareVector m} {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} := by
  cases cut
  · exact ChargedChartBijection.bijOn_chart hadm.productive hadm.charge_pos
  · exact G.bijOn_chart_cutGraph hadm.productive (γ := γ) hadm.charge_pos

end Skeleton

end PricedGrammars
