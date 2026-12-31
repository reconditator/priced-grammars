/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Pricing.ShareGauge
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.ShareTuning
import PricedGrammars.Pricing.ChargedSolveAnalytic
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.SoftmaxChartSmooth

/-!
# The drawn rows and the solved charges in logit coordinates: smooth and real-analytic

The share softmax `η ↦ softmaxShare η` parametrises the share vectors by unconstrained logit
vectors. At an admissible grammar, on either arm (the grammar itself or its cut skeleton), this
module reads the chart theory of the priced skeleton through that parametrisation: the softmax is
onto the share vectors with the gauge orbits as fibres, the drawn rows
`η ↦ drawnChart cut γ (softmaxShare η)` and the solved charges
`η ↦ (cutIf cut).momentMap γ η` are real-analytic at every logit vector, hence smooth of
every order, and the drawn rows of the softmax are onto the proper, strictly positive, subcritical
assignments.

## Main results

Regularity in the logits (admissible grammar, either arm):

* `Skeleton.analyticOnNhd_drawnChart_softmaxShare` — the drawn rows are analytic in the
  logits.
* `Skeleton.contDiff_drawnChart_softmaxShare` — hence `C^n` for every `n`.
* `Skeleton.analyticOnNhd_momentMap_cutIf` — the solved charges are analytic in
  the logits.
* `Skeleton.contDiff_momentMap_cutIf` — hence `C^n` for every `n`.

The chart in logit coordinates (admissible grammar, either arm):

* `Skeleton.range_softmaxShare` — the softmax is onto the share vectors (its fibres are the
  gauge orbits, `Skeleton.softmaxShare_eq_iff_isGaugeShift`).
* `Skeleton.range_drawnChart_softmaxShare`, `Skeleton.drawnChart_softmaxShare_eq_iff`
  — the drawn rows of the softmax are onto the proper, strictly positive, subcritical assignments,
  with fibres the gauge orbits.
* `Skeleton.isNonnegFixedPoint_softmaxShare` — at every logit vector the from-zero
  solves are a fixed point (and the drawn rows are safe,
  `Skeleton.drawnChart_safe`).

## Modeling decisions

* **Pricing coordinates.** The logits act on shares only; the drawn rows are the output of the
  pricing at the solved charges, never an edited row.
* **Composition, not re-derivation.** The share softmax is analytic everywhere and lands in the
  strictly positive unnormalised shares; the chart and the from-zero solves of the priced
  skeleton are analytic on the strictly positive unnormalised shares at a positive charge. The
  regularity results are the compositions.
* **The arm is a Boolean.** The full arm uses the chart bijection of the grammar, the cut arm that
  of the cut skeleton, whose image is read on the grammar. The priced skeleton inherits
  productivity from the admissible grammar; its productions are those of the grammar, so the
  charge is positive on it.
* **Two ingredients are other modules' lemmas.** Two logit vectors give the same shares exactly
  when they differ by a per-rule constant (`Skeleton.softmaxShare_eq_iff_isGaugeShift` of
  `ShareTuning`); on either arm the drawn rows are a bijection from the share vectors onto the
  proper, strictly positive, subcritical assignments (`Skeleton.bijOn_drawnChart` of
  `DrawnChartSafety`).

## Scope

* Only analyticity, smoothness and the chart's surjectivity and fibres in the logits; derivative
  formulas are elsewhere.
-/

@[expose] public section
section LogitRegularity

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The drawn rows are real-analytic in the logits.** At an admissible grammar, on either arm, the
map `η ↦ drawnChart cut γ (softmaxShare η)` is analytic at every logit vector. -/
theorem analyticOnNhd_drawnChart_softmaxShare {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    AnalyticOnNhd ℝ (fun η : G.ProdFun => G.drawnChart cut γ (G.softmaxShare η)) Set.univ := by
  intro η _
  have hchart := ChargedSolveAnalytic.analyticOnNhd_chart_charge (G := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive)
    (γ := γ) hadm.charge_pos (G.softmaxShare η) (G.softmaxShare_pos η)
  exact hchart.comp (SoftmaxChartSmooth.analyticAt_softmaxShare G η)

/-- **The drawn rows are smooth in the logits.** At an admissible grammar, on either arm, the map
`η ↦ drawnChart cut γ (softmaxShare η)` is `C^n` for every `n`. -/
theorem contDiff_drawnChart_softmaxShare {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun η : G.ProdFun => G.drawnChart cut γ (G.softmaxShare η)) :=
  (analyticOnNhd_drawnChart_softmaxShare hadm cut).contDiff

/-- **The solved charges are real-analytic in the logits.** At an admissible grammar, on either
arm, the map `η ↦ (cutIf cut).momentMap γ η` (the from-zero solves of the priced
skeleton at the softmax shares) is analytic at every logit vector. -/
theorem analyticOnNhd_momentMap_cutIf {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    AnalyticOnNhd ℝ (fun η : G.ProdFun => (G.cutIf cut).momentMap γ η) Set.univ := by
  intro η _
  have hsolve := ChargedSolveAnalytic.analyticOnNhd_chargedLfp (G := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive)
    (γ, (G.cutIf cut).softmaxShare η)
    ⟨hadm.charge_pos, (G.cutIf cut).softmaxShare_pos η⟩
  have hpair : AnalyticAt ℝ (fun η : G.ProdFun => (γ, (G.cutIf cut).softmaxShare η)) η :=
    analyticAt_const.prod (SoftmaxChartSmooth.analyticAt_softmaxShare (G.cutIf cut) η)
  exact AnalyticAt.comp (f := fun η : G.ProdFun => (γ, (G.cutIf cut).softmaxShare η))
    hsolve hpair

/-- **The solved charges are smooth in the logits.** At an admissible grammar, on either arm, the
map `η ↦ (cutIf cut).momentMap γ η` is `C^n` for every `n`. -/
theorem contDiff_momentMap_cutIf {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun η : G.ProdFun => (G.cutIf cut).momentMap γ η) :=
  (analyticOnNhd_momentMap_cutIf hadm cut).contDiff

end Skeleton

end PricedGrammars

end LogitRegularity

section LogitChartTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

variable [DecidableEq V]

omit [DecidableEq V] in
/-- **The softmax is onto the share vectors.** -/
theorem range_softmaxShare (G : Skeleton V) :
    Set.range G.softmaxShare = {m | G.IsShareVector m} :=
  Set.ext fun m => G.exists_softmaxShare_eq_iff m

/-- **The drawn rows of the softmax are onto the proper, strictly positive, subcritical
assignments**, at an admissible grammar, on either arm. -/
theorem range_drawnChart_softmaxShare (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    Set.range (fun η : G.ProdFun => G.drawnChart cut γ (G.softmaxShare η)) =
      {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} := by
  rw [show (fun η : G.ProdFun => G.drawnChart cut γ (G.softmaxShare η)) =
      G.drawnChart cut γ ∘ G.softmaxShare from rfl, Set.range_comp, range_softmaxShare]
  exact (bijOn_drawnChart hadm cut).image_eq

/-- **Two logit vectors give the same drawn rows exactly when they are gauge-related**, at an
admissible grammar, on either arm. -/
theorem drawnChart_softmaxShare_eq_iff (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η η' : G.ProdFun) :
    G.drawnChart cut γ (G.softmaxShare η) = G.drawnChart cut γ (G.softmaxShare η') ↔
      G.IsGaugeShift η η' := by
  rw [← G.softmaxShare_eq_iff_isGaugeShift]
  exact (bijOn_drawnChart hadm cut).injOn.eq_iff
    ⟨G.softmaxShare_pos η, G.softmaxShare_isShareNormalized η⟩
    ⟨G.softmaxShare_pos η', G.softmaxShare_isShareNormalized η'⟩

/-- **At every logit vector the from-zero solves are a fixed point**: at an admissible
grammar, on either arm, the from-zero solves of the priced skeleton at the softmax of a
logit vector are a fixed point of the charged operator. -/
theorem isNonnegFixedPoint_softmaxShare (G : Skeleton V) (s : V) {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (η : G.ProdFun) :
    (G.cutIf cut).IsNonnegFixedPoint γ (G.softmaxShare η)
      ((G.cutIf cut).chargedLfp γ (G.softmaxShare η)) :=
  ChargedLfp.isNonnegFixedPoint_chargedLfp
    (G := G.cutIf cut) hadm.charge_pos (G.softmaxShare_pos η)
    (G.cutIf_productive cut hadm.productive)

end Skeleton

end PricedGrammars

end LogitChartTheory
