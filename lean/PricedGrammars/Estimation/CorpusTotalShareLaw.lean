/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PricedGrammars.Classical.Probability.EsseenSmoothing
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Estimation.CorpusTotalNormalBound

/-!
# The normal bound on a corpus total drawn from a share law

The two normal-approximation bounds of `PricedGrammars.Estimation.CorpusTotalNormalBound` on the
standardised total of a statistic over `N` independent derivations, read at the law of an
admissible grammar priced at a share vector by either arm (`Skeleton.shareLaw`).

## Main results

* `Skeleton.IsDataSample.kolmogorovDist_corpusTotal_le_shareLaw` — at an admissible grammar
  `(G, s, γ)`, a share vector `m*` and either arm, for a data sample of `shareLaw cut γ m* s`
  with variance `σ² > 0` of the statistic and `N ≥ 1`: the Kolmogorov distance of the
  standardised total from the standard normal law is at most `21/4·E|X − E X|³/(σ³√N)` and at most
  `21/4·√(3 + cum_4/σ⁴)/√N`, with the mean and the fourth cumulant those of the drawn chart.
  It restates `Skeleton.IsDataSample.kolmogorovDist_corpusTotal_le` and
  `Skeleton.IsDataSample.kolmogorovDist_corpusTotal_le_cumulantVector` at the drawn chart, with
  `Skeleton.drawnChart_safe` and `Skeleton.shareLaw_of_isProperLaw`.

## Modeling decisions

* **The law is the pricing output.** `shareLaw cut γ m* s` is the derivation law of the drawn
  chart `drawnChart cut γ m*`, which is proper, strictly positive and subcritical at an admissible
  grammar; nothing is installed and no row is edited.

## Scope

* The bounds are upper bounds, stated for `N ≠ 0` and `σ > 0`; they inherit the scope of the
  restated theorems.

## Tags

corpus total, normal approximation, Kolmogorov distance, share law, admissible grammar
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace IsDataSample

/-- **The normal bounds at a share law.** At an admissible grammar, a share vector `m*` and either
arm, for a data sample of the derivation law `shareLaw cut γ m* s`, a statistic `X` of variance
`σ² > 0` under it and `N ≥ 1`, the total of `X` over the first `N` draws, centred at `N` times the
mean and divided by `σ√N`, is within `21/4·E|X − E X|³/(σ³√N)` and within `21/4·√(3 + cum_4/σ⁴)/√N`
of the standard normal law in Kolmogorov distance. Here `cum_4` is the fourth cumulant of `X`. -/
theorem kolmogorovDist_corpusTotal_le_shareLaw {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (mstar : G.ProdFun)
    (hmstar : G.IsShareVector mstar) (f : G.ProdFun) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (τ : ℕ → Ω → G.Derivation s)
    (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) (σ : ℝ) (hσ : 0 < σ)
    (hvar : variance (fun t : G.Derivation s => t.pathStat f) (G.shareLaw cut γ mstar s) =
      σ ^ 2) (N : ℕ) (hN : N ≠ 0) :
    let Q := G.drawnChart cut γ mstar
    let hQ : G.IsProperLaw Q := (Skeleton.drawnChart_safe hadm cut hmstar).1
    kolmogorovDist (P.map fun ω => (σ * Real.sqrt (N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * G.statMean Q hQ f s))
        (gaussianReal 0 1) ≤
      (21 / 4 * ∫ t, |t.pathStat f - G.statMean Q hQ f s| ^ 3 ∂(G.shareLaw cut γ mstar s)) /
        (σ ^ 3 * Real.sqrt (N : ℝ)) ∧
    kolmogorovDist (P.map fun ω => (σ * Real.sqrt (N : ℝ))⁻¹ *
        (∑ k ∈ Finset.range N, (τ k ω).pathStat f - N * G.statMean Q hQ f s))
        (gaussianReal 0 1) ≤
      21 / 4 * Real.sqrt (3 + G.cumulantVector Q hQ f 4 s / σ ^ 4) / Real.sqrt (N : ℝ) := by
  intro Q hQ
  have hsub := (Skeleton.drawnChart_safe hadm cut hmstar).2.2
  rw [G.shareLaw_of_isProperLaw cut γ mstar s hQ] at hdata hvar ⊢
  exact ⟨kolmogorovDist_corpusTotal_le hQ hsub f s hdata hσ hvar hN,
    kolmogorovDist_corpusTotal_le_cumulantVector hQ hsub f s hdata hσ hvar hN⟩

end IsDataSample

end Skeleton

end PricedGrammars
