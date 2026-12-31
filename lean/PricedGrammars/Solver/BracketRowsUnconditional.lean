/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.NegMulLogEnclosure
public import PricedGrammars.Classical.Order.BracketRowSpread
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Solver.BracketVisitation
import PricedGrammars.Classical.InformationTheory.NegMulLogBounds
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances
import PricedGrammars.Solver.BracketFunctionalInstances
import PricedGrammars.Solver.BracketIntervalCertificate
import PricedGrammars.Solver.BracketMomentEnclosure

/-!
# Bracket enclosures with the row parts at every bracket

A subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of the charge system give row bounds
`P̲ ≤ P ≤ P̄` at every production. The additive functionals (the mean of a statistic, the
entropy, the divergence to a priced law, the cross expected charges) and the second moments (the
variance and the covariance of a statistic) each have three parts: a per-row enclosure, a total
enclosure built from the tree-law visitations `v̲_s`, `v̄_s` of the two row bounds, and a closing
limit of the row ends along brackets that close. Only the total needs a checked vector `M̄ z ≤ ϑ z`
(`z > 0`, `ϑ < 1`) for the upper visitation. This module states each functional with its row
enclosure and its closing limit at every bracket and the total under a checked vector: the additive
functionals first at any proper law of spectral radius below one between two row bounds, then all
of them at a priced grammar and at the drawn rows of a cut pricing, the two laws that a bracket of
a pricing equation bounds.

## Main results

* `Skeleton.statMean_rows_total_of_row_bounds`,
  `Skeleton.derivationEntropy_rows_total_of_row_bounds`,
  `Skeleton.treeDivergence_rows_total_of_row_bounds`,
  `Skeleton.expectedCharge_rows_total_of_row_bounds`: at a proper law `Q` of spectral radius below
  one with `0 ≤ lo ≤ Q ≤ hi`, the row enclosure, the total enclosure under every checked vector of
  `hi`, and the closing of the row ends along row assignments tending to `Q`. The divergence is to
  a proper, strictly positive law.
* `PricedGrammar.statMean_bracket_rows_total`, `PricedGrammar.derivationEntropy_bracket_rows_total`,
  `PricedGrammar.treeDivergence_bracket_rows_total`,
  `PricedGrammar.expectedCharge_bracket_rows_total`: at a priced grammar, the row
  enclosure and the closing limit at every bracket, the
  total enclosure under every checked vector. The divergence is to any priced law.
* `PricedGrammar.variance_bracket_rows_total`, `PricedGrammar.covariance_bracket_rows_total`: the
  same for the variance and the covariance of statistics of either sign, given mean bounds
  `μ̲ ≤ φ^f ≤ μ̄` at every start, and closing mean bounds tending to `φ^f`.
* `CutPricing.statMean_bracket_rows_total`, `CutPricing.derivationEntropy_bracket_rows_total`,
  `CutPricing.treeDivergence_bracket_rows_total`,
  `CutPricing.expectedCharge_bracket_rows_total`,
  `CutPricing.variance_bracket_rows_total`, `CutPricing.covariance_bracket_rows_total`: the same
  at the drawn rows on `G` of a cut pricing, with a bracket of the cut solve.

## Modeling decisions

* The statements at a priced grammar and at a cut pricing are the general ones read at the row
  bounds of the bracket: `Q` is the pricing output, or the drawn rows on `G`. The general
  statements for the variance and the covariance are in `BracketMomentEnclosure`.
* The checked vector is quantified inside the conclusion, on the total conjuncts only; the row
  enclosures and closing limits are stated with no checked vector, because the row bounds
  `P̲ ≤ P ≤ P̄` hold at every bracket.
* The objects (`PricedGrammar.rowLo`, `PricedGrammar.rowHi`, `encloseLo`, `encloseHi`,
  `Real.negMulLogLo`, `Real.negMulLogHi`, `Real.rowSpreadLo`, `Real.rowSpreadHi`,
  `Real.rowCoSpreadLo`, `Real.rowCoSpreadHi`) are those of `BracketVisitation`, `NegMulLogEnclosure`
  and `BracketRowSpread`; every total is read off the visit-weighted enclosure
  `Skeleton.sum_visits_mul_enclosure_of_row_bounds`.
* The charge is the priced grammar's own (general) charge.

## Scope

* The total enclosures need a checked vector; without one only the lower tree-law visitation is
  known to bound the true tree-law visitation, and no total is claimed.
* The variance and covariance enclosures take the mean bounds as hypotheses; they are not built
  here.
* The divergence is stated with the bracketed law drawing and a priced second law; the reverse
  direction is in `BracketFunctionalInstances`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### At a proper law between row bounds -/

/-- **Every statistic's mean under row bounds.** Let `Q` be a proper law of spectral radius below
one, `0 ≤ lo ≤ Q ≤ hi` entrywise, and `f` any (signed) statistic. Per row,
`Σ_p (lo f⁺ − hi f⁻) ≤ ⟨f⟩_R ≤ Σ_p (hi f⁺ − lo f⁻)`; under every checked vector of `hi` the path
statistic is integrable and its mean from `s` lies between the two ends built from the tree-law
visitations of `lo` and `hi`; along row assignments tending to `Q` both row ends tend to `⟨f⟩_R`.
Here `⟨f⟩_R` is the mean of `f` over the row of `R`, and a checked vector of `hi` is a `z > 0` with
`M_hi z ≤ ϑ z` for some `ϑ < 1`, `M_hi` the mean matrix of `hi`. -/
theorem statMean_rows_total_of_row_bounds {Q lo hi : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hb : ∀ R (p : G.Production R), lo R p ≤ Q R p ∧ Q R p ≤ hi R p)
    (s : V) (f : G.ProdFun)
    {ι : Type*} {l : Filter ι} {Plo Phi : ι → G.ProdFun}
    (ht : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)) ∧
      Tendsto (fun i => Phi i R p) l (𝓝 (Q R p))) :
    (∀ R : V,
      ∑ p : G.Production R, (lo R p * max (f R p) 0 - hi R p * max (-f R p) 0) ≤
        G.pricedAvg Q R (f R) ∧
      G.pricedAvg Q R (f R) ≤
        ∑ p : G.Production R, (hi R p * max (f R p) 0 - lo R p * max (-f R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) →
      Integrable (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQ s) ∧
      encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => ∑ p : G.Production R, (lo R p * max (f R p) 0 - hi R p * max (-f R p) 0)) ≤
        G.statMean Q hQ f s ∧
      G.statMean Q hQ f s ≤ encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => ∑ p : G.Production R, (hi R p * max (f R p) 0 - lo R p * max (-f R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (Plo i R p * max (f R p) 0 - Phi i R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg Q R (f R))) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (Phi i R p * max (f R p) 0 - Plo i R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg Q R (f R))) := by
  have hrow := fun R : V =>
    Real.sum_signed_row_enclosure (g := f R) (fun p => (hb R p).1) fun p => (hb R p).2
  refine ⟨hrow, fun z ϑ hz hϑ hcert => ?_, fun R =>
    tendsto_signed_row_ends (fun p => (ht R p).1) fun p => (ht R p).2⟩
  obtain ⟨hint, heq⟩ := LawVisitation.statMean_eq_sum_visits hQ hsub s f
  rw [heq]
  exact ⟨hint, sum_visits_mul_enclosure_of_row_bounds hQ hsub h0 (fun R p => (hb R p).1)
    (fun R p => (hb R p).2) s hz hϑ hcert hrow⟩

/-- **The cross expected charges under row bounds**: the expected `B`-charge from `s` is the mean of
the statistic `B`, so `statMean_rows_total_of_row_bounds` reads as an enclosure of it. Here `Q` is
proper and subcritical and lies entrywise between `lo ≥ 0` and `hi`, and in the limit clause `Plo`
and `Phi` tend to `Q`. -/
theorem expectedCharge_rows_total_of_row_bounds {Q lo hi : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hb : ∀ R (p : G.Production R), lo R p ≤ Q R p ∧ Q R p ≤ hi R p)
    (s : V) (B : G.ProdFun)
    {ι : Type*} {l : Filter ι} {Plo Phi : ι → G.ProdFun}
    (ht : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)) ∧
      Tendsto (fun i => Phi i R p) l (𝓝 (Q R p))) :
    (∀ R : V,
      ∑ p : G.Production R, (lo R p * max (B R p) 0 - hi R p * max (-B R p) 0) ≤
        G.pricedAvg Q R (B R) ∧
      G.pricedAvg Q R (B R) ≤
        ∑ p : G.Production R, (hi R p * max (B R p) 0 - lo R p * max (-B R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => ∑ p : G.Production R, (lo R p * max (B R p) 0 - hi R p * max (-B R p) 0)) ≤
        G.expectedCharge B Q s ∧
      G.expectedCharge B Q s ≤ encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => ∑ p : G.Production R, (hi R p * max (B R p) 0 - lo R p * max (-B R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (Plo i R p * max (B R p) 0 - Phi i R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg Q R (B R))) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (Phi i R p * max (B R p) 0 - Plo i R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg Q R (B R))) := by
  obtain ⟨hrow, htot, hclo⟩ := statMean_rows_total_of_row_bounds hQ hsub h0 hb s B ht
  rw [LawVisitation.expectedCharge_eq_sum_visits_pricedAvg hQ hsub B s,
    ← (LawVisitation.statMean_eq_sum_visits hQ hsub s B).2]
  exact ⟨hrow, fun z ϑ hz hϑ hcert => (htot z ϑ hz hϑ hcert).2, hclo⟩

/-- **Entropy under row bounds.** Let `Q` be a proper law of spectral radius below one and
`0 ≤ lo ≤ Q ≤ hi` entrywise. Per row, `Σ_p negMulLogLo(lo, hi) ≤ H_R ≤ Σ_p negMulLogHi(lo, hi)`;
under every checked vector of `hi` the entropy of the law of derivations from `s` is a convergent
sum lying between the two ends built from the tree-law visitations of `lo` and `hi`; along row
assignments tending to `Q` both row ends tend to `H_R`. Here `H_R` is the entropy of the row of `R`,
and a checked vector of `hi` is a `z > 0` with `M_hi z ≤ ϑ z` for some `ϑ < 1`, `M_hi` the mean
matrix of `hi`. -/
theorem derivationEntropy_rows_total_of_row_bounds {Q lo hi : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hb : ∀ R (p : G.Production R), lo R p ≤ Q R p ∧ Q R p ≤ hi R p)
    (s : V)
    {ι : Type*} {l : Filter ι} {Plo Phi : ι → G.ProdFun}
    (ht : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)) ∧
      Tendsto (fun i => Phi i R p) l (𝓝 (Q R p))) :
    (∀ R : V,
      ∑ p : G.Production R, Real.negMulLogLo (lo R p) (hi R p) ≤
        ∑ p : G.Production R, Real.negMulLog (Q R p) ∧
      ∑ p : G.Production R, Real.negMulLog (Q R p) ≤
        ∑ p : G.Production R, Real.negMulLogHi (lo R p) (hi R p)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob Q)) ∧
      encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => ∑ p : G.Production R, Real.negMulLogLo (lo R p) (hi R p)) ≤
        G.derivationEntropy Q s ∧
      G.derivationEntropy Q s ≤ encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s)
          (fun R => ∑ p : G.Production R, Real.negMulLogHi (lo R p) (hi R p))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, Real.negMulLogLo (Plo i R p) (Phi i R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (Q R p))) ∧
      Tendsto (fun i => ∑ p : G.Production R, Real.negMulLogHi (Plo i R p) (Phi i R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (Q R p))) := by
  have hrow := fun R : V => And.intro
    (Finset.sum_le_sum fun (p : G.Production R) (_ : p ∈ Finset.univ) =>
      Real.negMulLogLo_le_negMulLog (h0 R p) (hb R p).1 (hb R p).2)
    (Finset.sum_le_sum fun (p : G.Production R) (_ : p ∈ Finset.univ) =>
      Real.negMulLog_le_of_mem_Icc (h0 R p) (hb R p))
  refine ⟨hrow, fun z ϑ hz hϑ hcert => ?_, fun R => ⟨tendsto_finsetSum _ fun p _ =>
      (Real.tendsto_negMulLogLo_negMulLogHi (ht R p).1 (ht R p).2).1,
    tendsto_finsetSum _ fun p _ => (Real.tendsto_negMulLogLo_negMulLogHi (ht R p).1 (ht R p).2).2⟩⟩
  have hrowEq : ∀ R : V, G.pricedAvg Q R (fun p => -Real.log (Q R p)) =
      ∑ p : G.Production R, Real.negMulLog (Q R p) := fun R =>
    Finset.sum_congr rfl fun p _ => by rw [Real.negMulLog]; ring
  rw [EmphasisGradient.derivationEntropy_eq_expectedCharge_neg_log hQ hsub s,
    LawVisitation.expectedCharge_eq_sum_visits_pricedAvg hQ hsub _ s]
  simp only [hrowEq]
  exact ⟨((LawVisitation.tsum_negMulLog_prob_eq_sum_visits hQ
      (Skeleton.tsum_ofReal_prob_eq_one hQ hsub s)).2.2 hsub).1,
    sum_visits_mul_enclosure_of_row_bounds hQ hsub h0 (fun R p => (hb R p).1)
      (fun R p => (hb R p).2) s hz hϑ hcert hrow⟩

/-- **The divergence to a second law under row bounds, the bracketed law drawing.** Let `Q` be a
proper law of spectral radius below one, `0 ≤ lo ≤ Q ≤ hi` entrywise, and `W` a proper, strictly
positive law. Per row, `KL_R(Q ‖ W)` lies between `Σ_p (−negMulLogHi(lo, hi) − lo ln W)` and
`Σ_p (−negMulLogLo(lo, hi) − hi ln W)`; under every checked vector of `hi` the divergence
`KL_s(Q ‖ W)` of the laws of derivations from `s` is a convergent sum lying between the two ends
built from the tree-law visitations of `lo` and `hi`; along row assignments tending to `Q` both row
ends tend to `KL_R(Q ‖ W)`. Here `KL_R` is the divergence between the rows of `R`, and a checked
vector of `hi` is a `z > 0` with `M_hi z ≤ ϑ z` for some `ϑ < 1`, `M_hi` the mean matrix of `hi`. -/
theorem treeDivergence_rows_total_of_row_bounds {Q lo hi W : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (h0 : ∀ R (p : G.Production R), 0 ≤ lo R p)
    (hb : ∀ R (p : G.Production R), lo R p ≤ Q R p ∧ Q R p ≤ hi R p)
    (hW : G.IsProperLaw W) (hWpos : G.IsPositiveLaw W) (s : V)
    {ι : Type*} {l : Filter ι} {Plo Phi : ι → G.ProdFun}
    (ht : ∀ R (p : G.Production R), Tendsto (fun i => Plo i R p) l (𝓝 (Q R p)) ∧
      Tendsto (fun i => Phi i R p) l (𝓝 (Q R p))) :
    (∀ R : V,
      ∑ p : G.Production R, (-Real.negMulLogHi (lo R p) (hi R p) - lo R p * Real.log (W R p)) ≤
        VisitKL.rowKL G Q W R ∧
      VisitKL.rowKL G Q W R ≤
        ∑ p : G.Production R, (-Real.negMulLogLo (lo R p) (hi R p) - hi R p * Real.log (W R p))) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix hi *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s =>
        τ.prob Q * (Real.log (τ.prob Q) - Real.log (τ.prob W))) ∧
      encloseLo (G.treeLawVisitation lo s) (G.treeLawVisitation hi s) (fun R =>
          ∑ p : G.Production R, (-Real.negMulLogHi (lo R p) (hi R p) - lo R p * Real.log (W R p))) ≤
        VisitKL.treeDivergence G s Q W ∧
      VisitKL.treeDivergence G s Q W ≤
        encloseHi (G.treeLawVisitation lo s) (G.treeLawVisitation hi s) (fun R =>
          ∑ p : G.Production R,
            (-Real.negMulLogLo (lo R p) (hi R p) - hi R p * Real.log (W R p)))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogHi (Plo i R p) (Phi i R p) - Plo i R p * Real.log (W R p))) l
        (𝓝 (VisitKL.rowKL G Q W R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogLo (Plo i R p) (Phi i R p) - Phi i R p * Real.log (W R p))) l
        (𝓝 (VisitKL.rowKL G Q W R)) := by
  have hlog : ∀ R (p : G.Production R), 0 ≤ -Real.log (W R p) := fun R p =>
    neg_nonneg.mpr (Real.log_nonpos (hW.1 R p) (PoweredComponent.apply_le_one hW p))
  have hrow : ∀ R : V,
      ∑ p : G.Production R, (-Real.negMulLogHi (lo R p) (hi R p) - lo R p * Real.log (W R p)) ≤
        VisitKL.rowKL G Q W R ∧
      VisitKL.rowKL G Q W R ≤
        ∑ p : G.Production R, (-Real.negMulLogLo (lo R p) (hi R p) - hi R p * Real.log (W R p))
        := by
    intro R
    rw [rowKL_eq_sum_neg_negMulLog_sub hWpos R]
    refine ⟨Finset.sum_le_sum fun p _ => ?_, Finset.sum_le_sum fun p _ => ?_⟩
    · have h1 : Real.negMulLog (Q R p) ≤ Real.negMulLogHi (lo R p) (hi R p) :=
        Real.negMulLog_le_of_mem_Icc (h0 R p) (hb R p)
      have h2 := mul_le_mul_of_nonneg_right (hb R p).1 (hlog R p)
      linarith
    · have h1 := Real.negMulLogLo_le_negMulLog (h0 R p) (hb R p).1 (hb R p).2
      have h2 := mul_le_mul_of_nonneg_right (hb R p).2 (hlog R p)
      linarith
  refine ⟨hrow, fun z ϑ hz hϑ hcert => ?_, fun R => ?_⟩
  · obtain ⟨-, hsum, -, heq⟩ := LawVisitation.treeDivergence_eq_sum_visits_rowKL hQ hsub hWpos s
    rw [heq]
    exact ⟨hsum, sum_visits_mul_enclosure_of_row_bounds hQ hsub h0 (fun R p => (hb R p).1)
      (fun R p => (hb R p).2) s hz hϑ hcert hrow⟩
  · rw [rowKL_eq_sum_neg_negMulLog_sub hWpos R]
    have hn := fun p => Real.tendsto_negMulLogLo_negMulLogHi (ht R p).1 (ht R p).2
    exact ⟨tendsto_finsetSum _ fun p _ => ((hn p).2.neg).sub ((ht R p).1.mul_const _),
      tendsto_finsetSum _ fun p _ => ((hn p).1.neg).sub ((ht R p).2.mul_const _)⟩

/-! ### At a priced grammar -/

namespace PricedGrammar

/-- **Every statistic's mean under a bracket, rows at every bracket.** At a priced grammar and any
(signed) statistic `f`: per row `Σ_p (P̲ f⁺ − P̄ f⁻) ≤ ⟨f⟩_R ≤ Σ_p (P̄ f⁺ − P̲ f⁻)`; under a checked
vector the path statistic is integrable and its mean lies between the two ends built from `v̲_s`,
`v̄_s`; along closing brackets both row ends tend to `⟨f⟩_R`. Here `⟨f⟩_R` is the mean of `f` over
the row of `R`, a bracket pairs a subsolution with a supersolution of the charged operator at the
grammar's charge and shares, `P̲` and `P̄` are its lower and upper row bounds, `v̲_s` and `v̄_s`
their tree-law visitations, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`,
`M̄` the mean matrix of the upper rows. -/
theorem statMean_bracket_rows_total (P : G.PricedGrammar) (s : V)
    (f : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (P.rowLo Γlo Γhi R p * max (f R p) 0 -
          P.rowHi Γlo Γhi R p * max (-f R p) 0) ≤ G.pricedAvg P.output R (f R) ∧
      G.pricedAvg P.output R (f R) ≤ ∑ p : G.Production R, (P.rowHi Γlo Γhi R p * max (f R p) 0 -
          P.rowLo Γlo Γhi R p * max (-f R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Integrable (fun τ : G.Derivation s => τ.pathStat f) (P.derivationMeasure s) ∧
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => ∑ p : G.Production R, (P.rowLo Γlo Γhi R p * max (f R p) 0 -
            P.rowHi Γlo Γhi R p * max (-f R p) 0)) ≤ P.statMean f s ∧
      P.statMean f s ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (P.rowHi Γlo Γhi R p * max (f R p) 0 -
            P.rowLo Γlo Γhi R p * max (-f R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, (P.rowLo (Γl i) (Γh i) R p * max (f R p) 0 -
          P.rowHi (Γl i) (Γh i) R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg P.output R (f R))) ∧
      Tendsto (fun i => ∑ p : G.Production R, (P.rowHi (Γl i) (Γh i) R p * max (f R p) 0 -
          P.rowLo (Γl i) (Γh i) R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg P.output R (f R))) :=
  statMean_rows_total_of_row_bounds P.output_isProperLaw P.isSubcriticalLaw_output
    (P.bracket_lower_row_nonneg hlo hhi)
    (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi) s f
    (P.tendsto_bracket_rows Γl Γh hΓl hΓh hclose)

/-- **Entropy under a bracket, rows at every bracket.** At a priced grammar: per row
`Σ_p negMulLogLo(P̲, P̄) ≤ H_R ≤ Σ_p negMulLogHi(P̲, P̄)`; under a checked vector the entropy of the
law of derivations from `s` is a convergent sum lying between the two ends built from `v̲_s`,
`v̄_s`; along closing brackets both row ends tend to `H_R`. Here `H_R` is the entropy of the row of
`R`, a bracket pairs a subsolution with a supersolution of the charged operator at the grammar's
charge and shares, `P̲` and `P̄` are its lower and upper row bounds, `v̲_s` and `v̄_s` their
tree-law visitations, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the
mean matrix of the upper rows. -/
theorem derivationEntropy_bracket_rows_total (P : G.PricedGrammar) (s : V)
    (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, Real.negMulLogLo (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R p) ≤
        ∑ p : G.Production R, Real.negMulLog (P.output R p) ∧
      ∑ p : G.Production R, Real.negMulLog (P.output R p) ≤
        ∑ p : G.Production R, Real.negMulLogHi (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R p)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob P.output)) ∧
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => ∑ p : G.Production R, Real.negMulLogLo (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R
              p)) ≤
        G.derivationEntropy P.output s ∧
      G.derivationEntropy P.output s ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, Real.negMulLogHi (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R
              p)))
              ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          Real.negMulLogLo (P.rowLo (Γl i) (Γh i) R p) (P.rowHi (Γl i) (Γh i) R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (P.output R p))) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          Real.negMulLogHi (P.rowLo (Γl i) (Γh i) R p) (P.rowHi (Γl i) (Γh i) R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (P.output R p))) :=
  derivationEntropy_rows_total_of_row_bounds P.output_isProperLaw P.isSubcriticalLaw_output
    (P.bracket_lower_row_nonneg hlo hhi)
    (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi) s
    (P.tendsto_bracket_rows Γl Γh hΓl hΓh hclose)

/-- **The divergence to a priced law under a bracket, rows at every bracket**, the bracketed law
drawing. At a priced grammar and any priced law `Q`: per row `KL_R(P ‖ Q)` lies between
`Σ_p (−negMulLogHi(P̲, P̄) − P̲ ln Q)` and `Σ_p (−negMulLogLo(P̲, P̄) − P̄ ln Q)`; under a checked
vector `KL_s(P ‖ Q)` is a convergent sum lying between the two ends built from `v̲_s`, `v̄_s`; along
closing brackets both row ends tend to `KL_R(P ‖ Q)`. Here `KL_R` is the divergence between the rows
of `R`, a bracket pairs a subsolution with a supersolution of the charged operator at the grammar's
charge and shares, `P̲` and `P̄` are its lower and upper row bounds, `v̲_s` and `v̄_s` their
tree-law visitations, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the
mean matrix of the upper rows. -/
theorem treeDivergence_bracket_rows_total (P : G.PricedGrammar)
    (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (-Real.negMulLogHi (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R p) -
          P.rowLo Γlo Γhi R p * Real.log (Q R p)) ≤ VisitKL.rowKL G P.output Q R ∧
      VisitKL.rowKL G P.output Q R ≤
        ∑ p : G.Production R, (-Real.negMulLogLo (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi R p) -
          P.rowHi Γlo Γhi R p * Real.log (Q R p))) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s =>
        τ.prob P.output * (Real.log (τ.prob P.output) - Real.log (τ.prob Q))) ∧
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => ∑ p : G.Production R, (-Real.negMulLogHi (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi
              R p)
              -
            P.rowLo Γlo Γhi R p * Real.log (Q R p))) ≤
        VisitKL.treeDivergence G s P.output Q ∧
      VisitKL.treeDivergence G s P.output Q ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (-Real.negMulLogLo (P.rowLo Γlo Γhi R p) (P.rowHi Γlo Γhi
              R p)
              -
            P.rowHi Γlo Γhi R p * Real.log (Q R p)))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogHi (P.rowLo (Γl i) (Γh i) R p) (P.rowHi (Γl i) (Γh i) R p) -
            P.rowLo (Γl i) (Γh i) R p * Real.log (Q R p))) l
        (𝓝 (VisitKL.rowKL G P.output Q R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogLo (P.rowLo (Γl i) (Γh i) R p) (P.rowHi (Γl i) (Γh i) R p) -
            P.rowHi (Γl i) (Γh i) R p * Real.log (Q R p))) l
        (𝓝 (VisitKL.rowKL G P.output Q R)) :=
  treeDivergence_rows_total_of_row_bounds P.output_isProperLaw P.isSubcriticalLaw_output
    (P.bracket_lower_row_nonneg hlo hhi)
    (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi)
    (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s
    (P.tendsto_bracket_rows Γl Γh hΓl hΓh hclose)

/-- **The cross expected charges under a bracket, rows at every bracket.** At a priced grammar and
any real production function `B`: per row `Σ_p (P̲ B⁺ − P̄ B⁻) ≤ ⟨B⟩_R ≤ Σ_p (P̄ B⁺ − P̲ B⁻)`; under
a checked vector the expected `B`-charge from `s` lies between the two ends built from `v̲_s`,
`v̄_s`; along closing brackets both row ends tend to `⟨B⟩_R`. Here `⟨B⟩_R` is the mean of `B` over
the row of `R`, a bracket pairs a subsolution with a supersolution of the charged operator at the
grammar's charge and shares, `P̲` and `P̄` are its lower and upper row bounds, `v̲_s` and `v̄_s`
their tree-law visitations, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`,
`M̄` the mean matrix of the upper rows. -/
theorem expectedCharge_bracket_rows_total (P : G.PricedGrammar) (s : V)
    (B : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (P.rowLo Γlo Γhi R p * max (B R p) 0 -
          P.rowHi Γlo Γhi R p * max (-B R p) 0) ≤ G.pricedAvg P.output R (B R) ∧
      G.pricedAvg P.output R (B R) ≤ ∑ p : G.Production R, (P.rowHi Γlo Γhi R p * max (B R p) 0 -
          P.rowLo Γlo Γhi R p * max (-B R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => ∑ p : G.Production R, (P.rowLo Γlo Γhi R p * max (B R p) 0 -
            P.rowHi Γlo Γhi R p * max (-B R p) 0)) ≤ G.expectedCharge B P.output s ∧
      G.expectedCharge B P.output s ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (P.rowHi Γlo Γhi R p * max (B R p) 0 -
            P.rowLo Γlo Γhi R p * max (-B R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, (P.rowLo (Γl i) (Γh i) R p * max (B R p) 0 -
          P.rowHi (Γl i) (Γh i) R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg P.output R (B R))) ∧
      Tendsto (fun i => ∑ p : G.Production R, (P.rowHi (Γl i) (Γh i) R p * max (B R p) 0 -
          P.rowLo (Γl i) (Γh i) R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg P.output R (B R))) :=
  expectedCharge_rows_total_of_row_bounds P.output_isProperLaw P.isSubcriticalLaw_output
    (P.bracket_lower_row_nonneg hlo hhi)
    (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi) s B
    (P.tendsto_bracket_rows Γl Γh hΓl hΓh hclose)

/-- **The variance of a statistic under a bracket, rows at every bracket.** At a priced grammar,
with bounds `μ̲ ≤ φ^f ≤ μ̄` on the mean `φ^f` of a statistic `f` at every start: the conditional
means at `μ̲`, `μ̄` bound those at `φ^f`; the spread ends of every rule enclose the variance source;
under a checked vector the variance of the total from `s` lies between the two ends built from
`v̲_s`, `v̄_s`; along closing brackets with mean bounds tending to `φ^f`, both spread ends tend to
the source. Here a bracket pairs a subsolution with a supersolution of the charged operator at the
grammar's charge and shares, `v̲_s` and `v̄_s` are the tree-law visitations of its lower and upper
row bounds, and a checked vector is a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean
matrix of the upper rows. -/
theorem variance_bracket_rows_total (P : G.PricedGrammar) (s : V)
    (f : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (μlo μhi : V → ℝ) (hμ : ∀ S, μlo S ≤ P.statMean f S ∧ P.statMean f S ≤ μhi S)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) (ml mh : ι → V → ℝ)
    (hml : ∀ S, Tendsto (fun i => ml i S) l (𝓝 (P.statMean f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l (𝓝 (P.statMean f S))) :
    (∀ (R : V) (p : G.Production R), G.prodCharge f μlo p ≤ G.prodCharge f (P.statMean f) p ∧
      G.prodCharge f (P.statMean f) p ≤ G.prodCharge f μhi p) ∧
    (∀ R : V,
      Real.rowSpreadLo (P.rowLo Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (μlo R) (μhi R) ≤
        G.varSource P.output f (P.statMean f) R ∧
      G.varSource P.output f (P.statMean f) R ≤
        Real.rowSpreadHi (P.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => Real.rowSpreadLo (P.rowLo Γlo Γhi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ≤
        variance (fun τ : G.Derivation s => τ.pathStat f) (P.derivationMeasure s) ∧
      variance (fun τ : G.Derivation s => τ.pathStat f) (P.derivationMeasure s) ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => Real.rowSpreadHi (P.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowSpreadLo (P.rowLo (Γl i) (Γh i) R) (fun p => G.prodCharge f (ml i)
          p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource P.output f (P.statMean f) R)) ∧
      Tendsto (fun i => Real.rowSpreadHi (P.rowHi (Γl i) (Γh i) R) (fun p => G.prodCharge f (ml i)
          p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource P.output f (P.statMean f) R)) :=
  variance_rows_total_of_row_bounds P.output_isProperLaw P.isSubcriticalLaw_output
    (P.bracket_lower_row_nonneg hlo hhi)
    (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi) s f hμ
    (P.tendsto_bracket_rows Γl Γh hΓl hΓh hclose) hml hmh

/-- **The covariance of two statistics under a bracket, rows at every bracket**, at a priced
grammar: as `PricedGrammar.variance_bracket_rows_total`, with the co-spread ends, the covariance
source of `f`, `f′` and the covariance of their totals from `s`. Here a bracket pairs a subsolution
with a supersolution of the charged operator at the grammar's charge and shares, the means of `f`
and of `f′` are bounded at every start, the covariance of the totals is enclosed under a checked
vector (a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean matrix of the upper rows), and
the row ends close along brackets whose two ends come together with mean bounds tending to the means
of `f` and of `f′`. -/
theorem covariance_bracket_rows_total (P : G.PricedGrammar) (s : V)
    (f f' : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : G.IsSubsolution P.charge P.shares Γlo) (hhi : G.IsSupersolution P.charge P.shares Γhi)
    (μlo μhi μlo' μhi' : V → ℝ) (hμ : ∀ S, μlo S ≤ P.statMean f S ∧ P.statMean f S ≤ μhi S)
    (hμ' : ∀ S, μlo' S ≤ P.statMean f' S ∧ P.statMean f' S ≤ μhi' S)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, G.IsSubsolution P.charge P.shares (Γl i))
    (hΓh : ∀ i, G.IsSupersolution P.charge P.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) (ml mh ml' mh' : ι → V → ℝ)
    (hml : ∀ S, Tendsto (fun i => ml i S) l (𝓝 (P.statMean f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l (𝓝 (P.statMean f S)))
    (hml' : ∀ S, Tendsto (fun i => ml' i S) l (𝓝 (P.statMean f' S)))
    (hmh' : ∀ S, Tendsto (fun i => mh' i S) l (𝓝 (P.statMean f' S))) :
    (∀ (R : V) (p : G.Production R), G.prodCharge f μlo p ≤ G.prodCharge f (P.statMean f) p ∧
      G.prodCharge f (P.statMean f) p ≤ G.prodCharge f μhi p ∧
      G.prodCharge f' μlo' p ≤ G.prodCharge f' (P.statMean f') p ∧
      G.prodCharge f' (P.statMean f') p ≤ G.prodCharge f' μhi' p) ∧
    (∀ R : V,
      Real.rowCoSpreadLo (P.rowLo Γlo Γhi R) (P.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (fun p => G.prodCharge f' μlo' p)
          (fun p => G.prodCharge f' μhi' p) (μlo R) (μhi R) (μlo' R) (μhi' R) ≤
        G.covSource P.output f f' (P.statMean f) (P.statMean f') R ∧
      G.covSource P.output f f' (P.statMean f) (P.statMean f') R ≤
        Real.rowCoSpreadHi (P.rowLo Γlo Γhi R) (P.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (fun p => G.prodCharge f' μlo' p)
          (fun p => G.prodCharge f' μhi' p) (μlo R) (μhi R) (μlo' R) (μhi' R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (P.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi) s)
          (fun R => Real.rowCoSpreadLo (P.rowLo Γlo Γhi R) (P.rowHi Γlo Γhi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R)) ≤
        covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f') (P.derivationMeasure s) ∧
      covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f') (P.derivationMeasure s) ≤
        encloseHi (G.treeLawVisitation (P.rowLo Γlo Γhi) s) (G.treeLawVisitation (P.rowHi Γlo Γhi)
            s)
          (fun R => Real.rowCoSpreadHi (P.rowLo Γlo Γhi R) (P.rowHi Γlo Γhi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowCoSpreadLo (P.rowLo (Γl i) (Γh i) R) (P.rowHi (Γl i) (Γh i) R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource P.output f f' (P.statMean f) (P.statMean f') R)) ∧
      Tendsto (fun i => Real.rowCoSpreadHi (P.rowLo (Γl i) (Γh i) R) (P.rowHi (Γl i) (Γh i) R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource P.output f f' (P.statMean f) (P.statMean f') R)) :=
  covariance_rows_total_of_row_bounds P.output_isProperLaw P.isSubcriticalLaw_output
    (P.bracket_lower_row_nonneg hlo hhi)
    (P.rowLo_le_output_le_rowHi Γlo Γhi hlo hhi) s f f' hμ hμ'
    (P.tendsto_bracket_rows Γl Γh hΓl hΓh hclose) hml hmh hml' hmh'

end PricedGrammar

/-! ### At the drawn rows of a cut pricing -/

namespace CutPricing

/-- **Every statistic's mean under a bracket of the cut solve, rows at every bracket**: the
statement of `PricedGrammar.statMean_bracket_rows_total` at the drawn rows on `G` of a cut pricing,
the row bounds read at the cut triple and the visitation read on the full skeleton. Here `f` is any
(signed) statistic, a bracket of the cut solve pairs a subsolution with a supersolution of the cut
skeleton's charged operator at the cut pricing's charge and shares, the total is enclosed under a
checked vector (a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean matrix of the upper rows
on `G`), and the row ends close along brackets of the cut solve whose two ends come together. -/
theorem statMean_bracket_rows_total
    (cp : G.CutPricing) (s : V) (f : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (cp.rowLo Γlo Γhi R p * max (f R p) 0 -
          cp.rowHi Γlo Γhi R p * max (-f R p) 0) ≤ G.pricedAvg cp.drawnRows R (f R) ∧
      G.pricedAvg cp.drawnRows R (f R) ≤ ∑ p : G.Production R, (cp.rowHi Γlo Γhi R p * max (f R p) 0
          -
          cp.rowLo Γlo Γhi R p * max (-f R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Integrable (fun τ : G.Derivation s => τ.pathStat f)
        (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ∧
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => ∑ p : G.Production R, (cp.rowLo Γlo Γhi R p * max (f R p) 0 -
            cp.rowHi Γlo Γhi R p * max (-f R p) 0)) ≤
        G.statMean cp.drawnRows cp.output_isProperLaw f s ∧
      G.statMean cp.drawnRows cp.output_isProperLaw f s ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (cp.rowHi Γlo Γhi R p * max (f R p) 0 -
            cp.rowLo Γlo Γhi R p * max (-f R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, (cp.rowLo (Γl i) (Γh i) R p * max (f R p) 0 -
          cp.rowHi (Γl i) (Γh i) R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg cp.drawnRows R (f R))) ∧
      Tendsto (fun i => ∑ p : G.Production R, (cp.rowHi (Γl i) (Γh i) R p * max (f R p) 0 -
          cp.rowLo (Γl i) (Γh i) R p * max (-f R p) 0)) l
        (𝓝 (G.pricedAvg cp.drawnRows R (f R))) :=
  statMean_rows_total_of_row_bounds (G := G) (Q := cp.drawnRows)
    cp.output_isProperLaw cp.isSubcriticalLaw_drawnRows
    (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
    (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi) s f
    (PricedGrammar.tendsto_bracket_rows cp Γl Γh hΓl hΓh hclose)

/-- **Entropy under a bracket of the cut solve, rows at every bracket**: the statement of
`PricedGrammar.derivationEntropy_bracket_rows_total` at the drawn rows on `G` of a cut pricing, the
row bounds read at the cut triple and the visitation read on the full skeleton. Here a bracket of
the cut solve pairs a subsolution with a supersolution of the cut skeleton's charged operator at the
cut pricing's charge and shares, the total is enclosed under a checked vector (a `z > 0` with
`M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean matrix of the upper rows on `G`), and the row ends
close along brackets of the cut solve whose two ends come together. -/
theorem derivationEntropy_bracket_rows_total
    (cp : G.CutPricing) (s : V) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, Real.negMulLogLo (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi R p) ≤
        ∑ p : G.Production R, Real.negMulLog (cp.drawnRows R p) ∧
      ∑ p : G.Production R, Real.negMulLog (cp.drawnRows R p) ≤
        ∑ p : G.Production R, Real.negMulLogHi (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi R p)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob cp.drawnRows)) ∧
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => ∑ p : G.Production R, Real.negMulLogLo (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi
              R p))
              ≤
        G.derivationEntropy cp.drawnRows s ∧
      G.derivationEntropy cp.drawnRows s ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, Real.negMulLogHi (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi
              R
              p))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          Real.negMulLogLo (cp.rowLo (Γl i) (Γh i) R p) (cp.rowHi (Γl i) (Γh i) R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (cp.drawnRows R p))) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          Real.negMulLogHi (cp.rowLo (Γl i) (Γh i) R p) (cp.rowHi (Γl i) (Γh i) R p)) l
        (𝓝 (∑ p : G.Production R, Real.negMulLog (cp.drawnRows R p))) :=
  derivationEntropy_rows_total_of_row_bounds (G := G) (Q := cp.drawnRows)
    cp.output_isProperLaw cp.isSubcriticalLaw_drawnRows
    (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
    (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi) s
    (PricedGrammar.tendsto_bracket_rows cp Γl Γh hΓl hΓh hclose)

/-- **The divergence to a priced law under a bracket of the cut solve, rows at every bracket**: the
statement of `PricedGrammar.treeDivergence_bracket_rows_total` at the drawn rows on `G` of a cut
pricing, the row bounds read at the cut triple and the visitation read on the full skeleton. Here a
bracket of the cut solve pairs a subsolution with a supersolution of the cut skeleton's charged
operator at the cut pricing's charge and shares, the total is enclosed under a checked vector (a
`z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean matrix of the upper rows on `G`), and the
row ends close along brackets of the cut solve whose two ends come together. -/
theorem treeDivergence_bracket_rows_total
    (cp : G.CutPricing) (Q : G.ProdFun)
    (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (-Real.negMulLogHi (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi R p) -
          cp.rowLo Γlo Γhi R p * Real.log (Q R p)) ≤ VisitKL.rowKL G cp.drawnRows Q R ∧
      VisitKL.rowKL G cp.drawnRows Q R ≤
        ∑ p : G.Production R, (-Real.negMulLogLo (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo Γhi R p) -
          cp.rowHi Γlo Γhi R p * Real.log (Q R p))) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      Summable (fun τ : G.Derivation s =>
        τ.prob cp.drawnRows * (Real.log (τ.prob cp.drawnRows) - Real.log (τ.prob Q))) ∧
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => ∑ p : G.Production R, (-Real.negMulLogHi (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo
              Γhi R
              p) -
            cp.rowLo Γlo Γhi R p * Real.log (Q R p))) ≤
        VisitKL.treeDivergence G s cp.drawnRows Q ∧
      VisitKL.treeDivergence G s cp.drawnRows Q ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (-Real.negMulLogLo (cp.rowLo Γlo Γhi R p) (cp.rowHi Γlo
              Γhi R
              p) -
            cp.rowHi Γlo Γhi R p * Real.log (Q R p)))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogHi (cp.rowLo (Γl i) (Γh i) R p) (cp.rowHi (Γl i) (Γh i) R p) -
            cp.rowLo (Γl i) (Γh i) R p * Real.log (Q R p))) l
        (𝓝 (VisitKL.rowKL G cp.drawnRows Q R)) ∧
      Tendsto (fun i => ∑ p : G.Production R,
          (-Real.negMulLogLo (cp.rowLo (Γl i) (Γh i) R p) (cp.rowHi (Γl i) (Γh i) R p) -
            cp.rowHi (Γl i) (Γh i) R p * Real.log (Q R p))) l
        (𝓝 (VisitKL.rowKL G cp.drawnRows Q R)) :=
  treeDivergence_rows_total_of_row_bounds (G := G) (Q := cp.drawnRows)
    cp.output_isProperLaw cp.isSubcriticalLaw_drawnRows
    (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
    (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi)
    (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s
    (PricedGrammar.tendsto_bracket_rows cp Γl Γh hΓl hΓh hclose)

/-- **The cross expected charges under a bracket of the cut solve, rows at every bracket**: the
statement of `PricedGrammar.expectedCharge_bracket_rows_total` at the drawn rows on `G` of a cut
pricing, the row bounds read at the cut triple and the visitation read on the full skeleton. Here
`B` is any real function on the productions, a bracket of the cut solve pairs a subsolution with a
supersolution of the cut skeleton's charged operator at the cut pricing's charge and shares, the
total is enclosed under a checked vector (a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the
mean matrix of the upper rows on `G`), and the row ends close along brackets of the cut solve whose
two ends come together. -/
theorem expectedCharge_bracket_rows_total
    (cp : G.CutPricing) (s : V) (B : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) :
    (∀ R : V,
      ∑ p : G.Production R, (cp.rowLo Γlo Γhi R p * max (B R p) 0 -
          cp.rowHi Γlo Γhi R p * max (-B R p) 0) ≤ G.pricedAvg cp.drawnRows R (B R) ∧
      G.pricedAvg cp.drawnRows R (B R) ≤ ∑ p : G.Production R, (cp.rowHi Γlo Γhi R p * max (B R p) 0
          -
          cp.rowLo Γlo Γhi R p * max (-B R p) 0)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => ∑ p : G.Production R, (cp.rowLo Γlo Γhi R p * max (B R p) 0 -
            cp.rowHi Γlo Γhi R p * max (-B R p) 0)) ≤ G.expectedCharge B cp.drawnRows s ∧
      G.expectedCharge B cp.drawnRows s ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => ∑ p : G.Production R, (cp.rowHi Γlo Γhi R p * max (B R p) 0 -
            cp.rowLo Γlo Γhi R p * max (-B R p) 0))) ∧
    ∀ R : V,
      Tendsto (fun i => ∑ p : G.Production R, (cp.rowLo (Γl i) (Γh i) R p * max (B R p) 0 -
          cp.rowHi (Γl i) (Γh i) R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg cp.drawnRows R (B R))) ∧
      Tendsto (fun i => ∑ p : G.Production R, (cp.rowHi (Γl i) (Γh i) R p * max (B R p) 0 -
          cp.rowLo (Γl i) (Γh i) R p * max (-B R p) 0)) l
        (𝓝 (G.pricedAvg cp.drawnRows R (B R))) :=
  expectedCharge_rows_total_of_row_bounds (G := G) (Q := cp.drawnRows)
    cp.output_isProperLaw cp.isSubcriticalLaw_drawnRows
    (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
    (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi) s B
    (PricedGrammar.tendsto_bracket_rows cp Γl Γh hΓl hΓh hclose)

/-- **The variance of a statistic under a bracket of the cut solve, rows at every bracket**: the
statement of `PricedGrammar.variance_bracket_rows_total` at the drawn rows on `G` of a cut pricing,
the row bounds read at the cut triple and the visitation read on the full skeleton. Here a bracket
of the cut solve pairs a subsolution with a supersolution of the cut skeleton's charged operator at
the cut pricing's charge and shares, the mean of the statistic is bounded at every start, the total
is enclosed under a checked vector (a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`, `M̄` the mean
matrix of the upper rows on `G`), and the row ends close along brackets of the cut solve whose two
ends come together with mean bounds tending to the mean. -/
theorem variance_bracket_rows_total
    (cp : G.CutPricing) (s : V) (f : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    (μlo μhi : V → ℝ)
    (hμ : ∀ S, μlo S ≤ G.statMean cp.drawnRows cp.output_isProperLaw f S ∧
      G.statMean cp.drawnRows cp.output_isProperLaw f S ≤ μhi S)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) (ml mh : ι → V → ℝ)
    (hml : ∀ S, Tendsto (fun i => ml i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f S))) :
    (∀ (R : V) (p : G.Production R),
      G.prodCharge f μlo p ≤ G.prodCharge f (G.statMean cp.drawnRows cp.output_isProperLaw f) p ∧
      G.prodCharge f (G.statMean cp.drawnRows cp.output_isProperLaw f) p ≤ G.prodCharge f μhi p) ∧
    (∀ R : V,
      Real.rowSpreadLo (cp.rowLo Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (μlo R) (μhi R) ≤
        G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R ∧
      G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R ≤
        Real.rowSpreadHi (cp.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => Real.rowSpreadLo (cp.rowLo Γlo Γhi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R)) ≤
        variance (fun τ : G.Derivation s => τ.pathStat f)
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ∧
      variance (fun τ : G.Derivation s => τ.pathStat f)
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => Real.rowSpreadHi (cp.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
            (fun p => G.prodCharge f μhi p) (μlo R) (μhi R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowSpreadLo (cp.rowLo (Γl i) (Γh i) R) (fun p => G.prodCharge f (ml i)
          p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R)) ∧
      Tendsto (fun i => Real.rowSpreadHi (cp.rowHi (Γl i) (Γh i) R) (fun p => G.prodCharge f (ml i)
          p)
          (fun p => G.prodCharge f (mh i) p) (ml i R) (mh i R)) l
        (𝓝 (G.varSource cp.drawnRows f (G.statMean cp.drawnRows cp.output_isProperLaw f) R)) :=
  variance_rows_total_of_row_bounds (G := G) (Q := cp.drawnRows)
    cp.output_isProperLaw cp.isSubcriticalLaw_drawnRows
    (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
    (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi) s f hμ
    (PricedGrammar.tendsto_bracket_rows cp Γl Γh hΓl hΓh hclose) hml hmh

/-- **The covariance of two statistics under a bracket of the cut solve, rows at every bracket**:
the statement of `PricedGrammar.covariance_bracket_rows_total` at the drawn rows on `G` of a cut
pricing, the row bounds read at the cut triple and the visitation read on the full skeleton. Here a
bracket of the cut solve pairs a subsolution with a supersolution of the cut skeleton's charged
operator at the cut pricing's charge and shares, the means of both statistics are bounded at every
start, the total is enclosed under a checked vector (a `z > 0` with `M̄ z ≤ ϑ z` for some `ϑ < 1`,
`M̄` the mean matrix of the upper rows on `G`), and the row ends close along brackets of the cut
solve whose two ends come together with mean bounds tending to the two means. -/
theorem covariance_bracket_rows_total
    (cp : G.CutPricing) (s : V) (f f' : G.ProdFun) (Γlo Γhi : V → ℝ)
    (hlo : (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares Γlo)
    (hhi : (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares Γhi)
    (μlo μhi μlo' μhi' : V → ℝ)
    (hμ : ∀ S, μlo S ≤ G.statMean cp.drawnRows cp.output_isProperLaw f S ∧
      G.statMean cp.drawnRows cp.output_isProperLaw f S ≤ μhi S)
    (hμ' : ∀ S, μlo' S ≤ G.statMean cp.drawnRows cp.output_isProperLaw f' S ∧
      G.statMean cp.drawnRows cp.output_isProperLaw f' S ≤ μhi' S)
    {ι : Type*} (l : Filter ι) (Γl Γh : ι → V → ℝ)
    (hΓl : ∀ i, (Condensation.cutGraph G).IsSubsolution cp.charge cp.shares (Γl i))
    (hΓh : ∀ i, (Condensation.cutGraph G).IsSupersolution cp.charge cp.shares (Γh i))
    (hclose : Tendsto (fun i => Γh i - Γl i) l (𝓝 0)) (ml mh ml' mh' : ι → V → ℝ)
    (hml : ∀ S, Tendsto (fun i => ml i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f S)))
    (hmh : ∀ S, Tendsto (fun i => mh i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f S)))
    (hml' : ∀ S, Tendsto (fun i => ml' i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f' S)))
    (hmh' : ∀ S, Tendsto (fun i => mh' i S) l
      (𝓝 (G.statMean cp.drawnRows cp.output_isProperLaw f' S))) :
    (∀ (R : V) (p : G.Production R),
      G.prodCharge f μlo p ≤ G.prodCharge f (G.statMean cp.drawnRows cp.output_isProperLaw f) p ∧
      G.prodCharge f (G.statMean cp.drawnRows cp.output_isProperLaw f) p ≤ G.prodCharge f μhi p ∧
      G.prodCharge f' μlo' p ≤ G.prodCharge f' (G.statMean cp.drawnRows cp.output_isProperLaw f') p
          ∧
      G.prodCharge f' (G.statMean cp.drawnRows cp.output_isProperLaw f') p ≤
        G.prodCharge f' μhi' p) ∧
    (∀ R : V,
      Real.rowCoSpreadLo (cp.rowLo Γlo Γhi R) (cp.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (fun p => G.prodCharge f' μlo' p)
          (fun p => G.prodCharge f' μhi' p) (μlo R) (μhi R) (μlo' R) (μhi' R) ≤
        G.covSource cp.drawnRows f f' (G.statMean cp.drawnRows cp.output_isProperLaw f)
          (G.statMean cp.drawnRows cp.output_isProperLaw f') R ∧
      G.covSource cp.drawnRows f f' (G.statMean cp.drawnRows cp.output_isProperLaw f)
          (G.statMean cp.drawnRows cp.output_isProperLaw f') R ≤
        Real.rowCoSpreadHi (cp.rowLo Γlo Γhi R) (cp.rowHi Γlo Γhi R) (fun p => G.prodCharge f μlo p)
          (fun p => G.prodCharge f μhi p) (fun p => G.prodCharge f' μlo' p)
          (fun p => G.prodCharge f' μhi' p) (μlo R) (μhi R) (μlo' R) (μhi' R)) ∧
    (∀ (z : V → ℝ) (ϑ : ℝ), (∀ R, 0 < z R) → ϑ < 1 →
      (∀ R, (G.meanMatrix (cp.rowHi Γlo Γhi) *ᵥ z) R ≤ ϑ * z R) →
      encloseLo (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
          s)
          (fun R => Real.rowCoSpreadLo (cp.rowLo Γlo Γhi R) (cp.rowHi Γlo Γhi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R)) ≤
        covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f')
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ∧
      covariance (fun τ : G.Derivation s => τ.pathStat f)
          (fun τ : G.Derivation s => τ.pathStat f')
          (G.derivationMeasure cp.drawnRows cp.output_isProperLaw s) ≤
        encloseHi (G.treeLawVisitation (cp.rowLo Γlo Γhi) s) (G.treeLawVisitation (cp.rowHi Γlo Γhi)
            s)
          (fun R => Real.rowCoSpreadHi (cp.rowLo Γlo Γhi R) (cp.rowHi Γlo Γhi R)
            (fun p => G.prodCharge f μlo p) (fun p => G.prodCharge f μhi p)
            (fun p => G.prodCharge f' μlo' p) (fun p => G.prodCharge f' μhi' p)
            (μlo R) (μhi R) (μlo' R) (μhi' R))) ∧
    ∀ R : V,
      Tendsto (fun i => Real.rowCoSpreadLo (cp.rowLo (Γl i) (Γh i) R) (cp.rowHi (Γl i) (Γh i) R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource cp.drawnRows f f' (G.statMean cp.drawnRows cp.output_isProperLaw f)
          (G.statMean cp.drawnRows cp.output_isProperLaw f') R)) ∧
      Tendsto (fun i => Real.rowCoSpreadHi (cp.rowLo (Γl i) (Γh i) R) (cp.rowHi (Γl i) (Γh i) R)
          (fun p => G.prodCharge f (ml i) p) (fun p => G.prodCharge f (mh i) p)
          (fun p => G.prodCharge f' (ml' i) p) (fun p => G.prodCharge f' (mh' i) p)
          (ml i R) (mh i R) (ml' i R) (mh' i R)) l
        (𝓝 (G.covSource cp.drawnRows f f' (G.statMean cp.drawnRows cp.output_isProperLaw f)
          (G.statMean cp.drawnRows cp.output_isProperLaw f') R)) :=
  covariance_rows_total_of_row_bounds (G := G) (Q := cp.drawnRows)
    cp.output_isProperLaw cp.isSubcriticalLaw_drawnRows
    (PricedGrammar.bracket_lower_row_nonneg cp hlo hhi)
    (PricedGrammar.rowLo_le_output_le_rowHi cp Γlo Γhi hlo hhi) s f f' hμ hμ'
    (PricedGrammar.tendsto_bracket_rows cp Γl Γh hΓl hΓh hclose) hml hmh hml' hmh'

end CutPricing

end Skeleton

end PricedGrammars
