/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.BranchingProcess.Corpus
public import PricedGrammars.DerivationLaw.BranchingProcess.Fringe
public import PricedGrammars.DerivationLaw.BranchingProcess.ResidualRefit
public import PricedGrammars.Estimation.ShareScore
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.CutDrawnPiece
import PricedGrammars.DerivationLaw.BranchingProcess.TiltSupersolution
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The strong law for corpora drawn from a law on derivations

For independent derivations drawn from the derivation law of a proper, subcritical assignment `Q` on
a grammar, the statistics a corpus is read through (production counts, accumulated subtree
charge, accumulated piece charge) obey the strong law of large numbers, and their means are
identified at the general charge: the expected production count is the expected number of visits to
its rule times `Q(p|R)`, and the expected subtree charge at a rule is the expected number of visits
times the expected charge `Γ̄^γ_Q` of the law (on the cut skeleton, the law's expected
charge on the cut skeleton). At the drawn rows of a share vector of an admissible
grammar this gives, on either arm, the almost-sure convergence of the count ratios to the drawn
rows.

## Main results

* `Skeleton.expect_derivProductionCount_ne_top`, `Skeleton.expect_derivVisits_ne_top`,
  `Skeleton.expect_derivVisits_ne_zero` — under a proper subcritical assignment the expected counts
  are finite, and the expected number of visits is positive at every rule reachable from the start
  when the assignment is also strictly positive.
* `Skeleton.expect_derivProductionCount_eq` — `𝔼[cnt(p)] = 𝔼[visits(R)]·Q(p|R)`.
* `Skeleton.expect_derivFringeTotal_accumulatedCharge`,
  `Skeleton.expect_derivFringeTotal_pieceAccumulatedCharge` — the fringe identity with the
  accumulated charge, on the grammar and on its cut skeleton.
* `Skeleton.Corpus.ofSeq_count`, `Corpus.ofSeq_subtreeCharge`,
  `Corpus.ofSeq_pieceSubtreeCharge` — the corpus of the first `n` draws, as sums over `range n`.
* `Skeleton.ae_tendsto_ofSeq_stats` — the strong law for the three corpus statistics.
* `Skeleton.ae_tendsto_countRatio` — the count ratios converge to the drawn rows.

## Modeling decisions

* **Expectations are derivation-law expectations.** The derivation law of `Q` is the derivation law
  of its offspring law (the bridge), so the fringe and moment identities of derivation laws
  apply; the law's expected charge `Γ̄^γ_Q` enters as the mean accumulated charge of a
  derivation.
* **The piece charge is read through the piece map**, whose image law is the derivation law of the
  cut skeleton at the same rows.

## Scope

* The strong law here is for unweighted corpora and uses first moments only.
* The charge is required positive (it is, on an admissible grammar); only its nonnegativity is used
  in the expectation identities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

section Expectations

variable {Q : G.ProdFun}

/-- **A proper assignment whose tree law `lawOf` is subcritical is a subcritical law.** -/
theorem isSubcriticalLaw_of_isSubcritical_lawOf (hQ : G.IsProperLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q)) : G.IsSubcriticalLaw Q :=
  ScoreRay.spectralRadius_lt_one_of_isSubcritical_lawOf hQ.1 hQ.2 hL

/-- **The expected production count is finite** under a proper subcritical assignment. -/
theorem expect_derivProductionCount_ne_top (hQ : G.IsProperLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q)) (s : V) {R : V} (p : G.Production R) :
    PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s)
      (fun w => derivProductionCount G p w) ≠ ⊤ := by
  have hsub : G.IsSubcriticalLaw Q := isSubcriticalLaw_of_isSubcritical_lawOf hQ hL
  classical
  have hr : productionIndicator G p = chargeStat
      (fun T q => if (⟨T, q⟩ : Σ U : V, G.Production U) = ⟨R, p⟩ then (1 : ℝ) else 0) := by
    funext T q
    simp only [productionIndicator, chargeStat]
    split_ifs <;> simp
  have h := firstMoment_chargeStat_ne_top hQ hsub
    (fun T q => if (⟨T, q⟩ : Σ U : V, G.Production U) = ⟨R, p⟩ then (1 : ℝ) else 0) s
  rw [← hr, SizeMoment.rowsLaw_eq_lawOf Q hQ, ← AccumulatedRewardMoments.expect_derivAccum (hsub
      := hL)] at h
  simpa only [AccumulatedRewardMoments.derivProductionCount_eq_derivAccum] using h

/-- **The expected production count** under a proper assignment `Q`: the expected number of visits
to the rule times the assignment's value, `𝔼[cnt(p)] = 𝔼[visits(R)]·Q(p|R)`. Here `Q` is
subcritical. -/
theorem expect_derivProductionCount_eq (hQ : G.IsProperLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q)) (s : V) {R : V} (p : G.Production R) :
    PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s) (fun w => derivProductionCount G p w) =
      PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s) (fun w => derivVisits G w R) *
        ENNReal.ofReal (Q R p) := by
  rw [expect_derivProductionCount, TiltSupersolution.productionLaw_lawOf hQ.1 fun R => hQ.2 R]

/-- **The expected number of visits is finite** under a proper subcritical assignment of a
grammar. -/
theorem expect_derivVisits_ne_top (hQ : G.IsProperLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q)) (s S : V) :
    PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s) (fun w => derivVisits G w S) ≠ ⊤ := by
  obtain ⟨q, hq⟩ : ∃ q : G.Production S, 0 < Q S q := by
    by_contra h
    push Not at h
    have h1 := hQ.2 S
    have h0 : ∑ q : G.Production S, Q S q ≤ 0 := Finset.sum_nonpos fun q _ => h q
    linarith
  have h := expect_derivProductionCount_ne_top hQ hL s q
  rw [expect_derivProductionCount_eq hQ hL s q] at h
  intro htop
  rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hq).ne'] at h
  exact h rfl

/-- **The expected number of visits is positive** at every rule reachable from the start, under a
strictly positive proper assignment. Here `Q` is subcritical. -/
theorem expect_derivVisits_ne_zero (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q)) {s S : V} (hS : G.Reach s S) :
    PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s) (fun w => derivVisits G w S) ≠ 0 := by
  refine expect_derivVisits_ne_zero_of_reaches _ hL ?_
  induction hS with
  | refl => exact Reaches.refl s
  | step _ q _ hm ih =>
    exact Reaches.step ih q
      (TiltSupersolution.productionLaw_lawOf_ne_zero hpos hQ.2 _ q) hm

/-- **The expected subtree charge**: the expected fringe total of the accumulated charge at a rule
is the expected number of visits times the law's expected charge, `𝔼[T(S)] =
𝔼[visits(S)]·Γ̄^γ_Q(S)`. Here `Q` is proper and subcritical and `γ` is nonnegative. -/
theorem expect_derivFringeTotal_accumulatedCharge (hQ : G.IsProperLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q))
    {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (s S : V) :
    PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s)
        (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) =
      PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s) (fun w => derivVisits G w S) *
        ENNReal.ofReal (G.expectedCharge γ Q S) := by
  have hsub : G.IsSubcriticalLaw Q := isSubcriticalLaw_of_isSubcritical_lawOf hQ hL
  rw [expect_derivFringeTotal, expect_derivVisits,
      ← G.lintegral_accumulatedCharge_eq_expectedCharge hγ hQ
    hsub S, G.derivationMeasure_eq_toMeasure_derivPMF hQ hsub S, PMF.lintegral_toMeasure]

/-- **The expected piece charge**: the expected fringe total of the accumulated piece charge at a
rule is the expected number of visits times the law's expected charge on the cut skeleton. Here `Q`
is proper and subcritical and `γ` is nonnegative. -/
theorem expect_derivFringeTotal_pieceAccumulatedCharge (hQ : G.IsProperLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q))
    {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (s S : V) :
    PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s)
        (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) =
      PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s) (fun w => derivVisits G w S) *
        ENNReal.ofReal ((Condensation.cutGraph G).expectedCharge γ Q S) := by
  have hsub : G.IsSubcriticalLaw Q := isSubcriticalLaw_of_isSubcritical_lawOf hQ hL
  have hQc : (Condensation.cutGraph G).IsProperLaw Q := hQ
  have hsubc : (Condensation.cutGraph G).IsSubcriticalLaw Q :=
    (G.isSubcriticalLaw_cutGraph_iff hQ.1).mpr hsub
  rw [expect_derivFringeTotal, expect_derivVisits]
  congr 1
  rw [← (Condensation.cutGraph G).lintegral_accumulatedCharge_eq_expectedCharge hγ hQc hsubc S,
    ← CutDrawnPiece.map_piece_derivationMeasure G hQ hQc hsub hsubc S,
    lintegral_map Measurable.of_discrete Measurable.of_discrete,
    G.derivationMeasure_eq_toMeasure_derivPMF hQ hsub S, PMF.lintegral_toMeasure]
  rfl

end Expectations

section CorpusSums

variable {s : V}

/-- The production counts of the corpus of the first `n` draws, as a sum over `range n`. -/
theorem Corpus.ofSeq_count (τ : ℕ → G.Derivation s) (wt : ℕ → ℝ) (hwt : ∀ i, 0 < wt i)
    (n : ℕ) (R : V) (p : G.Production R) :
    (Corpus.ofSeq τ wt hwt n).count R p =
      ∑ i ∈ Finset.range n, wt i * (derivProductionCount G p (τ i)).toReal := by
  rw [Corpus.count_apply]
  exact Fin.sum_univ_eq_sum_range (fun i => wt i * (derivProductionCount G p (τ i)).toReal) n

/-- The subtree charge of the corpus of the first `n` draws, as a sum over `range n`. -/
theorem Corpus.ofSeq_subtreeCharge (τ : ℕ → G.Derivation s) (wt : ℕ → ℝ)
    (hwt : ∀ i, 0 < wt i) (n : ℕ) (γ : G.ProdFun) (S : V) :
    (Corpus.ofSeq τ wt hwt n).subtreeCharge γ S =
      ∑ i ∈ Finset.range n, wt i * (derivFringeTotal (G.accumulatedCharge γ) S (τ i)).toReal := by
  rw [Corpus.subtreeCharge_apply]
  exact Fin.sum_univ_eq_sum_range
    (fun i => wt i * (derivFringeTotal (G.accumulatedCharge γ) S (τ i)).toReal) n

/-- The piece charge of the corpus of the first `n` draws, as a sum over `range n`. -/
theorem Corpus.ofSeq_pieceSubtreeCharge (τ : ℕ → G.Derivation s) (wt : ℕ → ℝ)
    (hwt : ∀ i, 0 < wt i) (n : ℕ) (γ : G.ProdFun) (S : V) :
    (Corpus.ofSeq τ wt hwt n).pieceSubtreeCharge γ S =
      ∑ i ∈ Finset.range n,
        wt i * (derivFringeTotal (G.pieceAccumulatedCharge γ) S (τ i)).toReal := by
  rw [Corpus.pieceSubtreeCharge_apply]
  exact Fin.sum_univ_eq_sum_range
    (fun i => wt i * (derivFringeTotal (G.pieceAccumulatedCharge γ) S (τ i)).toReal) n

end CorpusSums

section StrongLaw

variable {Q : G.ProdFun} {s : V}

/-- **The strong law for the statistics of an unweighted corpus.** For independent draws from the
derivation law of a proper subcritical assignment `Q` on a grammar, at a charge, almost surely: the
production counts, the subtree charge and the piece charge of the corpus of the first `n` draws,
divided by `n`, converge to `𝔼[visits(R)]·Q(p|R)`, `𝔼[visits(S)]·Γ̄^γ_Q(S)` and
`𝔼[visits(S)]·Γ̄^{γ,cut}_Q(S)`. Here `γ` is a positive charge. -/
theorem ae_tendsto_ofSeq_stats (hQ : G.IsProperLaw Q)
    (hL : IsSubcritical (ResidualLedger.lawOf G Q))
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (τ : ℕ → Ω → G.Derivation s)
    (hlaw : ∀ i, HasLaw (τ i) (derivPMF (ResidualLedger.lawOf G Q) hL s).toMeasure P)
    (hindep : iIndepFun τ P) :
    ∀ᵐ ω ∂P,
      (∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count R p / n)
        atTop (𝓝 ((PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s)
          (fun w => derivVisits G w R)).toReal * Q R p))) ∧
      (∀ S, Tendsto (fun n : ℕ =>
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).subtreeCharge γ S / n)
        atTop (𝓝 ((PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s)
          (fun w => derivVisits G w S)).toReal * G.expectedCharge γ Q S))) ∧
      (∀ S, Tendsto (fun n : ℕ =>
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pieceSubtreeCharge
            γ S / n)
        atTop (𝓝 ((PMF.expect (derivPMF (ResidualLedger.lawOf G Q) hL s)
          (fun w =>
              derivVisits G w S)).toReal * (Condensation.cutGraph G).expectedCharge γ Q S)))
                  := by
  set μ := derivPMF (ResidualLedger.lawOf G Q) hL s with hμ
  have hcnt : ∀ R (p : G.Production R), ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count R p / n)
      atTop (𝓝 ((PMF.expect μ (fun w => derivVisits G w R)).toReal * Q R p)) := by
    intro R p
    filter_upwards [tendsto_derivStat_ae μ τ hlaw hindep (fun w => derivProductionCount G p w)
      (expect_derivProductionCount_ne_top hQ hL s p)] with ω hω
    rw [expect_derivProductionCount_eq hQ hL s p, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hQ.1 R p)] at hω
    simpa only [Corpus.ofSeq_count, one_mul] using hω
  have hsubt : ∀ S, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).subtreeCharge γ S / n)
      atTop (𝓝 ((PMF.expect μ (fun w =>
          derivVisits G w S)).toReal * G.expectedCharge γ Q S)) := by
    intro S
    have hE := expect_derivFringeTotal_accumulatedCharge hQ hL (fun R p => (hγ R p).le) s S
    have hfin : PMF.expect μ (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) ≠ ⊤ := by
      rw [hE]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL s S) ENNReal.ofReal_ne_top
    filter_upwards [tendsto_derivStat_ae μ τ hlaw hindep
      (fun w => derivFringeTotal (G.accumulatedCharge γ) S w) hfin] with ω hω
    rw [hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (ChargedChartBijection.expectedCharge_nonneg hγ hQ.1 S)] at hω
    simpa only [Corpus.ofSeq_subtreeCharge, one_mul] using hω
  have hpiece : ∀ S, ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).pieceSubtreeCharge γ S /
        n) atTop (𝓝 ((PMF.expect μ (fun w => derivVisits G w S)).toReal *
          (Condensation.cutGraph G).expectedCharge γ Q S)) := by
    intro S
    have hE := expect_derivFringeTotal_pieceAccumulatedCharge hQ hL
      (fun R p => (hγ R p).le) s S
    have hfin : PMF.expect μ (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) ≠ ⊤ := by
      rw [hE]
      exact ENNReal.mul_ne_top (expect_derivVisits_ne_top hQ hL s S) ENNReal.ofReal_ne_top
    filter_upwards [tendsto_derivStat_ae μ τ hlaw hindep
      (fun w => derivFringeTotal (G.pieceAccumulatedCharge γ) S w) hfin] with ω hω
    rw [hE, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (ChargedChartBijection.expectedCharge_nonneg (G :=
          Condensation.cutGraph G) hγ hQ.1 S)] at hω
    simpa only [Corpus.ofSeq_pieceSubtreeCharge, one_mul] using hω
  have h1 : ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count R p / n)
      atTop (𝓝 ((PMF.expect μ (fun w => derivVisits G w R)).toReal * Q R p)) := by
    rw [ae_all_iff]
    exact fun R => ae_all_iff.mpr (hcnt R)
  filter_upwards [h1, ae_all_iff.mpr hsubt, ae_all_iff.mpr hpiece] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **The count ratios converge to the drawn rows.** For a data sample from the law at a share
vector `m_true` of an admissible grammar, on either arm, almost surely the count ratios
`cnt_n(p)/cnt_n(R)` of the unweighted corpora of the first `n` draws converge to the drawn rows
`drawnChart cut γ m_true (p|R)` at every production. -/
theorem ae_tendsto_countRatio {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∀ᵐ ω ∂P, ∀ R (p : G.Production R), Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).count R p /
          (Corpus.ofSeq (fun i => τ i ω) (fun _ => 1) (fun _ => one_pos) n).ruleCount R)
      atTop (𝓝 (G.drawnChart cut γ mstar R p)) := by
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hmstar
  have hL := isSubcritical_lawOf_drawnChart hadm cut hmstar
  obtain ⟨hlaw, hind⟩ := IsDataSample.hasLaw_derivPMF hadm cut hmstar hdata
  filter_upwards [ae_tendsto_ofSeq_stats hQ hL hadm.charge_pos τ hlaw hind]
    with ω ⟨hc, _, _⟩
  intro R p
  have hv : 0 < (PMF.expect (derivPMF (ResidualLedger.lawOf G (G.drawnChart cut γ mstar)) hL s)
      (fun w => derivVisits G w R)).toReal := ENNReal.toReal_pos
    (expect_derivVisits_ne_zero hQ hpos hL (hadm.preconditioned R))
    (expect_derivVisits_ne_top hQ hL s R)
  have hmass := tendsto_finsetSum Finset.univ fun q (_ : q ∈ Finset.univ) => hc R q
  rw [← Finset.mul_sum, hQ.2 R, mul_one] at hmass
  have h := (hc R p).div hmass hv.ne'
  rw [mul_div_cancel_left₀ _ hv.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Pi.div_apply, Corpus.ruleCount_apply]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ this]

end StrongLaw

end Skeleton

end PricedGrammars
