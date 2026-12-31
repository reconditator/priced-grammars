/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Estimation.ProductionBodies
public import PricedGrammars.Pricing.GatedShare
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.CondLintegral
import PricedGrammars.DerivationLaw.Enumeration.DerivationCount
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredFlowInstances
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.ShareEMWitnesses
import PricedGrammars.Pricing.ClosedFacePricing

/-!
# Expectation-maximisation in shares: the fit never falls across a round, and its reading on token
  strings

At an admissible grammar, on either arm, with base shares a share vector and observation data with
normalised provenance weights `ω_i`: across one EM step from a fed share vector the observed
likelihood `Π_i P_m(O_i)^{ω_i}` does not decrease; it is at most one; along the iterates from a fed
start it is nondecreasing and converges.

Rounds of expectation-maximisation in shares read observation data: weighted sets of complete
derivations. A token word gives such a set through a body assignment: its string observation,
the derivations from the start rule whose ordered yield is the word. String observations are
observation data exactly for the words in the language, and on such data every result proved for
general data holds, with the observed fit read as the string fit `Π_i P_m(w_i)^{α_i}`.

## Main results

### The fit across a round

* `Skeleton.sum_mul_log_sub_nonneg` — the Gibbs inequality for count ratios:
  `Σ_p N(p)·(log Q'(p) − log Q(p)) ≥ 0` when the counts `N` are nonnegative, `Q` is proper and
  positive where `N > 0` and `Q'` is the count ratio on the counted rules.
* `Skeleton.lintegral_prob_div_cond_le` — for the laws `P`, `P'` of proper subcritical rows, the
  likelihood ratio `P'(τ)/P(τ)` integrates under `P(· | O)` to at most `P'(O)/P(O)`.
* `Skeleton.pos_of_expectedCountsUnder_pos` — at nonnegative rows `Q` and a measure charging only
  derivations of positive probability, a production with positive expected uses has `Q` positive.
* `Skeleton.pos_of_expectedCountsUnder_posteriorMix_pos` — for proper subcritical `Q`, a
  production with positive posterior expected count has positive row value.
* `Skeleton.derivationMeasure_obs_pos_of_pos` — for proper subcritical `Q`, `Q'`, every observation
  of positive mass under the law of `Q`, and `Q'` positive wherever the posterior expected counts
  `N` of that law are: every observation has positive mass under the law of `Q'`.
* `Skeleton.sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos` — the quantitative ascent
  toward ANY candidate: under the same hypotheses,
  `Σ_p N(p)·(ln Q'(p) − ln Q(p)) ≤ ln L(P') − ln L(P)`, by Jensen's inequality on each
  observation.
* `Skeleton.observationLikelihood_le_of_countRatio` — for proper subcritical rows `Q`, `Q'`
  with `Q'` the count ratios of the posterior expected counts of the law of `Q`, every observation
  having positive mass: the observed likelihood under `Q'` is at least that under `Q`.
* `Skeleton.arm_emLikelihood_eq_observationLikelihood` — the fit on either arm is the
  observed likelihood of the law of the rows of the re-priced output.
* `Skeleton.observationLikelihood_round_le` — at an admissible grammar with base shares a share
  vector, one round on the priced skeleton from a gated closed share vector giving every observation
  positive mass never lowers the fit, and the fit there is at most one.
* `Skeleton.arm_emLikelihood_le_emStep`, `Skeleton.arm_emLikelihood_le_one`,
  `Skeleton.monotone_arm_emLikelihood_emIterate`,
  `Skeleton.exists_tendsto_arm_emLikelihood_emIterate` — the same read on the EM step and
  its iterates on either arm, with monotonicity and convergence of the fit along the iterates.

### String observations

* `Skeleton.BodyAssignment.stringProb_eq_derivationMeasure_chart` — where the chart is
  a proper law, the probability of a word `P_m(w)` is the chart's derivation measure of its string
  observation.
* `Skeleton.exists_observationData_stringObs` — words in the language with strictly positive
  weights summing to one give observation data (that a word outside the language has an empty
  string observation is `Skeleton.BodyAssignment.stringObs_eq_empty_iff`, proved in
  `ProductionBodies`).
* `Skeleton.arm_emLikelihood_eq_prod_stringProb`,
  `Skeleton.prod_stringProb_le_arm_emStep` — on data whose observations are string
  observations the observed fit equals the string fit, which never falls across a round; with the
  round statements of `ShareEMRounds` and the fit statements above, a round from a fed share
  vector stays in the fed set and the fit is at most one and converges along the iterates.
* `Skeleton.arm_emStep_eq_plugInEstimate_of_carrier_eq_singleton` — when every observation
  is a single derivation (every word has exactly one derivation), one step from a fed share vector
  is the plug-in estimate of the corpus of those derivations.
* `ShareEMWitness.tree_string_round` — on `S → ⟨S⟩⟨S⟩ | a` at the unit charge, the string
  observation of `a` is the set of derivations that never apply the branching production, and on
  data all of whose observations are the string `a` the step from every fed share vector is the
  share vector `(0, 2)`.
* `ShareEMWitness.rigidSelfLoop_string_fixed` — on `S → ⟨S⟩ | a` at the unit charge, the string
  observation of `a` is every derivation (infinitely many), and on data all of whose observations
  are the string `a` every share vector is fixed by the step.
* `Skeleton.arm_emStep_eq_plugInEstimate_of_stringObs_eq_singleton` — on observation data
  whose observations are the string observations of words, each a single derivation, one EM step
  from a fed share vector is the plug-in estimate of the corpus of those derivations.

## Modeling decisions

* **The fit** is `observationLikelihood` (masses read by `toReal`, real powers).
* **The inequality is proved on the countable space of derivations** with `log y ≤ y − 1`
  applied to the posterior likelihood ratio inside each conditioned law, and the counted Gibbs
  inequality (`log x ≥ 1 − 1/x`) rule by rule; integrals are Bochner integrals against the
  discrete derivation measures, with integrability from finite expected uses.
* **Support bookkeeping.** A derivation charged by the posterior applies only productions with
  positive expected count, hence positive rows under both laws; this is where the logarithms are
  finite, and the log-probability of such a derivation is read as a use-count sum by
  `Skeleton.Derivation.log_prob_eq_sum` (in `PricedLaw`).
* **String data are indexed by the data.** The results on string data are stated for every
  observation data `d` together with words `w : Fin d.size → List T` such that the `i`-th
  observation of `d` has the string observation of `w i` as its derivations; the existence of such
  data for given words and weights is a separate clause. Two observations with the same
  derivations are the same observation, since nonemptiness is a proposition.
* **The string fit** at `m` is the product of the masses of the string observations under the law
  at `m` (`BodyAssignment.stringProb`, or `cutStringProb` on the cut arm), raised to the data
  weights. It is a measurement of the derivation law of the pricing; no law on strings is formed
  and no probability is edited.
* **The probability of a word at the chart.** `BodyAssignment.stringProb` is the re-priced measure
  of the string observation; on an admissible grammar the re-priced measure is the derivation
  measure of the chart (`Skeleton.arm_repricedMeasure_eq_shareLaw`,
  `Skeleton.shareLaw_of_isProperLaw`), whose properness the statement takes as a hypothesis.
* **The plug-in clause** reads the corpus of the unique derivations with the data weights as its
  provenance weights; since those weights sum to one, the data of that corpus are the given data
  (`Skeleton.ObservationData.eq_ofCorpus_of_carrier_eq_singleton`, module `ShareEM`).
* **The arms** are selected by a flag `cut`: the fed set, the step, the iterates and the fit are
  those of the full skeleton or of the cut skeleton.
* **Witness bodies** are given by their words; the token type and the token are arbitrary.

## Scope

* Convergence is claimed for the fit only (a monotone sequence bounded by one); the iterates in
  shares are not claimed to converge here, and the limit of the fit is not identified (neither is
  it shown to be the fit at a fixed point).
* The statements concern plain rounds. A damped round is a share mixture and can lower the fit
  (`ShareEMWitness.damped_round`, in `ShareEMWitnesses`).
* The data are any observation data with every observation of positive mass at the fed start; the
  grammar is admissible at its charge, on either arm.
* The identification of the probability of a word with the chart's derivation measure is on the full
  arm only, where the chart is a proper law.
* Every clause on string data is the corresponding result for general observation data, read at
  string observations; nothing here uses that the data come from strings beyond the carriers.
  In particular nothing here concerns identifiability of shares from strings, finiteness of a
  string observation, or ambiguity of the grammar.
* The string witnesses are two one-rule grammars at the unit charge on the full arm.
* `Skeleton.arm_emStep_eq_plugInEstimate_of_stringObs_eq_singleton` assumes each string
  observation is exactly one derivation (an unambiguous reading of the word); no other string
  data are covered by it.

## Tags

expectation-maximisation, Gibbs inequality, observed likelihood, string observation, ordered
yield, share vector, plug-in estimate
-/

@[expose] public section
section FitMonotone

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

section Gibbs

variable {G : Skeleton V}

/-- **The Gibbs inequality for count ratios.** For a proper law `Q` positive wherever the counts
`N ≥ 0` are, and rows `Q'` equal to the count ratios on the counted rules,
`Σ_p N(p)·(log Q'(p) − log Q(p)) ≥ 0`. -/
theorem sum_mul_log_sub_nonneg {Q Q' N : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hN : ∀ T (p : G.Production T), 0 ≤ N T p) (hQpos : ∀ T (p : G.Production T), 0 < N T p → 0 < Q
        T p)
    (hratio : ∀ R, 0 < G.ruleMass N R → ∀ p : G.Production R, Q' R p = N R p / G.ruleMass N R) :
    0 ≤ ∑ T, ∑ p : G.Production T, N T p * (Real.log (Q' T p) - Real.log (Q T p)) := by
  refine Finset.sum_nonneg fun T _ => ?_
  by_cases hT : 0 < G.ruleMass N T
  · have hterm : ∀ p : G.Production T, N T p - G.ruleMass N T * Q T p ≤
        N T p * (Real.log (Q' T p) - Real.log (Q T p)) := by
      intro p
      rcases (hN T p).lt_or_eq with hp | hp
      · have hQp := hQpos T p hp
        rw [hratio T hT p, ← Real.log_div (div_pos hp hT).ne' hQp.ne']
        have hx : 0 < N T p / G.ruleMass N T / Q T p := div_pos (div_pos hp hT) hQp
        have hl := Real.one_sub_inv_le_log_of_pos hx
        have heq : N T p * (1 - (N T p / G.ruleMass N T / Q T p)⁻¹) =
            N T p - G.ruleMass N T * Q T p := by
          field_simp
        nlinarith
      · rw [← hp]
        simp only [zero_mul, zero_sub, Left.neg_nonpos_iff]
        exact mul_nonneg hT.le (hQ.1 T p)
    refine le_trans ?_ (Finset.sum_le_sum fun p _ => hterm p)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hQ.2 T, mul_one]
    exact (sub_self _).ge
  · have h0 : ∀ p : G.Production T, N T p = 0 := fun p => le_antisymm (by
      by_contra hp
      exact hT (lt_of_lt_of_le (not_le.mp hp) (Finset.single_le_sum (fun q _ => hN T q)
        (Finset.mem_univ p)))) (hN T p)
    simp [h0]

end Gibbs

section Fit

variable [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The likelihood ratio integrates to at most the mass ratio.** For two proper subcritical row
assignments `Q`, `Q'` with derivation laws `P`, `P'`, the ratio `P'(τ)/P(τ)` integrates under `P`
conditioned on a set `O` of derivations to at most `P'(O)/P(O)`. -/
theorem lintegral_prob_div_cond_le {Q Q' : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (hQ' : G.IsProperLaw Q') (hsub' : G.IsSubcriticalLaw Q')
    (O : Set (G.Derivation s)) :
    ∫⁻ τ, ENNReal.ofReal (τ.prob Q' / τ.prob Q) ∂(G.derivationMeasure Q hQ s)[|O] ≤
      (G.derivationMeasure Q hQ s O)⁻¹ * G.derivationMeasure Q' hQ' s O := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul_right ?_ _
  rw [lintegral_countable', SizeEquipartition.derivationMeasure_eq_tsum hQ' hsub']
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [Measure.restrict_apply (MeasurableSet.of_discrete)]
  by_cases hτ : τ ∈ O
  · rw [Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hτ), Set.indicator_of_mem hτ,
      RootConditioning.derivationMeasure_singleton G hQ hsub,
      ← ENNReal.ofReal_mul (div_nonneg (Derivation.prob_nonneg hQ'.1 τ)
        (Derivation.prob_nonneg hQ.1 τ))]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases (Derivation.prob_nonneg hQ.1 τ).lt_or_eq with hp | hp
    · rw [div_mul_cancel₀ _ hp.ne']
    · rw [← hp, mul_zero]; exact Derivation.prob_nonneg hQ'.1 τ
  · rw [Set.indicator_of_notMem hτ, Set.singleton_inter_eq_empty.2 hτ, measure_empty, mul_zero]

/-- Let the rows `Q` be nonnegative and let `ν` be a measure on the derivations from `s` charging
only derivations of positive probability under `Q`. A production with positive expected uses under
`ν` has `Q` positive at it. -/
theorem pos_of_expectedCountsUnder_pos {Q : G.ProdFun} (hQ : ∀ T p, 0 ≤ Q T p)
    (ν : Measure (G.Derivation s)) (hν : ∀ τ, ν {τ} ≠ 0 → 0 < τ.prob Q) {T : V}
    {p : G.Production T} (h : 0 < G.expectedCountsUnder ν T p) : 0 < Q T p := by
  have hne : ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν ≠ 0 := fun h0 => by
    rw [expectedCountsUnder_apply, h0, ENNReal.toReal_zero] at h
    exact lt_irrefl 0 h
  rw [lintegral_countable'] at hne
  obtain ⟨τ, hτ⟩ := not_forall.1 fun h => hne (ENNReal.tsum_eq_zero.2 h)
  obtain ⟨hu, hs⟩ := mul_ne_zero_iff.1 hτ
  refine Derivation.pos_of_prob_pos hQ (hν τ hs) (Nat.pos_of_ne_zero fun h0 => hu ?_)
  rw [← VisitationNeumann.useCount_cast, h0, Nat.cast_zero]

/-- **A production counted by the posterior mixture has positive row value**: for proper
subcritical rows `Q`, a production with positive expected count under the posterior mixture of the
law of `Q` is used by a derivation of positive probability, so `Q` is positive there. -/
theorem pos_of_expectedCountsUnder_posteriorMix_pos {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (d : G.ObservationData s) {T : V} {p : G.Production T}
    (h : 0 < G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) T p) :
    0 < Q T p := by
  refine pos_of_expectedCountsUnder_pos hQ.1 _ (fun τ hτ => ?_) h
  by_contra hp
  have h0 : G.derivationMeasure Q hQ s {τ} = 0 := by
    rw [RootConditioning.derivationMeasure_singleton G hQ hsub, ENNReal.ofReal_eq_zero]
    exact not_lt.1 hp
  refine hτ ?_
  simp [ObservationData.posteriorMix_eq, ProbabilityTheory.cond, Measure.finsetSum_apply,
    Measure.restrict_apply, measure_mono_null Set.inter_subset_left h0]

/-- **The candidate charges every observation**: for proper subcritical `Q`, `Q'`, every
observation of positive mass under the law of `Q`, and `Q'` positive at every production with
positive posterior expected count, every observation has positive mass under the law of `Q'`. -/
theorem derivationMeasure_obs_pos_of_pos {Q Q' : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (hQ' : G.IsProperLaw Q') (hsub' : G.IsSubcriticalLaw Q')
    (d : G.ObservationData s) (hpos : ∀ i, 0 < G.derivationMeasure Q hQ s (d.obs i).carrier)
    (hQ'pos : ∀ T (p : G.Production T),
      0 < G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) T p → 0 < Q' T p)
    (i : Fin d.size) : 0 < G.derivationMeasure Q' hQ' s (d.obs i).carrier := by
  set P := G.derivationMeasure Q hQ s with hPdef
  have hPprob : IsProbabilityMeasure P := isProbabilityMeasure_derivationMeasure hQ hsub s
  have hfinP : G.HasFiniteMeanSize P := hasFiniteMeanSize_derivationMeasure hQ hsub
  obtain ⟨-, hqfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize d P hfinP hpos
  obtain ⟨τ, hτO, hτ⟩ := exists_prob_pos_of_derivationMeasure_pos hQ hsub (hpos i)
  have hτP : 0 < P {τ} := by
    rw [hPdef, RootConditioning.derivationMeasure_singleton G hQ hsub]
    exact ENNReal.ofReal_pos.2 hτ
  have hqτ := posteriorMix_singleton_pos d P hτO hτP
  exact derivationMeasure_pos_of_mem hQ' hsub' hτO fun T p hp =>
    hQ'pos T p (expectedCountsUnder_pos hqfin hqτ hp)

/-- **The conditioned mean of a log probability ratio is at most the log of the mass ratio.** Let
`Q`, `Q'` be proper subcritical row assignments with derivation laws `P`, `P'` from `s`, and `O` a
set of derivations of positive `P`-mass on which `Q'` gives positive probability to every derivation
that `Q` does. Then the integral of `ln Q'(τ) − ln Q(τ)` under `P` conditioned on `O` is at most
`ln P'(O) − ln P(O)`. -/
theorem integral_log_prob_sub_log_prob_cond_le {Q Q' : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (hQ' : G.IsProperLaw Q') (hsub' : G.IsSubcriticalLaw Q')
    {O : Set (G.Derivation s)} (hO : 0 < G.derivationMeasure Q hQ s O)
    (hQ'pos : ∀ τ ∈ O, 0 < τ.prob Q → 0 < τ.prob Q') :
    ∫ τ, (Real.log (τ.prob Q') - Real.log (τ.prob Q)) ∂(G.derivationMeasure Q hQ s)[|O] ≤
      Real.log (G.derivationMeasure Q' hQ' s O).toReal -
        Real.log (G.derivationMeasure Q hQ s O).toReal := by
  set P := G.derivationMeasure Q hQ s
  set P' := G.derivationMeasure Q' hQ' s with hP'def
  have hPprob : IsProbabilityMeasure P := isProbabilityMeasure_derivationMeasure hQ hsub s
  have hP'prob : IsProbabilityMeasure P' := isProbabilityMeasure_derivationMeasure hQ' hsub' s
  have hPi : IsProbabilityMeasure (P[|O]) := cond_isProbabilityMeasure hO.ne'
  have hb0 : 0 < P' O := by
    obtain ⟨τ, hτO, hτ⟩ := exists_prob_pos_of_derivationMeasure_pos hQ hsub hO
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 hτO))
    rw [hP'def, RootConditioning.derivationMeasure_singleton G hQ' hsub']
    exact ENNReal.ofReal_pos.2 (hQ'pos τ hτO hτ)
  set a := (P O).toReal with hadef
  set b := (P' O).toReal with hbdef
  have ha : 0 < a := ENNReal.toReal_pos hO.ne' (measure_ne_top P O)
  have hb : 0 < b := ENNReal.toReal_pos hb0.ne' (measure_ne_top P' O)
  set r : G.Derivation s → ℝ := fun τ => τ.prob Q' / τ.prob Q with hrdef
  have hr0 : ∀ τ, 0 ≤ r τ := fun τ =>
    div_nonneg (Derivation.prob_nonneg hQ'.1 τ) (Derivation.prob_nonneg hQ.1 τ)
  have hrl := lintegral_prob_div_cond_le hQ hsub hQ' hsub' O
  -- the log ratio is a sum of use counts times row log ratios, hence integrable
  have hfinP : G.HasFiniteMeanSize P := hasFiniteMeanSize_derivationMeasure hQ hsub
  have hsum : Integrable (fun τ : G.Derivation s => ∑ T, ∑ p : G.Production T,
      (τ.useCount ⟨T, p⟩ : ℝ) * (Real.log (Q' T p) - Real.log (Q T p))) P :=
    integrable_finsetSum _ fun T _ => integrable_finsetSum _ fun p _ =>
      (integrable_useCount_of_hasFiniteMeanSize hfinP T p).mul_const _
  have hcharged : ∀ᵐ τ ∂(P[|O]), τ ∈ O ∧ 0 < τ.prob Q := ae_mem_and_prob_pos_cond hQ hsub O
  have hint : Integrable (fun τ => Real.log (τ.prob Q') - Real.log (τ.prob Q)) (P[|O]) := by
    refine (hsum.cond O).congr (hcharged.mono fun τ hτ => ?_)
    have hp' := hQ'pos τ hτ.1 hτ.2
    exact (Derivation.log_prob_sub_log_prob_eq_sum
      (fun T p h => Derivation.pos_of_prob_pos hQ.1 hτ.2 h)
      (fun T p h => Derivation.pos_of_prob_pos hQ'.1 hp' h)).symm
  have hrfin : ∫⁻ τ, ENNReal.ofReal (r τ) ∂(P[|O]) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hO.ne')
      (measure_ne_top P' O)) hrl
  have hrint : Integrable r (P[|O]) :=
    (integrable_toReal_of_lintegral_ne_top Measurable.of_discrete.aemeasurable hrfin).congr
      (ae_of_all _ fun τ => ENNReal.toReal_ofReal (hr0 τ))
  have hrle : ∫ τ, r τ ∂(P[|O]) ≤ b / a := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hr0)
      Measurable.of_discrete.aestronglyMeasurable]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hO.ne')
      (measure_ne_top P' O)) hrl).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  have hae : ∀ᵐ τ ∂(P[|O]), Real.log (τ.prob Q') - Real.log (τ.prob Q) ≤
      (Real.log b - Real.log a) + r τ * (a / b) - 1 := by
    refine hcharged.mono fun τ hτ => ?_
    have hp : 0 < τ.prob Q := hτ.2
    have hp' := hQ'pos τ hτ.1 hp
    have hy : 0 < r τ * (a / b) := mul_pos (div_pos hp' hp) (div_pos ha hb)
    have hlog := Real.log_le_sub_one_of_pos hy
    rw [Real.log_mul (div_pos hp' hp).ne' (div_pos ha hb).ne', Real.log_div hp'.ne' hp.ne',
      Real.log_div ha.ne' hb.ne'] at hlog
    linarith
  have hrhs : Integrable (fun τ => (Real.log b - Real.log a) + r τ * (a / b) - 1) (P[|O]) :=
    ((integrable_const _).add (hrint.mul_const _)).sub (integrable_const _)
  refine (integral_mono_ae hint hrhs hae).trans ?_
  have e1 := integral_sub (μ := P[|O]) ((integrable_const (Real.log b - Real.log a)).add
    (hrint.mul_const (a / b))) (integrable_const (1 : ℝ))
  have e2 := integral_add (μ := P[|O]) (integrable_const (Real.log b - Real.log a))
    (hrint.mul_const (a / b))
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_mul_const, integral_const, integral_const]
  simp only [probReal_univ, one_smul]
  have : (∫ τ, r τ ∂(P[|O])) * (a / b) ≤ 1 := by
    calc (∫ τ, r τ ∂(P[|O])) * (a / b) ≤ b / a * (a / b) :=
          mul_le_mul_of_nonneg_right hrle (div_pos ha hb).le
      _ = 1 := by field_simp
  linarith

/-- **The quantitative ascent of the fit toward any candidate.** Let `Q`, `Q'` be proper
subcritical row assignments with derivation laws `P`, `P'` from `s`, every observation of positive
`P`-mass, and `Q'` positive at every production with positive posterior expected count `N(p)` of
`P`. Then the gain in log observed likelihood from `P` to `P'` is at least
`Σ_p N(p)·(ln Q'(p) − ln Q(p))`, by Jensen's inequality on each observation. -/
theorem sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos {Q Q' : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (hQ' : G.IsProperLaw Q')
    (hsub' : G.IsSubcriticalLaw Q') (d : G.ObservationData s)
    (hpos : ∀ i, 0 < G.derivationMeasure Q hQ s (d.obs i).carrier)
    (hQ'pos : ∀ T (p : G.Production T),
      0 < G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) T p →
        0 < Q' T p) :
    ∑ T, ∑ p : G.Production T, G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) T
        p *
        (Real.log (Q' T p) - Real.log (Q T p)) ≤
      Real.log (d.observationLikelihood (G.derivationMeasure Q' hQ' s)) -
        Real.log (d.observationLikelihood (G.derivationMeasure Q hQ s)) := by
  classical
  set P := G.derivationMeasure Q hQ s with hPdef
  set P' := G.derivationMeasure Q' hQ' s with hP'def
  have hPprob : IsProbabilityMeasure P := isProbabilityMeasure_derivationMeasure hQ hsub s
  have hP'prob : IsProbabilityMeasure P' := isProbabilityMeasure_derivationMeasure hQ' hsub' s
  have hfinP : G.HasFiniteMeanSize P := hasFiniteMeanSize_derivationMeasure hQ hsub
  obtain ⟨hqprob, hqfin⟩ := posteriorMix_isProbabilityMeasure_hasFiniteMeanSize d P hfinP hpos
  set q := d.posteriorMix P with hqdef
  set N := G.expectedCountsUnder q with hNdef
  -- the productions applied by a derivation of an observation have positive rows
  have hsupp : ∀ i (τ : G.Derivation s), τ ∈ (d.obs i).carrier → 0 < τ.prob Q →
      ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < Q T p ∧ 0 < Q' T p := by
    intro i τ hτ hprob T p hp
    have hτP : 0 < P {τ} := by
      rw [hPdef, RootConditioning.derivationMeasure_singleton G hQ hsub]
      exact ENNReal.ofReal_pos.2 hprob
    have hqτ : 0 < q {τ} := posteriorMix_singleton_pos d P hτ hτP
    exact ⟨Derivation.pos_of_prob_pos hQ.1 hprob hp,
      hQ'pos T p (expectedCountsUnder_pos hqfin hqτ hp)⟩
  -- integrability of the use counts
  have hu : ∀ T (p : G.Production T),
      Integrable (fun τ : G.Derivation s => (τ.useCount ⟨T, p⟩ : ℝ)) P :=
    fun T p => integrable_useCount_of_hasFiniteMeanSize hfinP T p
  set c : ∀ T, G.Production T → ℝ := fun T p => Real.log (Q' T p) - Real.log (Q T p) with hcdef
  set g : G.Derivation s → ℝ :=
    fun τ => ∑ T, ∑ p : G.Production T, (τ.useCount ⟨T, p⟩ : ℝ) * c T p with hgdef
  have hgP : Integrable g P := integrable_finsetSum _ fun T _ =>
    integrable_finsetSum _ fun p _ => (hu T p).mul_const _
  have hgcond : ∀ i, Integrable g (P[|(d.obs i).carrier]) := fun i => hgP.cond _
  -- the expected log-ratio under the posterior mixture is the counted sum
  have hgq : ∫ τ, g τ ∂q = ∑ T, ∑ p : G.Production T, N T p * c T p := by
    have huq : ∀ T (p : G.Production T), ∫ τ, (τ.useCount ⟨T, p⟩ : ℝ) ∂q = N T p :=
      fun T p => integral_useCount_eq_expectedCountsUnder q T p
    have huqi : ∀ T (p : G.Production T),
        Integrable (fun τ : G.Derivation s => (τ.useCount ⟨T, p⟩ : ℝ)) q :=
      fun T p => integrable_useCount_of_hasFiniteMeanSize hqfin T p
    rw [hgdef, integral_finsetSum _ fun T _ => integrable_finsetSum _ fun p _ =>
      (huqi T p).mul_const _]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [integral_finsetSum _ fun p _ => (huqi T p).mul_const _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_mul_const, huq T p]
  have hgmix : ∫ τ, g τ ∂q = ∑ i, d.weight i * ∫ τ, g τ ∂(P[|(d.obs i).carrier]) := by
    rw [hqdef, ObservationData.posteriorMix_eq,
      integral_finsetSum_measure fun i _ => (hgcond i).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (d.weight_pos i).le, smul_eq_mul]
  -- each observation: the conditioned expected log-ratio is at most the log of the mass ratio
  have hbpos : ∀ i, 0 < P' (d.obs i).carrier :=
    derivationMeasure_obs_pos_of_pos hQ hsub hQ' hsub' d hpos hQ'pos
  have hstep : ∀ i, ∫ τ, g τ ∂(P[|(d.obs i).carrier]) ≤
      Real.log (P' (d.obs i).carrier).toReal - Real.log (P (d.obs i).carrier).toReal := by
    intro i
    have hae : g =ᵐ[P[|(d.obs i).carrier]]
        fun τ => Real.log (τ.prob Q') - Real.log (τ.prob Q) :=
      (ae_mem_and_prob_pos_cond hQ hsub _).mono fun τ hτ =>
        (Derivation.log_prob_sub_log_prob_eq_sum
          (fun T p h => (hsupp i τ hτ.1 hτ.2 T p h).1)
          (fun T p h => (hsupp i τ hτ.1 hτ.2 T p h).2)).symm
    refine (integral_congr_ae hae).trans_le
      (integral_log_prob_sub_log_prob_cond_le hQ hsub hQ' hsub' (hpos i) fun τ hτ hp => ?_)
    exact Derivation.prob_pos_of_useCount fun T p h => (hsupp i τ hτ hp T p h).2
  have hsum : ∑ T, ∑ p : G.Production T, N T p * c T p ≤ ∑ i, d.weight i *
      (Real.log (P' (d.obs i).carrier).toReal - Real.log (P (d.obs i).carrier).toReal) :=
    (hgq.symm.trans hgmix).le.trans
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstep i) (d.weight_pos i).le)
  have hA : ∀ i, 0 < (P (d.obs i).carrier).toReal := fun i =>
    ENNReal.toReal_pos (hpos i).ne' (measure_ne_top P _)
  have hB : ∀ i, 0 < (P' (d.obs i).carrier).toReal := fun i =>
    ENNReal.toReal_pos (hbpos i).ne' (measure_ne_top P' _)
  rw [ObservationData.observationLikelihood_eq, ObservationData.observationLikelihood_eq,
    Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hA i) _).ne',
    Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hB i) _).ne', ← Finset.sum_sub_distrib]
  refine hsum.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [Real.log_rpow (hA i), Real.log_rpow (hB i)]
  ring

/-- **The fit never falls across a maximisation step.** Let `Q`, `Q'` be proper subcritical row
assignments with derivation laws `P`, `P'` from `s`, every observation of positive `P`-mass, and
`Q'` equal to the count ratios `N(p)/N(R)` of the posterior expected counts `N` of `P` on every
counted rule. Then the observed likelihood `Π_i P(O_i)^{ω_i}` is at most `Π_i P'(O_i)^{ω_i}`. -/
theorem observationLikelihood_le_of_countRatio {Q Q' : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (hQ' : G.IsProperLaw Q')
    (hsub' : G.IsSubcriticalLaw Q') (d : G.ObservationData s)
    (hpos : ∀ i, 0 < G.derivationMeasure Q hQ s (d.obs i).carrier)
    (hratio : ∀ R, 0 < G.ruleMass (G.expectedCountsUnder
        (d.posteriorMix (G.derivationMeasure Q hQ s))) R → ∀ p : G.Production R,
      Q' R p = G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) R p /
        G.ruleMass (G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s))) R) :
    d.observationLikelihood (G.derivationMeasure Q hQ s) ≤
      d.observationLikelihood (G.derivationMeasure Q' hQ' s) := by
  classical
  set N := G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) with hNdef
  have hN0 : ∀ T (p : G.Production T), 0 ≤ N T p := fun T p => ENNReal.toReal_nonneg
  have hQ'pos : ∀ T (p : G.Production T), 0 < N T p → 0 < Q' T p := fun T p h => by
    have hm : 0 < G.ruleMass N T :=
      lt_of_lt_of_le h (Finset.single_le_sum (fun q _ => hN0 T q) (Finset.mem_univ p))
    rw [hratio T hm p]; exact div_pos h hm
  have hasc := sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos hQ hsub hQ' hsub' d hpos
    hQ'pos
  have hgibbs := sum_mul_log_sub_nonneg hQ hN0
    (fun T p h => pos_of_expectedCountsUnder_posteriorMix_pos hQ hsub d h) hratio
  have hP := isProbabilityMeasure_derivationMeasure hQ hsub s
  have hP' := isProbabilityMeasure_derivationMeasure hQ' hsub' s
  rw [← Real.log_le_log_iff (observationLikelihood_pos d hpos)
    (observationLikelihood_pos d
      (derivationMeasure_obs_pos_of_pos hQ hsub hQ' hsub' d hpos hQ'pos))]
  linarith [hgibbs.trans hasc]

/-- The observed likelihood on the arm chosen by a flag is the observed likelihood of the law of
the rows of the re-priced output. -/
theorem arm_emLikelihood_eq_observationLikelihood (G : Skeleton V) (cut : Bool)
    (γ : G.ProdFun) (d : G.ObservationData s) (m : G.ProdFun) :
    (bif cut then G.cutEmLikelihood γ d m else G.emLikelihood γ d m) =
      d.observationLikelihood (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s) := by
  cases cut <;> rfl

end Fit

section Rounds

variable [DecidableEq V] (G : Skeleton V)

/-- **One round on the priced skeleton never lowers the fit**, on either arm, at an admissible
grammar with base shares a share vector: for a gated closed share vector `m` of the priced skeleton
giving every observation positive mass, the observed likelihood at the count-system shares of its
posterior expected counts is at least that at `m`, and the observed likelihood at `m` is at most
one. -/
theorem observationLikelihood_round_le (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hobs : ∀ i, 0 < G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s
      (d.obs i).carrier) :
    d.observationLikelihood (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s) ≤
      d.observationLikelihood (G.rowsMeasure ((G.cutIf cut).repricedOutput γ
        ((G.cutIf cut).countSystemShares γ m0 (G.expectedCountsUnder
          (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s))))) s) ∧
    d.observationLikelihood (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s) ≤ 1 := by
  set H := G.cutIf cut with hHdef
  obtain ⟨hprob, hfin⟩ :=
    G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hm hobs
  set q := d.posteriorMix (G.rowsMeasure (H.repricedOutput γ m) s) with hqdef
  have hratio := G.repricedOutput_countSystemShares_expectedCountsUnder s γ hadm cut hm0 q hfin
  have hMg := G.isGatedClosedShare_countSystemShares_expectedCountsUnder s γ hadm cut hm0 q hfin
  obtain ⟨-, -, hQ, -, hsub⟩ := cutIf_repricedOutput_pricing G cut
    hadm.charge_pos (m := m) ⟨hm.nonneg, hm.share⟩ hm.productive
  obtain ⟨-, -, hQ', -, hsub'⟩ := cutIf_repricedOutput_pricing G cut
    hadm.charge_pos ⟨hMg.nonneg, hMg.share⟩ hMg.productive
  have hP := rowsMeasure_of_isProperLaw _ _ s hQ
  have hP' := rowsMeasure_of_isProperLaw _ _ s hQ'
  refine ⟨?_, ?_⟩
  · have hN : G.expectedCountsUnder q =
        G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure _ hQ s)) := by
      rw [hqdef, hP]
    have hobs' : ∀ i, 0 < G.derivationMeasure _ hQ s (d.obs i).carrier := fun i => by
      rw [← hP]; exact hobs i
    rw [hP']
    refine (le_of_eq (congrArg d.observationLikelihood hP)).trans ?_
    refine observationLikelihood_le_of_countRatio hQ hsub hQ' hsub' d hobs' ?_
    intro R hR p
    rw [← hN] at hR ⊢
    exact hratio R hR p
  · have := isProbabilityMeasure_derivationMeasure hQ hsub s
    rw [hP, ObservationData.observationLikelihood_eq]
    refine Finset.prod_le_one (fun i _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
      fun i _ => Real.rpow_le_one ENNReal.toReal_nonneg ?_ (d.weight_pos i).le
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- **The fit never falls across a round**, on either arm, at an admissible grammar with base
shares a share vector: for every fed share vector the observed likelihood after one EM step is at
least the likelihood before. -/
theorem arm_emLikelihood_le_emStep (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (d : G.ObservationData s)
    {m : G.ProdFun} (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) ≤
      cond cut (G.cutEmLikelihood γ d (cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m)))
        (G.emLikelihood γ d (cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m))) := by
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  have h := (G.observationLikelihood_round_le s γ hadm cut m0 hm0 d hg hobs).1
  cases cut <;> exact h

/-- **The fit at a fed share vector is at most one**, on either arm, at an admissible grammar. -/
theorem arm_emLikelihood_le_one (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) ≤ 1 := by
  obtain ⟨hg, -⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  obtain ⟨hQ, hsub, -, hP⟩ := G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hg
  have := isProbabilityMeasure_derivationMeasure hQ hsub s
  have h : d.observationLikelihood (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s) ≤
      1 := by
    rw [hP, ObservationData.observationLikelihood_eq]
    refine Finset.prod_le_one (fun i _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
      fun i _ => Real.rpow_le_one ENNReal.toReal_nonneg ?_ (d.weight_pos i).le
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  cases cut <;> exact h

/-- **The fit is nondecreasing along the iterates** from a fed start, on either arm, at an
admissible grammar with base shares a share vector. -/
theorem monotone_arm_emLikelihood_emIterate (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    Monotone (fun k : ℕ => cond cut
        (G.cutEmLikelihood γ d (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)))
        (G.emLikelihood γ d (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)))) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h := G.arm_emLikelihood_le_emStep s γ hadm cut m0 hm0 d
    (G.isFed_arm_emIterate hadm cut hm0 d hm k)
  cases cut
  · change G.emLikelihood γ d (G.emIterate γ m0 d m k) ≤
      G.emLikelihood γ d (G.emIterate γ m0 d m (k + 1))
    rw [emIterate_succ]
    exact h
  · change G.cutEmLikelihood γ d (G.cutEmIterate γ m0 d m k) ≤
      G.cutEmLikelihood γ d (G.cutEmIterate γ m0 d m (k + 1))
    rw [cutEmIterate_succ]
    exact h

/-- **The fit converges along the iterates** from a fed start, on either arm, at an admissible
grammar with base shares a share vector (it is nondecreasing and at most one). -/
theorem exists_tendsto_arm_emLikelihood_emIterate (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    ∃ ℓ : ℝ, Filter.Tendsto (fun k : ℕ => cond cut
        (G.cutEmLikelihood γ d
          (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k)))
        (G.emLikelihood γ d
          (cond cut (G.cutEmIterate γ m0 d m k) (G.emIterate γ m0 d m k))))
      Filter.atTop (nhds ℓ) :=
  ⟨_, tendsto_atTop_ciSup (G.monotone_arm_emLikelihood_emIterate s γ hadm cut m0 hm0 d hm)
    ⟨1, by
      rintro _ ⟨k, rfl⟩
      exact G.arm_emLikelihood_le_one s γ hadm cut d (G.isFed_arm_emIterate hadm cut hm0 d hm k)⟩⟩

end Rounds

end Skeleton

end PricedGrammars

end FitMonotone

section StringObservations

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Rounds from token strings -/

section Strings

variable [DecidableEq V] (G : Skeleton V)

omit [DecidableEq V] in
/-- **The string observations of words in the language are observation data**: for words in the
language of `s` and strictly positive weights summing to one, there are observation data whose
observations are the string observations of the words, carrying those weights. -/
theorem exists_observationData_stringObs {T : Type*} (β : G.BodyAssignment T) (s : V) (N : ℕ)
    (w : Fin N → List T) (α : Fin N → ℝ) (hw : ∀ i, β.InLanguage s (w i)) (hα : ∀ i, 0 < α i)
    (hsum : ∑ i, α i = 1) :
    ∃ (d : G.ObservationData s) (h : d.size = N), ∀ i,
      (d.obs i).carrier = β.stringObs s (w (Fin.cast h i)) ∧ d.weight i = α (Fin.cast h i) :=
  ⟨⟨N, fun i => β.stringObservation (hw i), α, hα, hsum⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- **On string data the observed fit is the string fit**: on either arm, for observation data whose
observations are the string observations of words `w i`, the observed likelihood at every share
vector `m` is `Π_i P_m(w_i)^{α_i}`, with `P_m(w_i)` the probability of the word at `m` and `α_i` the
data weights. -/
theorem arm_emLikelihood_eq_prod_stringProb (cut : Bool) (γ : G.ProdFun) {s : V} {T : Type*}
    (β : G.BodyAssignment T) (d : G.ObservationData s) (w : Fin d.size → List T)
    (hd : ∀ i, (d.obs i).carrier = β.stringObs s (w i)) (m : G.ProdFun) :
    cond cut (G.cutEmLikelihood γ d m) (G.emLikelihood γ d m) =
      ∏ i, (cond cut (β.cutStringProb γ m s (w i)) (β.stringProb γ m s (w i))).toReal ^
        d.weight i := by
  cases cut <;>
    simp only [cond_false, cond_true, emLikelihood_eq, cutEmLikelihood_eq,
      ObservationData.observationLikelihood_eq, hd, BodyAssignment.stringProb_eq,
      BodyAssignment.cutStringProb_eq]

/-- **The string fit never falls across a round**: on either arm, at an admissible grammar with base
shares a share vector, on observation data whose observations are the string observations of words
`w_i`, the string fit `Π_i P_m(w_i)^{α_i}`, `α_i` the data weights, after one EM step from a fed
share vector is at least the fit before. -/
theorem prod_stringProb_le_arm_emStep (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) {T : Type*} (β : G.BodyAssignment T)
    (d : G.ObservationData s) (w : Fin d.size → List T)
    (hd : ∀ i, (d.obs i).carrier = β.stringObs s (w i)) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    ∏ i, (cond cut (β.cutStringProb γ m s (w i)) (β.stringProb γ m s (w i))).toReal ^
        d.weight i ≤
      ∏ i, (cond cut
        (β.cutStringProb γ (cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m)) s (w i))
        (β.stringProb γ (cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m)) s
          (w i))).toReal ^ d.weight i := by
  rw [← G.arm_emLikelihood_eq_prod_stringProb cut γ β d w hd,
    ← G.arm_emLikelihood_eq_prod_stringProb cut γ β d w hd]
  exact G.arm_emLikelihood_le_emStep s γ hadm cut m0 hm0 d hm

/-- **On singleton data one EM step is the plug-in estimate**: on either arm, at an admissible
grammar, when the `i`-th observation is exactly the derivation `τ i`, one step from every fed share
vector is the plug-in estimate of the corpus of those derivations carrying the data weights. -/
theorem arm_emStep_eq_plugInEstimate_of_carrier_eq_singleton (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) (d : G.ObservationData s)
    (τ : Fin d.size → G.Derivation s) (hd : ∀ i, (d.obs i).carrier = {τ i}) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m) :
    cond cut (G.cutEmStep γ m0 d m) (G.emStep γ m0 d m) =
      cond cut ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).cutPlugInEstimate γ m0)
        ((⟨d.size, τ, d.weight, d.weight_pos⟩ : G.Corpus s).plugInEstimate γ m0) := by
  have hsize : 0 < d.size := by
    rcases Nat.eq_zero_or_pos d.size with h0 | h0
    · have h := d.weight_sum
      rw [Finset.univ_eq_empty_iff.2 (by rw [h0]; infer_instance), Finset.sum_empty] at h
      exact absurd h zero_ne_one
    · exact h0
  have hdc := ObservationData.eq_ofCorpus_of_carrier_eq_singleton d τ hd hsize
  have hm' := hdc ▸ hm
  exact (congrArg (fun e => cond cut (G.cutEmStep γ m0 e m) (G.emStep γ m0 e m)) hdc).trans
    (G.arm_emStep_ofCorpus_eq_plugInEstimate s γ hadm cut m0 _ hsize m hm')

end Strings

end Skeleton

/-! ### Witness readings -/

namespace ShareEMWitness

open Skeleton

section TreeStrings

open BranchingDivergence PooledWitness

/-- **Strings on `S → ⟨S⟩⟨S⟩ | a`.** On `S → ⟨S⟩⟨S⟩ | ε` with the binary production's body read
`⟨S⟩⟨S⟩` and the
terminal one read as the token `a` (such bodies exist over every token type), the word `a` is in
the language, its string observation is the set of derivations that never apply the binary
production, and at the unit charge, on data all of whose observations are the string `a`, the
step from every fed share vector is `(0, 2)` (`⟨S⟩⟨S⟩` first), whatever the base shares. -/
theorem tree_string_round {T : Type*} (a : T) :
    (∃ β : treeSkeleton.BodyAssignment T,
      (β.body (R := ()) true).word = [.ref (), .ref ()] ∧
        (β.body (R := ()) false).word = [.token a]) ∧
    ∀ β : treeSkeleton.BodyAssignment T,
      (β.body (R := ()) true).word = [.ref (), .ref ()] →
      (β.body (R := ()) false).word = [.token a] →
      β.InLanguage () [a] ∧
        β.stringObs () [a] = {τ | τ.useCount ⟨(), true⟩ = 0} ∧
        ∀ d : treeSkeleton.ObservationData (), (∀ i, (d.obs i).carrier = β.stringObs () [a]) →
          ∀ m0 m : treeSkeleton.ProdFun, treeSkeleton.IsFed treeSkeleton.unitCharge d m →
            treeSkeleton.emStep treeSkeleton.unitCharge m0 d m =
              fun _ p => cond (show Bool from p) 0 2 := by
  refine ⟨?_, fun β hT hF => ?_⟩
  · let bT : treeSkeleton.Body T (R := ()) true :=
      { items := [.ref ⟨(), ⟨0, by simp⟩⟩, .ref ⟨(), ⟨1, by simp⟩⟩]
        mem_refs := by
          rintro ⟨⟨⟩, ⟨i, hi⟩⟩
          simp only [treeSkeleton_mult, if_true] at hi
          interval_cases i <;> simp [BodyItem.ref?]
        ordered := by simp [BodyItem.ref?] }
    let bF : treeSkeleton.Body T (R := ()) false :=
      { items := [.token a]
        mem_refs := by
          rintro ⟨⟨⟩, ⟨i, hi⟩⟩
          simp at hi
        ordered := .nil }
    refine ⟨⟨fun {R} p => match R, p with | (), true => bT | (), false => bF⟩, rfl, rfl⟩
  have hFi : (β.body (R := ()) false).items = [.token a] := by
    erw [Body.word_eq, List.map_eq_singleton_iff] at hF
    obtain ⟨x, hx, hxa⟩ := hF
    cases x with
    | token t => cases hxa; exact hx
    | ref x => cases hxa
  obtain ⟨x, y, hTi⟩ : ∃ x y, (β.body (R := ()) true).items = [.ref x, .ref y] := by
    erw [Body.word_eq, List.map_eq_cons_iff] at hT
    obtain ⟨i, l, hl, hi, hT⟩ := hT
    rw [List.map_eq_singleton_iff] at hT
    obtain ⟨j, rfl, hj⟩ := hT
    cases i with
    | token t => cases hi
    | ref x =>
      cases j with
      | token t => cases hj
      | ref y => exact ⟨x, y, hl⟩
  have hyF : ∀ ch : ∀ S, Fin (treeSkeleton.mult () false S) → treeSkeleton.Derivation S,
      β.yield (.node (R := ()) false ch) = [a] := fun ch => by
    erw [BodyAssignment.yield_node, Body.fill_eq, hFi]
    rfl
  have hyT : ∀ ch : ∀ S, Fin (treeSkeleton.mult () true S) → treeSkeleton.Derivation S,
      β.yield (.node (R := ()) true ch) = β.yield (ch x.1 x.2) ++ β.yield (ch y.1 y.2) :=
    fun ch => by
      erw [BodyAssignment.yield_node, Body.fill_eq, hTi]
      simp [BodyItem.fill]
  have hlen : ∀ {R : Unit} (τ : treeSkeleton.Derivation R), 1 ≤ (β.yield τ).length := by
    intro R τ
    induction τ with
    | node p ch ih =>
      rename_i R
      cases R
      cases p with
      | false => rw [hyF]; rfl
      | true =>
        rw [hyT, List.length_append]
        have := ih x.1 x.2
        omega
  have hobs : β.stringObs () [a] = {τ | τ.useCount ⟨(), true⟩ = 0} := by
    rw [setOf_useCount_true_eq_zero]
    ext τ
    simp only [BodyAssignment.mem_stringObs, Set.mem_singleton_iff]
    constructor
    · intro h
      cases τ with
      | node p ch =>
        cases p with
        | true =>
          rw [hyT] at h
          have h1 := hlen (ch x.1 x.2)
          have h2 := hlen (ch y.1 y.2)
          have h3 := congrArg List.length h
          rw [List.length_append] at h3
          simp only [List.length_singleton] at h3
          omega
        | false =>
          unfold leafTree
          congr 1
          funext S i
          exact (Nat.not_lt_zero _ i.isLt).elim
    · rintro rfl
      exact hyF _
  refine ⟨⟨leafTree, hyF _⟩, hobs, fun d hd m0 m hm => ?_⟩
  exact (tree_leaf_round d fun i => (hd i).trans hobs).1 m0 m hm

end TreeStrings

section RigidSelfLoopStrings

open RigidSelfLoopWitness

/-- **Strings on `S → ⟨S⟩ | a`.** On the rigid self-loop `S → ⟨S⟩ | ε` with the repeating
production's body read `⟨S⟩` and the terminal one read as the token `a` (such bodies exist over
every token type), the word `a` is in the language, its string observation is every derivation, of
which there are infinitely many, and at the unit charge, on data all of whose observations are the
string `a`, every share vector is fixed by the step, whatever the base shares. -/
theorem rigidSelfLoop_string_fixed {T : Type*} (a : T) :
    (∃ β : skeleton.BodyAssignment T,
      (β.body (R := ()) true).word = [.ref ()] ∧ (β.body (R := ()) false).word = [.token a]) ∧
    ∀ β : skeleton.BodyAssignment T,
      (β.body (R := ()) true).word = [.ref ()] →
      (β.body (R := ()) false).word = [.token a] →
      β.InLanguage () [a] ∧ β.stringObs () [a] = Set.univ ∧ (β.stringObs () [a]).Infinite ∧
        ∀ d : skeleton.ObservationData (), (∀ i, (d.obs i).carrier = β.stringObs () [a]) →
          ∀ m0 m : skeleton.ProdFun, skeleton.IsShareVector m →
            skeleton.emStep skeleton.unitCharge m0 d m = m := by
  refine ⟨?_, fun β hT hF => ?_⟩
  · let bT : skeleton.Body T (R := ()) true :=
      { items := [.ref ⟨(), ⟨0, by simp⟩⟩]
        mem_refs := by
          rintro ⟨⟨⟩, ⟨i, hi⟩⟩
          simp only [if_true] at hi
          interval_cases i
          simp [BodyItem.ref?]
        ordered := by simp [BodyItem.ref?] }
    let bF : skeleton.Body T (R := ()) false :=
      { items := [.token a]
        mem_refs := by
          rintro ⟨⟨⟩, ⟨i, hi⟩⟩
          simp at hi
        ordered := .nil }
    exact ⟨⟨fun {R} p => match R, p with | (), true => bT | (), false => bF⟩, rfl, rfl⟩
  have hFi : (β.body (R := ()) false).items = [.token a] := by
    erw [Body.word_eq, List.map_eq_singleton_iff] at hF
    obtain ⟨x, hx, hxa⟩ := hF
    cases x with
    | token t => cases hxa; exact hx
    | ref x => cases hxa
  obtain ⟨x, hTi⟩ : ∃ x, (β.body (R := ()) true).items = [.ref x] := by
    erw [Body.word_eq, List.map_eq_singleton_iff] at hT
    obtain ⟨i, hl, hi⟩ := hT
    cases i with
    | token t => cases hi
    | ref x => exact ⟨x, hl⟩
  have hall : ∀ {R : Unit} (τ : skeleton.Derivation R), β.yield τ = [a] := by
    intro R τ
    induction τ with
    | node p ch ih =>
      rename_i R
      cases R
      cases p with
      | false =>
        erw [BodyAssignment.yield_node, Body.fill_eq, hFi]
        rfl
      | true =>
        erw [BodyAssignment.yield_node, Body.fill_eq, hTi]
        simpa [BodyItem.fill] using ih x.1 x.2
  have hobs : β.stringObs () [a] = Set.univ :=
    Set.eq_univ_of_forall fun τ => hall τ
  have habs := (absorbing_iff_productive skeleton).2 skeleton_productive
  have href : Condensation.ReachByStep skeleton () () := .single ⟨true, by simp⟩
  have hinf : Infinite (skeleton.Derivation ()) :=
    DerivationCount.infinite_derivation_of_cyclic habs ⟨(), href, href⟩
  obtain ⟨τ0⟩ := habs ()
  refine ⟨⟨τ0, hall τ0⟩, hobs, ?_, fun d hd m0 m hm => ?_⟩
  · rw [hobs]
    exact Set.infinite_univ
  · exact (rigidSelfLoop_univ_fixed d (fun i => (hd i).trans hobs) m0 m hm).2

end RigidSelfLoopStrings

end ShareEMWitness

/-- **On string data of single derivations one EM step is the plug-in estimate**: on either arm, at
an admissible grammar, when the observations are the string observations of words `w i` and the
string observation of `w i` is exactly the derivation `τ i`, one step from every fed share vector
is the plug-in estimate of the corpus of those derivations carrying the data weights. -/
theorem Skeleton.arm_emStep_eq_plugInEstimate_of_stringObs_eq_singleton {V : Type*}
    [Fintype V] [DecidableEq V] (G : PricedGrammars.Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m0 : G.ProdFun) {T : Type*}
    (β : G.BodyAssignment T) (d : G.ObservationData s) (w : Fin d.size → List T)
    (hd : ∀ (i : Fin d.size), (d.obs i).carrier = β.stringObs s (w i))
    (τ : Fin d.size → G.Derivation s) (hτ : ∀ (i : Fin d.size), β.stringObs s (w i) = {τ i})
    {m : G.ProdFun} (hm : if cut = Bool.true then G.IsCutFed γ d m else G.IsFed γ d m) : (bif cut
    then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) = bif cut then
        (PricedGrammars.Skeleton.Corpus.mk
    d.size τ d.weight d.weight_pos).cutPlugInEstimate γ m0 else
        (PricedGrammars.Skeleton.Corpus.mk
    d.size τ d.weight d.weight_pos).plugInEstimate γ m0 :=
  G.arm_emStep_eq_plugInEstimate_of_carrier_eq_singleton s γ hadm cut m0 d τ
    (fun i => (hd i).trans (hτ i)) hm

/-- **The probability of a word is the pricing's mass of its string observation**: at a charge and
shares `m` whose chart is a proper law, the probability `P_m(w)` of a word `w` is the derivation
measure of the chart at the string observation of `w`. -/
theorem Skeleton.BodyAssignment.stringProb_eq_derivationMeasure_chart {T : Type*} {V : Type}
    [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V) (γ m : G.ProdFun)
    (hP : G.IsProperLaw (G.chart γ m))
    (β : G.BodyAssignment T) (w : List T) :
    β.stringProb γ m s w = G.derivationMeasure (G.chart γ m) hP s (β.stringObs s w) := by
  have h : G.repricedMeasure γ m s = G.derivationMeasure (G.chart γ m) hP s :=
    (G.repricedMeasure_eq_shareLaw γ m s).trans
      (shareLaw_of_isProperLaw G false γ m s hP)
  rw [BodyAssignment.stringProb_eq, h]

end PricedGrammars

end StringObservations
