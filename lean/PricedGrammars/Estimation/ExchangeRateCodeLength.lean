/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.Estimation.ChargeInference
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
import PricedGrammars.DerivationLaw.Moments.CrossReadingAgreement
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.StatMomentDerivative
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances
import PricedGrammars.DerivationLaw.Visitation.TreeLawVisitationSupport
import PricedGrammars.Estimation.ChargeInferenceCone
import PricedGrammars.Estimation.ChargeInferenceSupport
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeResolvent
import PricedGrammars.Pricing.ImportedLawSupport
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The surprisal shift between two pricings, the exchange rate between two charges, and code length
  as a charge

Proper rows `Q` with a subcritical mean matrix give every start `s` a derivation law, and a charge
`B` gives every derivation `τ` its accumulated charge `Γ_B(τ)`. The expected charge
`E_Q[Γ_B]` is the cross expected charge `expectedCharge B Q s`. This module reads three things
off that law.

* **The surprisal shift.** Under the derivation law of proper subcritical rows `P`, the surprisal
  of a derivation is its code length `s_P(τ) = −ln P(τ)`, and reading the same derivation with
  strictly positive rows `Q` shifts it by `s_Q(τ) − s_P(τ)`. On every derivation of positive
  `P`-probability the shift is the total of the per-production log-ratio statistic
  `ln(P(p|R)/Q(p|R))`, so the moment theory of a per-production statistic applies: its mean is the
  Kullback–Leibler divergence `KL_s(P ‖ Q)`, every moment is finite, its variance is one linear
  solve with the visit-weighted reading from the start, and its cumulants solve the cumulant system.
* **The exchange rate.** Between two charges it is `e_{A→B} = E_Q[Γ_B]/E_Q[Γ_A]` (`exchangeRate`),
  a ratio of two resolvent solves, multiplicative along chains and the inverse ratio of the entropy
  rates per unit charge.
* **Code length as a charge.** A proper, strictly positive law `Q′` gives every production its code
  length `−ln Q′(p|R)` (`codeStat Q′`). Added to a positive charge `γ`, the cross expected charge
  of `Q` at the sum is the mean accumulated charge of `γ`, plus the entropy of the derivation law,
  plus the divergence of `Q` from `Q′`: the divergence is the extra charge `Q` pays, per derivation,
  when its productions are also charged at their code length in `Q′`'s code. At the unit charge
  this is the code-length charge `1 + ℓ_{Q′}`, and read at the equal-share pricing it is the
  description length of a law in that code.

## Main results

The surprisal shift (proper subcritical `P`, strictly positive `Q`):

* `Skeleton.integral_codeLength_sub_eq_treeDivergence` — `E_P[s_Q − s_P] = KL_s(P ‖ Q)`.
* `Skeleton.integrable_codeLength_sub_codeLength` — the shift is integrable (at proper
  subcritical `P`, zeros allowed, and strictly positive `Q`); its moments, variance and cumulants
  are those of the log-ratio statistic (`Skeleton.integrable_pow_pathStat`,
  `Skeleton.variance_pathStat_eq_inv_one_sub_mulVec`,
  `Skeleton.variance_pathStat_eq_sum_treeLawVisitation`,
  `Skeleton.one_sub_meanMatrix_mulVec_cumulantVector`), with which the shift agrees on every
  derivation of positive `P`-probability (`Skeleton.pathStat_logRatioStat`).
* `Skeleton.pathStat_codeStat_of_isDrawnRows`,
  `Skeleton.pathStat_logRatioStat_of_isDrawnRows` — at two priced laws the statistic
  identities hold on every derivation.

The exchange rate and code length (productive where stated):

* `Skeleton.exchangeRate_eq_integral_div_integral`,
  `Skeleton.exchangeRate_eq_inv_one_sub_mulVec_div`,
  `Skeleton.exchangeRate_eq_entropyRatePerCharge_div`,
  `Skeleton.exchangeRate_mul_exchangeRate_swap`,
  `Skeleton.exchangeRate_eq_mul_exchangeRate`, `Skeleton.exchangeRate_const_mul_right` —
  at proper subcritical rows `Q`: `e_{A→B}` is the ratio of the mean accumulated charges and the
  ratio of the two resolvent solves `((I − M_Q)^{-1} d^B_Q)(s) / ((I − M_Q)^{-1} d^A_Q)(s)`; at
  positive charges, it is the ratio `h_A/h_B` of the entropy rates per unit charge
  when the entropy is positive, `e_{A→B} e_{B→A} = 1` and `e_{A→C} = e_{A→B} e_{B→C}`; and rescaling
  `B` by `c > 0` scales `e_{A→B}` by `c`.
* `Skeleton.integral_codeLength_eq_derivationEntropy_add_treeDivergence` — under the law of
  `Q`, the code length in the code of a strictly positive `Q′` is integrable and its mean is
  `H(s) + KL_s(Q ‖ Q′)`; `Skeleton.expectedCharge_codeStat_eq_integral_codeLength` reads
  that mean as a cross expected charge.
* `Skeleton.expectedCharge_codeLengthCharge_eq`,
  `Skeleton.treeDivergence_eq_expectedCharge_codeLengthCharge_sub` — the cross expected
  charge of `Q` at the code-length charge of a strictly positive `Q′` is
  `E_Q|τ| + H(s) + KL_s(Q ‖ Q′)` (the charge is positive for a proper `Q′`,
  `Skeleton.isPositiveCharge_codeLengthCharge`).
* `Skeleton.treeDivergence_chart_equalShares_eq_zero_iff`,
  `Skeleton.setOf_isMin_codeLength_eq_inferredCharges` — on a productive skeleton, for a proper,
  strictly positive, subcritical `Q̂` and a start reaching every rule, the divergence from the
  equal-share pricing `χ_γ(𝟙)` vanishes exactly on the inferred charges of `Q̂`, and when there are
  any they are exactly the positive charges minimising the mean code length
  `H(s) + KL_s(Q̂ ‖ χ_γ(𝟙))`.
* `Skeleton.isPositiveCharge_add_codeStat`,
  `Skeleton.expectedCharge_add_codeStat_eq`,
  `Skeleton.treeDivergence_eq_expectedCharge_add_codeStat_sub` — at proper subcritical
  rows `Q`, a strictly positive law `Q′` and a charge `γ`, from `s`: `γ + codeStat Q′` is a positive
  charge when `γ` is and `Q′` is proper, the cross expected charge at `γ + codeStat Q′` is
  `E_Q[Γ_γ] + H(s) + KL_s(Q ‖ Q′)`, and `KL_s(Q ‖ Q′)` is the cross expected charge at
  `γ + codeStat Q′` less that at `γ` less the entropy.
* `Skeleton.chargeInference_precondition_supportMask` — for a proper subcritical law `Q̂` and a
  start `s`, with `H` the preconditioned support, `s'` its start and `Q̂_H` the law read on `H`: at
  every positive charge `γ` of `H` the mean code length of `Q̂_H` in the code of the equal-share
  pricing `χ^H_γ(𝟙)` is its entropy plus `KL_{s'}(Q̂_H ‖ χ^H_γ(𝟙))`, this divergence is zero exactly
  on the inference cone of `Q̂_H`, and when that cone is nonempty it is the set of positive charges
  minimising the mean code length.

## Modeling decisions

* **Rows, not pricings.** The rows are read as they are: proper, with a subcritical mean matrix (the
  rescaling `Skeleton.exchangeRate_const_mul_right` holds at any rows), and strictly positive where
  the entropy clause or the code of the second law needs it. A priced grammar's output and the drawn
  rows of a cut pricing are instances; priced rows supply subcriticality on a skeleton
  (`Skeleton.isSubcriticalLaw_of_isDrawnRows`). No row is formed, reweighted or normalised: the law
  is read, and the equal-share pricing is the chart at the equal shares.
* **The shift identity where the law lives.** At rows with zeros the log-ratio statistic is `0` on
  the productions `P` never applies, so the identity with the change of code length is stated on
  the derivations of positive `P`-probability, which carry the whole law; the expectation is taken
  of the change of code length itself.
* **Charges are general.** The two charges of an exchange rate are arbitrary production functions,
  positive where the exchange rate is inverted, chained or read through entropy rates; the
  code-length charge is one positive charge among them. The code-length charge on `γ` is written
  inline as `fun R p => γ R p + codeStat Q′ R p`; at `γ` the unit charge it is
  `codeLengthCharge Q′`.
* **The objects.** The cross expected charge is `expectedCharge`, the divergence
  `VisitKL.treeDivergence` and the entropy `derivationEntropy`, all read at the rows and the start.
* **Division convention.** The exchange rate and the entropy rate per unit charge are quotients; the
  clauses on inverses, chains and entropy rates are at positive charges, where the expected charges
  are positive; the ratio forms and the rescaling hold at every charge, with the value `0` where the
  denominator vanishes.

## Scope

* Strict positivity of the second law of the shift and of the code `Q′` makes every code length
  finite; it is assumed wherever a mean code length is read, except in
  `Skeleton.integral_codeLength_sub_eq_treeDivergence`, which assumes instead that the change of
  code length is integrable. The positivity of a charge with the code length of `Q′` added needs
  `Q′` proper, which makes the code length nonnegative. The rows read are proper with a subcritical
  mean matrix; beyond the rescaling `Skeleton.exchangeRate_const_mul_right` no claim is made at
  critical or supercritical rows.
* Higher moments are claimed for the shift only; for the accumulated charge and the code length
  only means are stated, and the accumulated-charge specialisations of the generic moment theory
  are not restated here.
* The reach clause of the description-size statement assumes that every rule is reachable from
  the start; off the reach the divergence from the start reads nothing, and no statement is made
  there. Nothing is said about how to find an inferred charge, nor, when no charge is inferred,
  about the minimisers of the mean code length beyond the identity for the mean itself.

## Tags

surprisal, log-likelihood ratio, variance, cumulants, exchange rate, expected charge, entropy rate,
code length, cross-entropy, Kullback–Leibler divergence, charge inference, minimum description
length
-/

@[expose] public section
section SurprisalShift

open scoped BigOperators ENNReal

open MeasureTheory ProbabilityTheory Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The mean of the surprisal shift is the divergence.** At proper subcritical rows `P`, for any
rows `Q` whose change of code length is integrable under the derivation law of `P` from `s`,
`E_P[s_Q − s_P] = KL_s(P ‖ Q)`. -/
theorem integral_codeLength_sub_eq_treeDivergence {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (Q : G.ProdFun) (s : V)
    (hint : Integrable (fun τ : G.Derivation s => τ.codeLength Q - τ.codeLength P)
      (G.derivationMeasure P hPp s)) :
    ∫ τ, (τ.codeLength Q - τ.codeLength P) ∂G.derivationMeasure P hPp s =
      VisitKL.treeDivergence G s P Q := by
  rw [integral_countable hint, treeDivergence_eq_tsum_prob]
  refine tsum_congr fun τ => ?_
  rw [measureReal_def, RootConditioning.derivationMeasure_singleton G hPp hPs,
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hPp.1 τ), smul_eq_mul,
    Derivation.codeLength_eq, Derivation.codeLength_eq]
  ring

/-- **The surprisal shift is integrable.** At proper subcritical rows `P` (zeros allowed) and
strictly positive rows `Q`, the change of code length `s_Q − s_P` is integrable under the
derivation law of `P` from `s` (it agrees almost surely with the total of the log-ratio
statistic). -/
theorem integrable_codeLength_sub_codeLength {P Q : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (hQpos : G.IsPositiveLaw Q) (s : V) :
    Integrable (fun τ : G.Derivation s => τ.codeLength Q - τ.codeLength P)
      (G.derivationMeasure P hPp s) := by
  have hae : (fun τ : G.Derivation s => τ.pathStat (G.logRatioStat P Q))
      =ᵐ[G.derivationMeasure P hPp s]
        fun τ : G.Derivation s => τ.codeLength Q - τ.codeLength P := by
    refine ae_iff_of_countable.2 fun τ hτ => ?_
    rw [RootConditioning.derivationMeasure_singleton G hPp hPs, ne_eq, ENNReal.ofReal_eq_zero,
      not_le] at hτ
    exact pathStat_logRatioStat P Q τ (Derivation.ne_zero_of_prob_pos hτ)
      fun q _ => (hQpos q.1 q.2).ne'
  exact (integrable_pathStat_of_isSubcriticalLaw hPp hPs (G.logRatioStat P Q) s).congr hae

/-- **At drawn rows the surprisal is the total of the code-length statistic** on every derivation
(on a skeleton). -/
theorem pathStat_codeStat_of_isDrawnRows {P : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) {s : V} (τ : G.Derivation s) :
    τ.pathStat (G.codeStat P) = τ.codeLength P :=
  pathStat_codeStat P τ (Derivation.ne_zero_of_prob_pos
    (RootConditioning.prob_pos (Skeleton.isPositiveLaw_of_isDrawnRows hP) τ))

/-- **Between two priced laws the surprisal shift is the total of the log-ratio statistic** on every
derivation (on a skeleton). -/
theorem pathStat_logRatioStat_of_isDrawnRows {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) {s : V}
    (τ : G.Derivation s) :
    τ.pathStat (G.logRatioStat P Q) = τ.codeLength Q - τ.codeLength P :=
  pathStat_logRatioStat P Q τ (Derivation.ne_zero_of_prob_pos
      (RootConditioning.prob_pos (Skeleton.isPositiveLaw_of_isDrawnRows hP) τ))
    fun q _ => (Skeleton.isPositiveLaw_of_isDrawnRows hQ q.1 q.2).ne'

end Skeleton

end PricedGrammars

end SurprisalShift

section ExchangeRate

open MeasureTheory Matrix
open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The exchange rate is the ratio of the mean accumulated charges.** At proper subcritical rows
`Q`, for charges `A`, `B` and a start `s`, `e_{A→B} = E_Q[Γ_B]/E_Q[Γ_A]` under the derivation
law. -/
theorem exchangeRate_eq_integral_div_integral {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (A B : G.ProdFun) (s : V) :
    G.exchangeRate Q A B s =
      (∫ τ, τ.pathStat B ∂G.derivationMeasure Q hQp s) /
        ∫ τ, τ.pathStat A ∂G.derivationMeasure Q hQp s := by
  rw [exchangeRate_eq, expectedCharge_eq_integral_pathStat hQp hsub A s,
    expectedCharge_eq_integral_pathStat hQp hsub B s]

/-- **The exchange rate is the ratio of two resolvent solves**: at subcritical rows `Q`,
`e_{A→B} = ((I − M_Q)^{-1} d^B_Q)(s) / ((I − M_Q)^{-1} d^A_Q)(s)`. -/
theorem exchangeRate_eq_inv_one_sub_mulVec_div {Q : G.ProdFun} (hsub : G.IsSubcriticalLaw Q)
    (A B : G.ProdFun) (s : V) :
    G.exchangeRate Q A B s =
      ((1 - G.meanMatrix Q)⁻¹ *ᵥ G.chargePerNode B Q) s /
        ((1 - G.meanMatrix Q)⁻¹ *ᵥ G.chargePerNode A Q) s := by
  rw [exchangeRate_eq, CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec hsub A,
    CrossAgreement.expectedCharge_eq_inv_one_sub_mulVec hsub B]

/-- **The exchange rate is the inverse ratio of the entropy rates per unit charge**: on a
skeleton, at proper subcritical rows `Q` of positive entropy from `s` and positive
charges `A`, `B`, `e_{A→B} = h_A/h_B`. -/
theorem exchangeRate_eq_entropyRatePerCharge_div {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {A B : G.ProdFun}
    (hA : G.IsPositiveCharge A) (hB : G.IsPositiveCharge B) (s : V)
    (hH : 0 < G.derivationEntropy Q s) :
    G.exchangeRate Q A B s = G.entropyRatePerCharge Q A s / G.entropyRatePerCharge Q B s := by
  have hApos := ChargedChartBijection.expectedCharge_pos hA hQp hsub s
  have hBpos := ChargedChartBijection.expectedCharge_pos hB hQp hsub s
  rw [exchangeRate_eq, entropyRatePerCharge_eq, entropyRatePerCharge_eq]
  field_simp

/-- **Exchanging there and back is the identity**: on a skeleton, at proper
subcritical rows `Q` and positive charges `A`, `B`, `e_{A→B} e_{B→A} = 1`. -/
theorem exchangeRate_mul_exchangeRate_swap {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {A B : G.ProdFun}
    (hA : G.IsPositiveCharge A) (hB : G.IsPositiveCharge B) (s : V) :
    G.exchangeRate Q A B s * G.exchangeRate Q B A s = 1 := by
  have hApos := ChargedChartBijection.expectedCharge_pos hA hQp hsub s
  have hBpos := ChargedChartBijection.expectedCharge_pos hB hQp hsub s
  rw [exchangeRate_eq, exchangeRate_eq]
  field_simp

/-- **Exchange rates multiply along chains**: on a skeleton, at proper subcritical rows `Q` and
positive charges `A` and `B`, for any charge `C`, `e_{A→C} = e_{A→B} e_{B→C}`. -/
theorem exchangeRate_eq_mul_exchangeRate {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {A B C : G.ProdFun}
    (hA : G.IsPositiveCharge A) (hB : G.IsPositiveCharge B) (s : V) :
    G.exchangeRate Q A C s = G.exchangeRate Q A B s * G.exchangeRate Q B C s := by
  have hApos := ChargedChartBijection.expectedCharge_pos hA hQp hsub s
  have hBpos := ChargedChartBijection.expectedCharge_pos hB hQp hsub s
  rw [exchangeRate_eq, exchangeRate_eq, exchangeRate_eq]
  field_simp

/-- **Rescaling the target charge scales the exchange rate**: at any rows `Q`, rescaling `B` by
`c > 0` scales `e_{A→B}` by `c`. -/
theorem exchangeRate_const_mul_right (Q A B : G.ProdFun) (s : V) {c : ℝ} (hc : 0 < c) :
    G.exchangeRate Q A (fun R p => c * B R p) s = c * G.exchangeRate Q A B s := by
  rw [exchangeRate_eq, exchangeRate_eq, (CrossAgreement.cross_reading_rescale Q A B hc).2.1,
    Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- **The mean code length in another code is the entropy plus the divergence.** At proper
subcritical rows `Q` and strictly positive rows `Q′`, under the derivation law of `Q` from `s`, the
code length `−ln Q′(τ)` is integrable and its mean is `H(s) + KL_s(Q ‖ Q′)`. -/
theorem integral_codeLength_eq_derivationEntropy_add_treeDivergence {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {Q' : G.ProdFun}
    (hQ'pos : G.IsPositiveLaw Q') (s : V) :
    Integrable (fun τ : G.Derivation s => τ.codeLength Q') (G.derivationMeasure Q hQp s) ∧
    ∫ τ, τ.codeLength Q' ∂G.derivationMeasure Q hQp s =
      G.derivationEntropy Q s + VisitKL.treeDivergence G s Q Q' := by
  have hint' : Integrable (fun τ : G.Derivation s => τ.codeLength Q')
      (G.derivationMeasure Q hQp s) :=
    (integrable_pathStat_of_isSubcriticalLaw hQp hsub (G.codeStat Q') s).congr
      (Filter.Eventually.of_forall fun τ =>
        pathStat_codeStat Q' τ fun q _ => (hQ'pos q.1 q.2).ne')
  have hint := integrable_codeLength_of_isSubcriticalLaw hQp hsub s
  refine ⟨hint', ?_⟩
  rw [derivationEntropy_eq_integral_codeLength hQp hsub s,
    ← integral_codeLength_sub_eq_treeDivergence hQp hsub Q' s (hint'.sub hint),
    integral_sub hint' hint]
  ring

/-- **The cross expected charge of a code is the mean code length**: at proper subcritical rows
`Q` and strictly positive rows `Q′`, the cross expected charge of `Q` at the code-length
statistic of `Q′` is the mean code length `E_Q[−ln Q′(τ)]` from `s`. -/
theorem expectedCharge_codeStat_eq_integral_codeLength {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {Q' : G.ProdFun}
    (hQ'pos : G.IsPositiveLaw Q') (s : V) :
    G.expectedCharge (G.codeStat Q') Q s =
      ∫ τ, τ.codeLength Q' ∂G.derivationMeasure Q hQp s := by
  rw [expectedCharge_eq_integral_pathStat hQp hsub (G.codeStat Q') s]
  exact integral_congr_ae (Filter.Eventually.of_forall fun τ =>
    pathStat_codeStat Q' τ fun q _ => (hQ'pos q.1 q.2).ne')

/-- **The cross expected charge at the code-length charge**: at proper subcritical rows `Q` and
strictly positive rows `Q′`, from `s`, the cross expected charge of `Q` at the code-length charge
`1 + ℓ_{Q′}` is `E_Q|τ| + H(s) + KL_s(Q ‖ Q′)`. -/
theorem expectedCharge_codeLengthCharge_eq {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) {Q' : G.ProdFun} (hQ'pos : G.IsPositiveLaw Q') :
    G.expectedCharge (G.codeLengthCharge Q') Q s =
      (∫ τ, (DerivationLaw.nodeCount τ : ℝ) ∂G.derivationMeasure Q hQp s) +
        G.derivationEntropy Q s + VisitKL.treeDivergence G s Q Q' := by
  obtain ⟨-, -, ⟨-, hnode⟩⟩ := derivation_mean_readings hQp hsub s
  obtain ⟨-, hcl⟩ :=
    integral_codeLength_eq_derivationEntropy_add_treeDivergence hQp hsub hQ'pos s
  have hsplit : G.codeLengthCharge Q' =
      fun R p => (1 : ℝ) * G.unitCharge R p + (1 : ℝ) * G.codeStat Q' R p := by
    funext R p
    simp [codeLengthCharge, unitCharge]
  have hdoor : G.expectedCharge (G.codeLengthCharge Q') Q s =
      G.expectedCharge G.unitCharge Q s + G.expectedCharge (G.codeStat Q') Q s := by
    rw [hsplit, G.expectedCharge_linear hsub G.unitCharge (G.codeStat Q') 1 1]
    simp
  rw [hdoor, expectedCharge_codeStat_eq_integral_codeLength hQp hsub hQ'pos s, hcl, ← hnode]
  ring

/-- **The divergence is the extra charge of the code**: at proper subcritical rows `Q` and
strictly positive rows `Q′`, from `s`, `KL_s(Q ‖ Q′)` is the cross expected charge at the
code-length charge `1 + ℓ_{Q′}` less that at the unit charge less the entropy. -/
theorem treeDivergence_eq_expectedCharge_codeLengthCharge_sub {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) {Q' : G.ProdFun}
    (hQ'pos : G.IsPositiveLaw Q') :
    VisitKL.treeDivergence G s Q Q' =
      G.expectedCharge (G.codeLengthCharge Q') Q s - G.expectedCharge G.unitCharge Q s -
        G.derivationEntropy Q s := by
  obtain ⟨-, -, ⟨-, hnode⟩⟩ := derivation_mean_readings hQp hsub s
  rw [expectedCharge_codeLengthCharge_eq hQp hsub s hQ'pos, ← hnode]
  ring

/-- **The divergence from the equal-share pricing vanishes exactly at the inferred charges.** On a
productive skeleton, at a proper, strictly positive, subcritical law `Q̂` and a start
`s` reaching every rule: for every positive charge `γ`, `KL_s(Q̂ ‖ χ_γ(𝟙)) = 0` exactly when `γ`
is an inferred charge of `Q̂`. -/
theorem treeDivergence_chart_equalShares_eq_zero_iff (hprod : G.Productive)
    (s : V) {Qh : G.ProdFun} (hQhp : G.IsProperLaw Qh) (hQhpos : G.IsPositiveLaw Qh)
    (hQhsub : G.IsSubcriticalLaw Qh) (hreach : ∀ R : V, R ∈ Condensation.downClosure G s)
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    VisitKL.treeDivergence G s Qh (G.chart γ G.equalShares) = 0 ↔ γ ∈ G.inferredCharges Qh := by
  have hchart := ChargedChartBijection.chart_mem hprod hγ isShareVector_equalShares
  rw [treeDivergence_eq_zero_iff_of_treeLawVisitation hQhp hQhsub hchart.1 hchart.2.1 s,
    inferredCharges_eq hQhp hQhpos hQhsub]
  change _ ↔ G.IsPositiveCharge γ ∧ G.chart γ G.equalShares = Qh
  constructor
  · intro h
    refine ⟨hγ, ?_⟩
    funext R p
    exact (h R ((treeLawVisitation_pos_iff_mem_downClosure hQhp hQhpos hQhsub s R).2
      (hreach R)) p).symm
  · rintro ⟨-, h⟩ R _ p
    rw [h]

/-- **Charge inference as minimum description length.** On a productive skeleton, at
a proper, strictly positive, subcritical law `Q̂` and a start `s` reaching every rule: when `Q̂` has
an inferred charge, the inferred charges are exactly the positive charges minimising the mean code
length in the code of the equal-share pricing `χ_γ(𝟙)`. -/
theorem setOf_isMin_codeLength_eq_inferredCharges (hprod : G.Productive)
    (s : V) {Qh : G.ProdFun} (hQhp : G.IsProperLaw Qh) (hQhpos : G.IsPositiveLaw Qh)
    (hQhsub : G.IsSubcriticalLaw Qh) (hreach : ∀ R : V, R ∈ Condensation.downClosure G s)
    (hne : (G.inferredCharges Qh).Nonempty) :
    {γ : G.ProdFun | G.IsPositiveCharge γ ∧ ∀ γ' : G.ProdFun, G.IsPositiveCharge γ' →
      ∫ τ, τ.codeLength (G.chart γ G.equalShares) ∂G.derivationMeasure Qh hQhp s ≤
        ∫ τ, τ.codeLength (G.chart γ' G.equalShares) ∂G.derivationMeasure Qh hQhp s} =
      G.inferredCharges Qh := by
  have hchart : ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      G.IsProperLaw (G.chart γ G.equalShares) ∧ G.IsPositiveLaw (G.chart γ G.equalShares) ∧
        G.IsSubcriticalLaw (G.chart γ G.equalShares) :=
    fun γ hγ => ChargedChartBijection.chart_mem hprod hγ isShareVector_equalShares
  have hmean : ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      ∫ τ, τ.codeLength (G.chart γ G.equalShares) ∂G.derivationMeasure Qh hQhp s =
        G.derivationEntropy Qh s + VisitKL.treeDivergence G s Qh (G.chart γ G.equalShares) :=
    fun γ hγ => (integral_codeLength_eq_derivationEntropy_add_treeDivergence hQhp hQhsub
      (hchart γ hγ).2.1 s).2
  have hzero := fun γ (hγ : G.IsPositiveCharge γ) =>
    treeDivergence_chart_equalShares_eq_zero_iff hprod s hQhp hQhpos hQhsub hreach hγ
  have hpos : ∀ γ ∈ G.inferredCharges Qh, G.IsPositiveCharge γ := fun γ hγ => by
    rw [inferredCharges_eq hQhp hQhpos hQhsub] at hγ
    exact hγ.1
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hγ₀pos := hpos γ₀ hγ₀
  have hγ₀zero := (hzero γ₀ hγ₀pos).2 hγ₀
  ext γ
  constructor
  · rintro ⟨hγ, hmin⟩
    have hle := hmin γ₀ hγ₀pos
    rw [hmean γ hγ, hmean γ₀ hγ₀pos, hγ₀zero] at hle
    have hnn := treeDivergence_nonneg hQhp hQhsub (hchart γ hγ).1 (hchart γ hγ).2.1 s
    exact (hzero γ hγ).1 (le_antisymm (by linarith) hnn)
  · intro hγ
    have hγpos := hpos γ hγ
    refine ⟨hγpos, fun γ' hγ' => ?_⟩
    rw [hmean γ hγpos, hmean γ' hγ', (hzero γ hγpos).2 hγ]
    have hnn := treeDivergence_nonneg hQhp hQhsub (hchart γ' hγ').1 (hchart γ' hγ').2.1 s
    linarith

end Skeleton

end PricedGrammars

end ExchangeRate

section CodeLengthOnCharge

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- **A positive charge plus a code length is a positive charge**: for a proper law `Q′` and a
positive charge `γ`, `γ + ℓ_{Q′}` is a positive charge. -/
theorem isPositiveCharge_add_codeStat {Q' : G.ProdFun} (hQ'p : G.IsProperLaw Q') {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) : G.IsPositiveCharge (fun R p => γ R p + G.codeStat Q' R p) :=
  fun R p => add_pos_of_pos_of_nonneg (hγ R p) (LawVisitation.codeStat_nonneg hQ'p R p)

/-- **The cross expected charge at a charge plus a code length**: at proper subcritical rows `Q`,
strictly positive rows `Q′` and a charge `γ`, from `s`, the cross expected charge of `Q` at
`γ + ℓ_{Q′}` is `E_Q[Γ_γ] + H(s) + KL_s(Q ‖ Q′)`. -/
theorem expectedCharge_add_codeStat_eq {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) {Q' : G.ProdFun} (hQ'pos : G.IsPositiveLaw Q')
    (γ : G.ProdFun) :
    G.expectedCharge (fun R p => γ R p + G.codeStat Q' R p) Q s =
      (∫ τ, τ.pathStat γ ∂G.derivationMeasure Q hQp s) +
        G.derivationEntropy Q s + VisitKL.treeDivergence G s Q Q' := by
  obtain ⟨-, hcl⟩ :=
    integral_codeLength_eq_derivationEntropy_add_treeDivergence hQp hsub hQ'pos s
  have hdoor : G.expectedCharge (fun R p => γ R p + G.codeStat Q' R p) Q s =
      G.expectedCharge γ Q s + G.expectedCharge (G.codeStat Q') Q s := by
    have h := congrFun (G.expectedCharge_linear hsub γ (G.codeStat Q') 1 1) s
    simpa using h
  rw [hdoor, expectedCharge_codeStat_eq_integral_codeLength hQp hsub hQ'pos s, hcl,
    ← expectedCharge_eq_integral_pathStat hQp hsub γ s]
  ring

/-- **The divergence is the extra charge of the code on every charge**: at proper subcritical rows
`Q`, strictly positive rows `Q′` and a charge `γ`, from `s`, `KL_s(Q ‖ Q′)` is the cross expected
charge at `γ + ℓ_{Q′}` less that at `γ` less the entropy. -/
theorem treeDivergence_eq_expectedCharge_add_codeStat_sub {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) {Q' : G.ProdFun}
    (hQ'pos : G.IsPositiveLaw Q') (γ : G.ProdFun) :
    VisitKL.treeDivergence G s Q Q' =
      G.expectedCharge (fun R p => γ R p + G.codeStat Q' R p) Q s -
        G.expectedCharge γ Q s - G.derivationEntropy Q s := by
  rw [expectedCharge_add_codeStat_eq hQp hsub s hQ'pos γ,
    expectedCharge_eq_integral_pathStat hQp hsub γ s]
  ring

/-- **Charge inference as minimum description length on the preconditioned support**: on a skeleton,
for a proper subcritical law `Q̂` and a start `s`, write `H` for the preconditioned support, `s'`
for its start and `Q̂_H` for `Q̂` read on `H`, proper rows there. At every positive charge `γ` of
`H` the mean code length of `Q̂_H` in the code of the equal-share pricing `χ^H_γ(𝟙)` is integrable
and equals the entropy plus `KL_{s'}(Q̂_H ‖ χ^H_γ(𝟙))`; the divergence is zero exactly when `γ` is
in the inference cone of `Q̂_H`; and when the cone is nonempty it is the set of positive charges
minimising the mean code length. -/
theorem chargeInference_precondition_supportMask (s : V) {Qh : G.ProdFun}
    (hQhp : G.IsProperLaw Qh) (hQhsub : G.IsSubcriticalLaw Qh)
    (hQs : ((G.maskSub hQhp.support).precondition s).IsProperLaw
      ((G.maskSub hQhp.support).restrictProdFun s
        (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask))) :
    (∀ γ : ((G.maskSub hQhp.support).precondition s).ProdFun,
      ((G.maskSub hQhp.support).precondition s).IsPositiveCharge γ →
      Integrable (fun τ : ((G.maskSub hQhp.support).precondition s).Derivation
          ((G.maskSub hQhp.support).reachStart s) =>
          τ.codeLength (((G.maskSub hQhp.support).precondition s).chart γ
            ((G.maskSub hQhp.support).precondition s).equalShares))
        (((G.maskSub hQhp.support).precondition s).derivationMeasure
          ((G.maskSub hQhp.support).restrictProdFun s
            (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)) hQs
          ((G.maskSub hQhp.support).reachStart s)) ∧
      ∫ τ, τ.codeLength (((G.maskSub hQhp.support).precondition s).chart γ
            ((G.maskSub hQhp.support).precondition s).equalShares)
          ∂((G.maskSub hQhp.support).precondition s).derivationMeasure
            ((G.maskSub hQhp.support).restrictProdFun s
              (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)) hQs
            ((G.maskSub hQhp.support).reachStart s) =
        ((G.maskSub hQhp.support).precondition s).derivationEntropy
            ((G.maskSub hQhp.support).restrictProdFun s
              (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask))
            ((G.maskSub hQhp.support).reachStart s) +
          VisitKL.treeDivergence ((G.maskSub hQhp.support).precondition s)
            ((G.maskSub hQhp.support).reachStart s)
            ((G.maskSub hQhp.support).restrictProdFun s
              (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask))
            (((G.maskSub hQhp.support).precondition s).chart γ
              ((G.maskSub hQhp.support).precondition s).equalShares)) ∧
    (∀ γ : ((G.maskSub hQhp.support).precondition s).ProdFun,
      ((G.maskSub hQhp.support).precondition s).IsPositiveCharge γ →
      (VisitKL.treeDivergence ((G.maskSub hQhp.support).precondition s)
          ((G.maskSub hQhp.support).reachStart s)
          ((G.maskSub hQhp.support).restrictProdFun s
            (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask))
          (((G.maskSub hQhp.support).precondition s).chart γ
            ((G.maskSub hQhp.support).precondition s).equalShares) = 0 ↔
        γ ∈ ((G.maskSub hQhp.support).precondition s).inferredCharges
          ((G.maskSub hQhp.support).restrictProdFun s
            (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)))) ∧
    ((((G.maskSub hQhp.support).precondition s).inferredCharges
        ((G.maskSub hQhp.support).restrictProdFun s
          (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask))).Nonempty →
      {γ : ((G.maskSub hQhp.support).precondition s).ProdFun |
        ((G.maskSub hQhp.support).precondition s).IsPositiveCharge γ ∧
        ∀ γ' : ((G.maskSub hQhp.support).precondition s).ProdFun,
          ((G.maskSub hQhp.support).precondition s).IsPositiveCharge γ' →
          ∫ τ, τ.codeLength (((G.maskSub hQhp.support).precondition s).chart γ
                ((G.maskSub hQhp.support).precondition s).equalShares)
              ∂((G.maskSub hQhp.support).precondition s).derivationMeasure
                ((G.maskSub hQhp.support).restrictProdFun s
                  (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)) hQs
                ((G.maskSub hQhp.support).reachStart s) ≤
            ∫ τ, τ.codeLength (((G.maskSub hQhp.support).precondition s).chart γ'
                ((G.maskSub hQhp.support).precondition s).equalShares)
              ∂((G.maskSub hQhp.support).precondition s).derivationMeasure
                ((G.maskSub hQhp.support).restrictProdFun s
                  (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask)) hQs
                ((G.maskSub hQhp.support).reachStart s)} =
        ((G.maskSub hQhp.support).precondition s).inferredCharges
          ((G.maskSub hQhp.support).restrictProdFun s
            (G.supportRestrict Qh Qh hQhp.isKeptSet_supportMask))) := by
  have hprodH := productive_precondition_supportMask G s hQhp hQhsub
  have hposH := ImportedLaw.isPositiveLaw_restrict_keptSet hQhp.isKeptSet_supportMask s
  have hsubH := ImportedLaw.isSubcriticalLaw_restrict hQhp s hQhsub
  have hpre := isPreconditioned_precondition (G.maskSub hQhp.support) s
  have hallH : ∀ R, R ∈ Condensation.downClosure ((G.maskSub hQhp.support).precondition s)
      ((G.maskSub hQhp.support).reachStart s) := fun R =>
    (Set.ext_iff.1 (coe_downClosure_eq_univ_of_isPreconditioned hpre) R).2 trivial
  exact ⟨fun _ hγ => integral_codeLength_eq_derivationEntropy_add_treeDivergence hQs hsubH
      (ChargedChartBijection.chart_mem hprodH hγ isShareVector_equalShares).2.1 _,
    fun _ hγ => treeDivergence_chart_equalShares_eq_zero_iff hprodH _ hQs hposH hsubH
      hallH hγ,
    fun hne => setOf_isMin_codeLength_eq_inferredCharges hprodH _ hQs hposH hsubH hallH hne⟩

end Skeleton

end PricedGrammars

end CodeLengthOnCharge
