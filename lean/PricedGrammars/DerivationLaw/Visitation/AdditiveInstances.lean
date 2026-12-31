/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.Classical.NonnegMatrix.NeumannInverse
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.DerivationLaw.Visitation.LawVisitsBridges

/-!
# The additive contract at its instances

The additive contract says that a statistic summed along a derivation, `X^f = Σ_u f(p_u)`, has
mean `Σ_R v^Q_s(R)·⟨f⟩^Q_R`: the visitation `v^Q_s` of the law times the row means of the scores.
This file reads the contract (`LawVisitation.tsum_prob_mul_pathStat`, nonnegative form, and
`LawVisitation.statMean_eq_sum_visits`, signed form) at the statistics the pricing objects carry:
the charge of a priced grammar, the code-length statistic, the log-ratio statistic, a second
charge read under a law, the code-length charge and the unit charge. The visitation is
always the one visitation `LawVisitation.visits` of the law, read in `ℝ` through
`ENNReal.toReal` only beside a proof that it is finite.

## Main results

* `LawVisitation.solvedCharge_eq_sum_visits_chargePerNode` — on a skeleton, at every
  priced grammar `P`: the visitation of its output is finite, the charge per node is the
  row mean of the charge, and `Γ̄(s) = Σ_R v_s(R)·⟨γ⟩_R`.
* `LawVisitation.drawn_statMean_eq_sum_visits` — on a skeleton, at a priced law (a
  pricing output or the drawn rows of a cut pricing), every real statistic is
  integrable and has mean `Σ_R v_s(R)·⟨f⟩_R`, with `v_s` finite.
* `LawVisitation.tsum_negMulLog_prob_eq_sum_visits` — at every proper law from whose start a
  derivation finishes with probability one: the row mean of the code-length statistic is the
  Shannon entropy of the row, and the entropy series `Σ_τ −Q(τ) ln Q(τ)`, in `[0, ∞]`, is
  `Σ_R v_s(R)·H_R`; at a subcritical law the series is summable and reads the real derivation
  entropy.
* `LawVisitation.treeDivergence_eq_sum_visits_rowKL` — at proper subcritical `P` and strictly
  positive `Q`: `v^P_s` is finite, the divergence series is summable, `KL_R = ⟨lr⟩^P_R` and
  `KL_s(P ‖ Q) = Σ_R v^P_s(R)·KL_R(P ‖ Q)`.
* `LawVisitation.expectedCharge_eq_sum_visits` — at proper subcritical `Q` and every real
  production function `B`: the expected charge of `Q` is `Σ_R v^Q_s(R)·⟨B⟩^Q_R`.
* `LawVisitation.exchangeRate_eq_div_sum_visits` — at proper subcritical `Q`, the exchange rate
  between two real production functions is the ratio of their visit-weighted row means (real
  division, both sides reading `x / 0 = 0` alike).
* `LawVisitation.treeDivergence_eq_sum_visits_codeLength` — at proper subcritical `Q` and strictly
  positive `Q′`: the expected code-length charge is `Σ_R v_s(R)·⟨1 + ℓ_{Q′}⟩_R`, and
  `KL_s(Q ‖ Q′) = Σ_R v_s(R)·(⟨1 + ℓ_{Q′}⟩_R − ⟨𝟙⟩_R − ⟨cl⟩_R)`.
* `LawVisitation.tsum_prob_mul_nodeCount_eq_sum_visits` — on a skeleton, at every
  proper law (no finishing hypothesis): `⟨𝟙⟩_R = 1` and `Σ_τ Q(τ)·|τ| = Σ_R v_s(R)·⟨𝟙⟩_R` in
  `[0, ∞]`.

## Modeling decisions

* **Laws are given by their rows.** Every law here is a proper row assignment; the pricing output
  `P.output` of a priced grammar and the drawn rows of a cut pricing enter only as such rows.
  Nothing here builds or changes a row.
* **Statistics are production functions.** The charge, the code-length statistic
  `Skeleton.codeStat` (`−ln Q(p|R)`, value `0` at a zero entry), the log-ratio statistic
  `Skeleton.logRatioStat`, the code-length charge `Skeleton.codeLengthCharge` and the
  unit charge `Skeleton.unitCharge` are each a real score per production, and their row mean
  is `Skeleton.pricedAvg`.
* **True values before real values.** The entropy and pointing identities are stated in `[0, ∞]`
  over the complete derivations, with no summability assumed. Every headline real identity
  carries the finiteness of the visitation beside it, so its `ENNReal.toReal` reading is
  junk-free.
* **The reading of a law.** `Skeleton.expectedCharge B Q` is the Neumann solve of the mean
  matrix of `Q` against the row means of `B`; under spectral radius below one its series converges,
  and the
  identity reads it entrywise.

## Scope

* The signed identities (charge, mean, divergence, expected charge, exchange rate, code
  length) assume spectral radius below one, directly or through a skeleton at a priced
  law; at a critical law only the nonnegative identities are proved here.
* The entropy identity assumes that a derivation from the start finishes with probability one;
  its value may then be `∞`, and its real reading is proved only at a subcritical law.
* The exchange-rate identity is a statement about real division at every pair of production
  functions; the positivity of its denominator is not proved here.

## Tags

additive statistic, visitation, entropy, divergence, code length, exchange rate, expected size
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace LawVisitation

open Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Row means of the named statistics -/

omit [DecidableEq V] in
/-- At proper rows the code-length statistic is nonnegative. -/
theorem codeStat_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) (p : G.Production R) :
    0 ≤ G.codeStat Q R p := by
  have hle : Q R p ≤ 1 := (hQ.2 R) ▸
    Finset.single_le_sum (fun q _ => hQ.1 R q) (Finset.mem_univ p)
  rw [codeStat_apply]
  exact neg_nonneg.2 (Real.log_nonpos (hQ.1 R p) hle)

omit [DecidableEq V] in
/-- The row mean of the code-length statistic is the Shannon entropy of the row. -/
theorem pricedAvg_codeStat (Q : G.ProdFun) (R : V) :
    G.pricedAvg Q R (G.codeStat Q R) = ∑ p : G.Production R, Real.negMulLog (Q R p) := by
  rw [pricedAvg_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [codeStat_apply, Real.negMulLog]
  ring

omit [DecidableEq V] in
/-- On a skeleton the row mean of the unit charge under proper rows is one. -/
theorem pricedAvg_unitCharge {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) :
    G.pricedAvg Q R (G.unitCharge R) = 1 :=
  G.pricedAvg_const Q R (hQ.2 R) 1

omit [DecidableEq V] in
/-- Read on the productions the first law uses, the row divergence from a strictly positive law
`Q′` is the row mean of the code-length charge `1 + ℓ_{Q′}`, less the row mean of the unit charge,
less the row mean of the first law's own code-length statistic. -/
theorem rowKL_eq_pricedAvg_codeLengthCharge_sub {Q' : G.ProdFun} (hQ' : G.IsPositiveLaw Q')
    (Q : G.ProdFun) (R : V) :
    VisitKL.rowKL G Q Q' R =
      G.pricedAvg Q R (G.codeLengthCharge Q' R) - G.pricedAvg Q R (G.unitCharge R) -
        G.pricedAvg Q R (G.codeStat Q R) := by
  rw [rowKL_eq_pricedAvg_logRatioStat]
  simp only [pricedAvg_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : Q R p = 0
  · simp [h]
  · rw [logRatioStat_apply, codeLengthCharge_apply, codeStat_apply,
      Real.log_div h (hQ' R p).ne']
    simp only [unitCharge]
    ring

/-! ### The expected charge of the law -/

/-- **The law's expected charge is visit-weighted.** At proper subcritical rows `Q`,
every real production function `B` and every start `s`, the expected charge `Γ̄^B_Q` of
`Q` is `Σ_R v^Q_s(R)·⟨B⟩^Q_R`. -/
theorem expectedCharge_eq_sum_visits_pricedAvg {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (B : G.ProdFun) (s : V) :
    G.expectedCharge B Q s = ∑ R : V, (visits Q s R).toReal * G.pricedAvg Q R (B R) := by
  have hsum : ∀ i j, Summable fun k => (G.meanMatrix Q ^ k) i j := fun i j =>
    Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub i j
  rw [expectedCharge, Matrix.neumannSolve_eq_sum_visitation _ hsum s]
  exact Finset.sum_congr rfl fun R _ => by rw [toReal_visits hQ hsub]; rfl

/-! ### The instances -/

/-- **The solved charge is the visit-weighted charge per node.** On a skeleton,
at every priced grammar `P` and every start `s`: the visitation of the output is finite, the
charge per node is the row mean `⟨γ⟩_R` of the charge, and
`Γ̄(s) = Σ_R v_s(R)·⟨γ⟩_R`. -/
theorem solvedCharge_eq_sum_visits_chargePerNode (P :
    G.PricedGrammar) (s : V) :
    (∀ R : V, visits P.output s R ≠ ⊤) ∧
    (∀ R : V, P.chargePerNode R = G.pricedAvg P.output R (P.charge R)) ∧
    P.solvedCharge s =
      ∑ R : V, (visits P.output s R).toReal * G.pricedAvg P.output R (P.charge R) := by
  have hsub := P.isSubcriticalLaw_output
  refine ⟨visits_ne_top P.output_isProperLaw hsub s, fun _ => rfl, ?_⟩
  rw [← P.statMean_charge_eq_solvedCharge_apply s]
  exact (statMean_eq_sum_visits P.output_isProperLaw hsub s P.charge).2

/-- **Every statistic's mean at a priced law.** On a skeleton, at drawn rows
(a pricing output or the drawn rows of a cut pricing), every start `s` and every real
statistic `f`: the visitation is finite, `X^f_s` is integrable under the derivation law from `s`,
and its mean is `Σ_R v_s(R)·⟨f⟩_R`. -/
theorem drawn_statMean_eq_sum_visits {Q : G.ProdFun}
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) (f : G.ProdFun) :
    (∀ R : V, visits Q s R ≠ ⊤) ∧
    Integrable (fun τ : G.Derivation s => τ.pathStat f) (G.derivationMeasure Q hQp s) ∧
    G.statMean Q hQp f s = ∑ R : V, (visits Q s R).toReal * G.pricedAvg Q R (f R) :=
  have hsub := Skeleton.isSubcriticalLaw_of_isDrawnRows hQ
  ⟨visits_ne_top hQp hsub s, statMean_eq_sum_visits hQp hsub s f⟩

/-- **The entropy is visit-weighted.** At every proper law `Q` and every start `s` from which a
derivation finishes with probability one: the row mean of the code-length statistic is the
Shannon entropy `Σ_p −Q(p|R) ln Q(p|R)` of the row, and the entropy series of the law from `s`
is `Σ_τ −Q(τ) ln Q(τ) = Σ_R v_s(R)·⟨cl⟩_R` in `[0, ∞]`. At a subcritical law the series is
moreover summable and its value is the real derivation entropy. -/
theorem tsum_negMulLog_prob_eq_sum_visits {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (hfin : finishProb Q s = 1) :
    (∀ R : V, G.pricedAvg Q R (G.codeStat Q R) = ∑ p : G.Production R, Real.negMulLog (Q R p)) ∧
    ∑' τ : G.Derivation s, ENNReal.ofReal (Real.negMulLog (τ.prob Q)) =
      ∑ R : V, visits Q s R * ENNReal.ofReal (G.pricedAvg Q R (G.codeStat Q R)) ∧
    (G.IsSubcriticalLaw Q →
      Summable (fun τ : G.Derivation s => Real.negMulLog (τ.prob Q)) ∧
      ENNReal.ofReal (G.derivationEntropy Q s) =
        ∑' τ : G.Derivation s, ENNReal.ofReal (Real.negMulLog (τ.prob Q))) := by
  refine ⟨pricedAvg_codeStat Q, ?_, fun hsub => ?_⟩
  · rw [← tsum_prob_mul_pathStat hQ hfin (codeStat_nonneg hQ)]
    refine tsum_congr fun τ => ?_
    by_cases h : τ.prob Q = 0
    · simp [h]
    · rw [pathStat_codeStat Q τ (Derivation.row_ne_zero_of_prob_ne_zero h),
        Derivation.codeLength_eq, ← ENNReal.ofReal_mul (Derivation.prob_nonneg hQ.1 τ),
        Real.negMulLog]
      ring_nf
  · have hsum := EntropyLedger.summable_negMulLog_prob G hQ hsub s
    exact ⟨hsum, ENNReal.ofReal_tsum_of_nonneg (EntropyLedger.negMulLog_prob_nonneg hQ) hsum⟩

/-- **The divergence between two laws is visit-weighted.** At proper subcritical rows `P` and
strictly positive rows `Q`, at every start `s`: `v^P_s` is finite, the derivation divergence
series is summable, the row divergence is the row mean `⟨lr⟩^P_R` of the log-ratio statistic, and
`KL_s(P ‖ Q) = Σ_R v^P_s(R)·KL_R(P ‖ Q)`. -/
theorem treeDivergence_eq_sum_visits_rowKL {P Q : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (hQ : G.IsPositiveLaw Q) (s : V) :
    (∀ R : V, visits P s R ≠ ⊤) ∧
    Summable (fun τ : G.Derivation s =>
      τ.prob P * (Real.log (τ.prob P) - Real.log (τ.prob Q))) ∧
    (∀ R : V, VisitKL.rowKL G P Q R = G.pricedAvg P R (G.logRatioStat P Q R)) ∧
    VisitKL.treeDivergence G s P Q =
      ∑ R : V, (visits P s R).toReal * VisitKL.rowKL G P Q R := by
  refine ⟨visits_ne_top hP hsub s, summable_prob_mul_log_ratio hP hsub hQ s,
    rowKL_eq_pricedAvg_logRatioStat P Q, ?_⟩
  rw [treeDivergence_eq_sum_treeLawVisitation hP hsub hQ s]
  exact Finset.sum_congr rfl fun R _ => by rw [toReal_visits_eq_treeLawVisitation hP hsub]

/-- **The cross expected charges are visit-weighted.** At proper subcritical rows `Q`, every real
production function `B` and every start `s`: `v^Q_s` is finite, the charge per node of `Q`
is the row mean `⟨B⟩^Q_R`, and the expected charge of `Q` is
`Σ_R v^Q_s(R)·⟨B⟩^Q_R`. -/
theorem expectedCharge_eq_sum_visits {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (B : G.ProdFun) (s : V) :
    (∀ R : V, visits Q s R ≠ ⊤) ∧
    (∀ R : V, G.chargePerNode B Q R = G.pricedAvg Q R (B R)) ∧
    G.expectedCharge B Q s = ∑ R : V, (visits Q s R).toReal * G.pricedAvg Q R (B R) :=
  ⟨visits_ne_top hQ hsub s, fun _ => rfl,
    expectedCharge_eq_sum_visits_pricedAvg hQ hsub B s⟩

/-- **The exchange rate is a ratio of visit-weighted row means.** At proper subcritical rows `Q`,
every two real production functions `A`, `B` and every start `s`: `v^Q_s` is finite and
`e_{A→B}(s) = (Σ_R v^Q_s(R)·⟨B⟩^Q_R) / (Σ_R v^Q_s(R)·⟨A⟩^Q_R)`, in real division. -/
theorem exchangeRate_eq_div_sum_visits {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (A B : G.ProdFun) (s : V) :
    (∀ R : V, visits Q s R ≠ ⊤) ∧
    G.exchangeRate Q A B s =
      (∑ R : V, (visits Q s R).toReal * G.pricedAvg Q R (B R)) /
        ∑ R : V, (visits Q s R).toReal * G.pricedAvg Q R (A R) := by
  refine ⟨visits_ne_top hQ hsub s, ?_⟩
  rw [exchangeRate_eq, expectedCharge_eq_sum_visits_pricedAvg hQ hsub,
    expectedCharge_eq_sum_visits_pricedAvg hQ hsub]

/-- **The code length is visit-weighted.** At proper subcritical rows `Q`, strictly positive rows
`Q′` and every start `s`: `v^Q_s` is finite, the expected code-length charge `1 + ℓ_{Q′}` is
`Σ_R v_s(R)·⟨1 + ℓ_{Q′}⟩_R`, and the divergence is
`KL_s(Q ‖ Q′) = Σ_R v_s(R)·(⟨1 + ℓ_{Q′}⟩_R − ⟨𝟙⟩_R − ⟨cl⟩_R)`, with `⟨𝟙⟩_R` the row mean of the unit
charge and `⟨cl⟩_R` that of the code-length statistic of `Q`. -/
theorem treeDivergence_eq_sum_visits_codeLength {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {Q' : G.ProdFun} (hQ' : G.IsPositiveLaw Q') (s : V) :
    (∀ R : V, visits Q s R ≠ ⊤) ∧
    G.expectedCharge (G.codeLengthCharge Q') Q s =
      ∑ R : V, (visits Q s R).toReal * G.pricedAvg Q R (G.codeLengthCharge Q' R) ∧
    VisitKL.treeDivergence G s Q Q' =
      ∑ R : V, (visits Q s R).toReal *
        (G.pricedAvg Q R (G.codeLengthCharge Q' R) - G.pricedAvg Q R (G.unitCharge R) -
          G.pricedAvg Q R (G.codeStat Q R)) := by
  refine ⟨visits_ne_top hQ hsub s, expectedCharge_eq_sum_visits_pricedAvg hQ hsub _ s, ?_⟩
  rw [(treeDivergence_eq_sum_visits_rowKL hQ hsub hQ' s).2.2.2]
  exact Finset.sum_congr rfl fun R _ => by rw [rowKL_eq_pricedAvg_codeLengthCharge_sub hQ']

/-- **Pointing is visitation.** On a skeleton, at every proper law `Q` and every
start `s`, with no finishing hypothesis: the row mean of the unit charge is `1` at every rule,
and the pointed derivations from `s` have total mass `Σ_τ Q(τ)·|τ| = Σ_R v_s(R)·⟨𝟙⟩_R` in
`[0, ∞]`. -/
theorem tsum_prob_mul_nodeCount_eq_sum_visits {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (s : V) :
    (∀ R : V, G.pricedAvg Q R (G.unitCharge R) = 1) ∧
    ∑' τ : G.Derivation s,
        ENNReal.ofReal (τ.prob Q) * (DerivationLaw.nodeCount τ : ℝ≥0∞) =
      ∑ R : V, visits Q s R * ENNReal.ofReal (G.pricedAvg Q R (G.unitCharge R)) := by
  refine ⟨pricedAvg_unitCharge hQ, ?_⟩
  simp only [pricedAvg_unitCharge hQ, ENNReal.ofReal_one, mul_one, visits]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun τ => ?_
  rw [← Finset.mul_sum, ← sum_visitCount_eq_nodeCount τ, Nat.cast_sum]

end LawVisitation

end PricedGrammars
