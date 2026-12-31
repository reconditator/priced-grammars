/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.RealSampleMaximum
public import PricedGrammars.Classical.Probability.SlowlyVaryingOccupancy
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.DerivationLaw.SizeLaw.LargestDerivationAnyCriticalClasses
public import PricedGrammars.DerivationLaw.TotalCharge.ChargeConstantOnLaw
import PricedGrammars.Classical.Analysis.PowerScales
import PricedGrammars.Classical.Probability.LogTailOccupancy
import PricedGrammars.Classical.Probability.PowerTailOccupancy
import PricedGrammars.DerivationLaw.TotalCharge.TotalChargeTail
import PricedGrammars.DerivationLaw.Visitation.AdditiveInstances

/-!
# Independent draws from a rule of positive critical height

Let `Q` be a proper law and `R` a rule of critical height `k = h(R) ≥ 1`; put `a = 2^{−k}`. Draw
derivations from `R` independently from the law conditioned on finishing. One critical height
governs three readings of the sample.

* The largest size among `N` draws, over `N ^ {2^k}`, converges in law to the Fréchet law of shape
  `a` with constant `c(R) / Γ(1 − a)`, `c` the size constant. The largest total charge at a
  nonnegative charge `γ` does the same with the charge constant `c^γ(R)`, wherever that is positive.
* The number of distinct derivations among `N` draws is `~ C N / (ln N) ^ a`, in mean and almost
  surely.
* The new-value probability, that the next draw is a derivation not seen before, is
  `~ C / (ln N) ^ a`.

Here `C = c^s(R) / Γ(1 − a) > 0`, `c^s` the charge constant of the surprisal charge
`s(p) = −log Q(p|R)`.

## Main results

* `PricedGrammars.Skeleton.tendsto_rpow_mul_measureReal_pathStat` — the tail of the total charge of
  one draw.
* `PricedGrammars.Skeleton.tendsto_cdf_realSampleMax_pathStat` — the largest total charge, where the
  charge constant is positive.
* `PricedGrammars.Skeleton.tendsto_distinctCount_conditionedDerivPMF`,
  `PricedGrammars.Skeleton.ae_tendsto_distinctCountUpto_conditionedDerivPMF`,
  `PricedGrammars.Skeleton.tendsto_newValueProb_conditionedDerivPMF` — distinct and new derivations.
* `PricedGrammars.Skeleton.draws_of_one_le_criticalHeight` — the largest size, the distinct
  derivations and the next draw in one statement.

## Modeling decisions

* The draws are from `PricedGrammars.Skeleton.conditionedDerivPMF`. At a law that finishes with
  probability one from every rule it is the derivation law,
  `PricedGrammars.Skeleton.conditionedDerivPMF_eq_derivPMFOfConsistent`.
* The largest size is `PricedGrammars.Skeleton.tendsto_cdf_sampleMax_nodeCount_of_criticalHeight`,
  which `PricedGrammars.Skeleton.draws_of_one_le_criticalHeight` repeats beside the others.
* The distinct count is that of derivations, not of the words they derive.
* A rule of positive critical height finishes with positive probability; the statements on one
  reading take `q_R > 0` as an argument, since the law of the draws is formed with it, and
  `PricedGrammars.Skeleton.draws_of_one_le_criticalHeight` proves it.

## Scope

* The law is any proper law on a finite grammar and the rule any rule of critical height at least
  one. At critical height zero the tail of the size is geometric
  (`PricedGrammars.Skeleton.exists_geometric_strataSum_of_criticalHeight_eq_zero`) and none of the
  three limits is stated.
* Nothing is stated here on the number of distinct words, and no rate of convergence is given.

## Tags

sample maximum, Fréchet law, distinct count, new-value probability, missing mass, critical class,
critical height
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.Occupancy Topology
  PricedGrammars.DerivationLaw
open scoped ENNReal

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)

/-- The probability of the derivation `τ` under the law conditioned on finishing is `Q(τ) / q_R`.
Here `Q` is a proper law and `q_R > 0` the finishing probability of `R`. -/
theorem atomMass_conditionedDerivPMF {R : V} (hR : 0 < G.extinctionVector Q R) (τ : G.Derivation R)
    :
    atomMass (G.conditionedDerivPMF Q hQ R hR).toMeasure τ = τ.prob Q / G.extinctionVector Q R := by
  rw [atomMass, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton τ)]
  exact ENNReal.toReal_ofReal (div_nonneg (Derivation.prob_nonneg hQ.1 τ) hR.le)

/-- The probability of a set of derivations under the law conditioned on finishing is the sum of
their probabilities `Q(τ)` over `q_R`. Here `Q` is a proper law and `q_R > 0` the finishing
probability of `R`. -/
theorem measureReal_conditionedDerivPMF {R : V} (hR : 0 < G.extinctionVector Q R)
    (A : G.Derivation R → Prop) [DecidablePred A] :
    (G.conditionedDerivPMF Q hQ R hR).toMeasure.real {τ | A τ} =
      (∑' τ : G.Derivation R, if A τ then τ.prob Q else 0) / G.extinctionVector Q R := by
  rw [← (hasSum_indicator_atomMass (G.conditionedDerivPMF Q hQ R hR).toMeasure {τ | A τ}).tsum_eq,
    ← tsum_div_const]
  refine tsum_congr fun τ => ?_
  rw [Set.indicator_apply, atomMass_conditionedDerivPMF]
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp

/-- A derivation of positive probability has, under the law conditioned on finishing, the
probability `e^{−Γ^s(τ)} / q_R`, `Γ^s(τ)` its total charge at the surprisal charge. Here `Q` is a
proper law and `q_R > 0` the finishing probability of `R`. -/
theorem atomMass_conditionedDerivPMF_eq_exp {R : V} (hR : 0 < G.extinctionVector Q R)
    (τ : G.Derivation R) (hτ : atomMass (G.conditionedDerivPMF Q hQ R hR).toMeasure τ ≠ 0) :
    atomMass (G.conditionedDerivPMF Q hQ R hR).toMeasure τ =
      (G.extinctionVector Q R)⁻¹ * Real.exp (-τ.pathStat (G.codeStat Q)) := by
  rw [atomMass_conditionedDerivPMF] at hτ ⊢
  rw [← prob_eq_exp_neg_pathStat_codeStat hQ τ fun h => hτ (by rw [h, zero_div]), div_eq_inv_mul]

variable [DecidableEq V]

/-- The tail of the total charge of one draw: at a rule of critical height `k ≥ 1` and a charge
`γ ≥ 0`, `x ^ {2^{−k}}` times the probability of a total charge above `x` tends to
`c^γ(R) / Γ(1 − 2^{−k})`. Here `Q` is a proper law, the draw is from `Q` conditioned on finishing
and `c^γ` is the charge constant. -/
theorem tendsto_rpow_mul_measureReal_pathStat {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hk : 1 ≤ G.criticalHeight Q R) (hR : 0 < G.extinctionVector Q R) :
    Tendsto (fun x : ℝ => x ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ *
      (G.conditionedDerivPMF Q hQ R hR).toMeasure.real {τ | x < τ.pathStat γ}) atTop
      (𝓝 (G.chargeConstant Q hQ γ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) := by
  have h := (tendsto_rpow_mul_tail_pathStat hQ hγ hk).div_const (G.extinctionVector Q R)
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hR.ne'] at h
  refine h.congr fun x => ?_
  rw [measureReal_conditionedDerivPMF hQ hR, mul_div_assoc]

/-- `Γ(1 − 2^{−k})` is positive at `k ≥ 1`. -/
theorem _root_.Real.Gamma_one_sub_inv_two_pow_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < Real.Gamma (1 - ((2 : ℝ) ^ k)⁻¹) :=
  Real.Gamma_pos_of_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))))

/-- **The largest total charge among `N` draws**, over `N ^ {2^{h(R)}}`, converges in law to the
Fréchet law of shape `2^{−h(R)}` with constant `c^γ(R) / Γ(1 − 2^{−h(R)})`, at a rule where the
charge constant is positive. Here `Q` is a proper law, `γ` a nonnegative charge, `h(R) ≥ 1` the
critical height of the rule, and the draws are independent, from `Q` conditioned on finishing. -/
theorem tendsto_cdf_realSampleMax_pathStat {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) {R : V}
    (hk : 1 ≤ G.criticalHeight Q R) (hR : 0 < G.extinctionVector Q R)
    (hc : 0 < G.chargeConstant Q hQ γ R) (x : ℝ) :
    Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
        (G.conditionedDerivPMF Q hQ R hR).toMeasure).map fun ω =>
      realSampleMax (fun τ => τ.pathStat γ) N ω / (N : ℝ) ^ (2 ^ G.criticalHeight Q R)) x)
      atTop (𝓝 (cdf (frechetMeasure ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹
        (G.chargeConstant Q hQ γ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) x)) := by
  have h := tendsto_cdf_realSampleMax (G.conditionedDerivPMF Q hQ R hR).toMeasure
    (fun τ => τ.pathStat γ) (by positivity) (div_pos hc (Real.Gamma_one_sub_inv_two_pow_pos hk))
    (tendsto_rpow_mul_measureReal_pathStat hQ hγ hk hR) x
  simpa only [Real.rpow_one_div_inv_two_pow] using h

/-- **The mean number of distinct derivations** among `N` draws:
`𝔼 D(N) · (ln N) ^ {2^{−h(R)}} / N → c^s(R) / Γ(1 − 2^{−h(R)})`, `s` the surprisal charge. Here `Q`
is a proper law, `h(R) ≥ 1` is the critical height of `R` and the draws are independent, from `Q`
conditioned on finishing. -/
theorem tendsto_distinctCount_conditionedDerivPMF {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hR : 0 < G.extinctionVector Q R) :
    Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure)) *
      (Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ / N)) atTop
      (𝓝 (G.chargeConstant Q hQ (G.codeStat Q) R /
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) :=
  tendsto_distinctCount_of_log_tail (by positivity) (inv_pos.2 hR)
    (div_pos (chargeConstant_codeStat_pos hQ hk) (Real.Gamma_one_sub_inv_two_pow_pos hk))
    (atomMass_conditionedDerivPMF_eq_exp hQ hR)
    (tendsto_rpow_mul_measureReal_pathStat hQ (LawVisitation.codeStat_nonneg hQ) hk hR)

/-- **The number of distinct derivations almost surely**: along almost every sequence of draws
`D(N) · (ln N) ^ {2^{−h(R)}} / N → c^s(R) / Γ(1 − 2^{−h(R)})`, `s` the surprisal charge. Here `Q` is
a proper law, `h(R) ≥ 1` is the critical height of `R` and the draws are independent, from `Q`
conditioned on finishing. -/
theorem ae_tendsto_distinctCountUpto_conditionedDerivPMF {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hR : 0 < G.extinctionVector Q R) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
      Tendsto (fun N : ℕ => distinctCountUpto N ω *
        (Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ / N)) atTop
        (𝓝 (G.chargeConstant Q hQ (G.codeStat Q) R /
          Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) :=
  ae_tendsto_distinctCountUpto_of_log_tail (by positivity) (inv_pos.2 hR)
    (div_pos (chargeConstant_codeStat_pos hQ hk) (Real.Gamma_one_sub_inv_two_pow_pos hk))
    (atomMass_conditionedDerivPMF_eq_exp hQ hR)
    (tendsto_rpow_mul_measureReal_pathStat hQ (LawVisitation.codeStat_nonneg hQ) hk hR)

/-- **The new-value probability**: the probability that the draw after the first `N` is a derivation
not seen before, times `(ln N) ^ {2^{−h(R)}}`, tends to `c^s(R) / Γ(1 − 2^{−h(R)})`, `s` the
surprisal charge. Here `Q` is a proper law, `h(R) ≥ 1` is the critical height of `R` and the draws
are independent, from `Q` conditioned on finishing. -/
theorem tendsto_newValueProb_conditionedDerivPMF {R : V} (hk : 1 ≤ G.criticalHeight Q R)
    (hR : 0 < G.extinctionVector Q R) :
    Tendsto (fun N : ℕ => Real.log N ^ ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ *
      newValueProb (G.conditionedDerivPMF Q hQ R hR).toMeasure N) atTop
      (𝓝 (G.chargeConstant Q hQ (G.codeStat Q) R /
        Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹))) :=
  tendsto_newValueProb_of_log_tail (by positivity) (inv_pos.2 hR)
    (div_pos (chargeConstant_codeStat_pos hQ hk) (Real.Gamma_one_sub_inv_two_pow_pos hk))
    (atomMass_conditionedDerivPMF_eq_exp hQ hR)
    (tendsto_rpow_mul_measureReal_pathStat hQ (LawVisitation.codeStat_nonneg hQ) hk hR)

/-- **One critical height, three readings of a sample.** Let `R` be a rule of critical height
`k ≥ 1` at a proper law and `a = 2^{−k}`. There is a constant `C > 0`, `C = c^s(R) / Γ(1 − a)` with
`s` the surprisal charge, such that for independent draws from the law conditioned on finishing: the
largest size among `N`, over `N ^ {2^k}`, converges in law to the Fréchet law of shape `a` with
constant `c(R) / Γ(1 − a) > 0`, `c` the size constant; the number of distinct derivations among `N`
is `~ C N / (ln N) ^ a`, in mean and almost surely; and the next draw is new with probability
`~ C / (ln N) ^ a`. -/
theorem draws_of_one_le_criticalHeight {R : V} (hk : 1 ≤ G.criticalHeight Q R) :
    ∃ hR : 0 < G.extinctionVector Q R, ∃ a C : ℝ, a = ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹ ∧
      C = G.chargeConstant Q hQ (G.codeStat Q) R / Real.Gamma (1 - a) ∧ 0 < C ∧
      0 < G.sizeConstant Q hQ R / Real.Gamma (1 - a) ∧
      (∀ x : ℝ, Tendsto (fun N : ℕ => cdf ((Measure.pi fun _ : Fin N =>
          (G.conditionedDerivPMF Q hQ R hR).toMeasure).map fun ω =>
            (sampleMax nodeCount N ω : ℝ) / (N : ℝ) ^ (2 ^ G.criticalHeight Q R)) x) atTop
        (𝓝 (cdf (frechetMeasure a (G.sizeConstant Q hQ R / Real.Gamma (1 - a))) x))) ∧
      Tendsto (fun N : ℕ => (∫ ω, ((distinctCount ω : ℕ) : ℝ)
          ∂(Measure.pi fun _ : Fin N => (G.conditionedDerivPMF Q hQ R hR).toMeasure)) *
        (Real.log N ^ a / N)) atTop (𝓝 C) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (G.conditionedDerivPMF Q hQ R hR).toMeasure),
        Tendsto (fun N : ℕ => distinctCountUpto N ω * (Real.log N ^ a / N)) atTop (𝓝 C)) ∧
      Tendsto (fun N : ℕ => Real.log N ^ a *
        newValueProb (G.conditionedDerivPMF Q hQ R hR).toMeasure N) atTop (𝓝 C) := by
  have hR := extinctionVector_pos_of_one_le_criticalHeight hQ hk
  have hG := Real.Gamma_one_sub_inv_two_pow_pos hk
  exact ⟨hR, _, _, rfl, rfl, div_pos (chargeConstant_codeStat_pos hQ hk) hG,
    div_pos (sizeConstant_pos hQ R) hG,
    tendsto_cdf_sampleMax_nodeCount_of_criticalHeight hQ hk,
    tendsto_distinctCount_conditionedDerivPMF hQ hk hR,
        ae_tendsto_distinctCountUpto_conditionedDerivPMF hQ hk hR,
    tendsto_newValueProb_conditionedDerivPMF hQ hk hR⟩

end PricedGrammars.Skeleton
