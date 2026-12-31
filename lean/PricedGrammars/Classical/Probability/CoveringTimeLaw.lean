/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProductMeasure
public import PricedGrammars.Classical.Probability.CoveringTime
import PricedGrammars.Classical.Probability.RejectionSamplingLaw

/-!
# The mean covering time under independent draws

Draw `ω 0, ω 1, ω 2, …` independently from a probability measure `P` on `T` and watch a finite
family of measurable events `E i`, `i ∈ s`. The covering time
`ProbabilityTheory.RejectionSampling.coverTime s E ω` is the number of draws spent until every
event of the family has been hit. This file computes its mean: when every event of the family has
positive mass, the mean is finite and equals the inclusion–exclusion sum (the coupon collector's
formula for unequal, overlapping coupons)

  `𝔼[covering time] = Σ_{∅ ≠ B ⊆ s} (−1)^{|B|+1} / P(⋃_{i ∈ B} E i)`.

The route is the tail sum: the mean of an `ℕ∞`-valued variable is `Σ_n Pr(X > n)`; the covering
time exceeds `n` exactly when some event of the family is missed by the first `n` draws; by
inclusion–exclusion and independence that probability is
`Σ_{∅ ≠ B ⊆ s} (−1)^{|B|+1} (1 − P(⋃_{i ∈ B} E i))^n`, and each term sums to a geometric series.

## Main results

* `MeasureTheory.lintegral_enat_eq_tsum_measure_lt` — the tail-sum formula: the lower integral of
  a measurable `ℕ∞`-valued function is `Σ_n μ{n < X}`, for every measure.
* `ProbabilityTheory.RejectionSampling.measureReal_natCast_lt_coverTime` — the tail of the
  covering time, by inclusion–exclusion.
* `ProbabilityTheory.RejectionSampling.hasSum_measureReal_natCast_lt_coverTime` — the tails sum
  to the inclusion–exclusion sum, when every event of the family has positive mass.
* `ProbabilityTheory.RejectionSampling.lintegral_coverTime_ne_top`,
  `ProbabilityTheory.RejectionSampling.toReal_lintegral_coverTime` — the mean covering time is
  finite and equals that sum, under the same positivity.

## Modeling decisions

* **Draws.** The draws are `Measure.infinitePi (fun _ : ℕ => P)`, independent copies of one
  probability measure `P`; the events are measurable sets of a measurable space, with no
  countability assumed.
* **Counted in draws.** The covering time is the one of
  `ProbabilityTheory.RejectionSampling.coverTime`: a family first covered by the draw `ω k` has
  covering time `k + 1`, and the empty family has covering time `0` (its formula is the empty
  sum).
* **Mean as a lower integral; the signed sum in `ℝ`.** The mean is the lower integral of the
  covering time cast to `[0, ∞]`; the inclusion–exclusion sum has signs, so it is stated in `ℝ`,
  for the real part of the mean together with the finiteness of the mean.

## Scope

* The closed form needs every event of the family to have positive mass; the case of a null event is
  not treated here.
* Identically distributed draws only.

## Tags

covering time, coupon collector, inclusion–exclusion, tail sum, independent draws
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

/-- **The tail-sum formula.** The lower integral of a measurable `ℕ∞`-valued function is the sum
over `n` of the measure of the event that it exceeds `n`. -/
theorem MeasureTheory.lintegral_enat_eq_tsum_measure_lt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Ω → ℕ∞} (hX : Measurable X) :
    ∫⁻ ω, (X ω : ℝ≥0∞) ∂μ = ∑' n : ℕ, μ {ω | (n : ℕ∞) < X ω} := by
  have hpt : ∀ x : ℕ∞, (x : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < x then (1 : ℝ≥0∞) else 0 := by
    intro x
    induction x using ENat.recTopCoe with
    | top => simp [ENNReal.tsum_one]
    | coe k =>
      rw [tsum_eq_sum (s := Finset.range k) fun n hn => by
        rw [Finset.mem_range, not_lt] at hn
        rw [if_neg (by exact_mod_cast hn.not_gt)]]
      rw [Finset.sum_congr rfl fun n hn => if_pos (by exact_mod_cast Finset.mem_range.1 hn)]
      simp
  have hset : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < X ω} :=
    fun n => hX (MeasurableSet.of_discrete (s := {x : ℕ∞ | (n : ℕ∞) < x}))
  calc ∫⁻ ω, (X ω : ℝ≥0∞) ∂μ
      = ∫⁻ ω, ∑' n : ℕ, {ω | (n : ℕ∞) < X ω}.indicator 1 ω ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [hpt (X ω)]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    _ = ∑' n : ℕ, μ {ω | (n : ℕ∞) < X ω} := by
        rw [lintegral_tsum fun n => (measurable_one.indicator (hset n)).aemeasurable]
        exact tsum_congr fun n => lintegral_indicator_one (hset n)

namespace ProbabilityTheory.RejectionSampling

variable {T ι : Type*} [MeasurableSpace T] (P : Measure T) [IsProbabilityMeasure P]

/-- **The tail of the covering time, by inclusion–exclusion.** Under independent draws from `P`,
the covering time of a finite family of measurable events exceeds `n` with probability
`Σ_{∅ ≠ B ⊆ s} (−1)^{|B|+1} (1 − P(⋃_{i ∈ B} E i))^n`. -/
theorem measureReal_natCast_lt_coverTime {s : Finset ι} {E : ι → Set T}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => P)).real {ω | (n : ℕ∞) < coverTime s E ω} =
      ∑ B ∈ s.powerset with B.Nonempty,
        (-1 : ℝ) ^ (#B + 1) * (1 - P.real (⋃ i ∈ B, E i)) ^ n := by
  set μ := Measure.infinitePi (fun _ : ℕ => P)
  have hF : ∀ i ∈ s, MeasurableSet {ω : ℕ → T | ∀ j < n, ω j ∉ E i} := by
    intro i hi
    have : {ω : ℕ → T | ∀ j < n, ω j ∉ E i} = ⋂ j ∈ Finset.range n, {ω | ω j ∈ E i}ᶜ := by
      ext ω
      simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun j _ => (measurable_pi_apply j (hE i hi)).compl
  have hset : {ω : ℕ → T | (n : ℕ∞) < coverTime s E ω} =
      ⋃ i ∈ s, {ω : ℕ → T | ∀ j < n, ω j ∉ E i} := by
    ext ω
    simp [natCast_lt_coverTime_iff]
  rw [hset, measureReal_biUnion_eq_sum_powerset hF]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBs : B ⊆ s := Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1
  have hU : MeasurableSet (⋃ i ∈ B, E i) :=
    Finset.measurableSet_biUnion _ fun i hi => hE i (hBs hi)
  have hinter : (⋂ i ∈ B, {ω : ℕ → T | ∀ j < n, ω j ∉ E i}) =
      {ω | ∀ j < n, ω j ∉ ⋃ i ∈ B, E i} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion, not_exists]
    exact ⟨fun h j hj i hi => h i hi j hj, fun h i hi j hj => h j hj i hi⟩
  rw [hinter, measureReal_def, infinitePi_forall_lt_notMem P hU n, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    measureReal_def]

variable {P} in
/-- The union of a nonempty part of a family of events of positive mass has positive real
mass. -/
theorem measureReal_biUnion_pos {s B : Finset ι} {E : ι → Set T} (hpos : ∀ i ∈ s, P (E i) ≠ 0)
    (hBs : B ⊆ s) (hB : B.Nonempty) : 0 < P.real (⋃ i ∈ B, E i) := by
  obtain ⟨i, hi⟩ := hB
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top P _)
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 (hpos i (hBs hi)))
    (measure_mono (Set.subset_biUnion_of_mem (u := E) hi))

/-- **The tails of the covering time sum to the inclusion–exclusion sum.** Under independent
draws from `P`, when every event of the family has positive mass,
`Σ_n Pr(covering time > n) = Σ_{∅ ≠ B ⊆ s} (−1)^{|B|+1} / P(⋃_{i ∈ B} E i)`. -/
theorem hasSum_measureReal_natCast_lt_coverTime {s : Finset ι} {E : ι → Set T}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) (hpos : ∀ i ∈ s, P (E i) ≠ 0) :
    HasSum (fun n : ℕ =>
        (Measure.infinitePi (fun _ : ℕ => P)).real {ω | (n : ℕ∞) < coverTime s E ω})
      (∑ B ∈ s.powerset with B.Nonempty, (-1 : ℝ) ^ (#B + 1) / P.real (⋃ i ∈ B, E i)) := by
  simp only [measureReal_natCast_lt_coverTime P hE]
  refine hasSum_sum fun B hB => ?_
  have hBs : B ⊆ s := Finset.mem_powerset.1 (Finset.mem_filter.1 hB).1
  have hp := measureReal_biUnion_pos hpos hBs (Finset.mem_filter.1 hB).2
  have h1 : P.real (⋃ i ∈ B, E i) ≤ 1 := measureReal_le_one
  have hg := (hasSum_geometric_of_lt_one (sub_nonneg.2 h1) (sub_lt_self 1 hp)).mul_left
    ((-1 : ℝ) ^ (#B + 1))
  rwa [sub_sub_cancel, ← div_eq_mul_inv] at hg

/-- **The mean covering time is finite** under independent draws from `P`, when every event of
the family has positive mass. -/
theorem lintegral_coverTime_ne_top {s : Finset ι} {E : ι → Set T}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) (hpos : ∀ i ∈ s, P (E i) ≠ 0) :
    ∫⁻ ω, (coverTime s E ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => P) ≠ ⊤ := by
  have h := hasSum_measureReal_natCast_lt_coverTime P hE hpos
  rw [lintegral_enat_eq_tsum_measure_lt _ (measurable_coverTime hE)]
  simp only [← ofReal_measureReal (measure_ne_top _ _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) h.summable]
  exact ENNReal.ofReal_ne_top

/-- **The mean covering time is the inclusion–exclusion sum.** Under independent draws from `P`,
when every event of the family has positive mass, the mean number of draws until every event of
the family has been hit is `Σ_{∅ ≠ B ⊆ s} (−1)^{|B|+1} / P(⋃_{i ∈ B} E i)`. -/
theorem toReal_lintegral_coverTime {s : Finset ι} {E : ι → Set T}
    (hE : ∀ i ∈ s, MeasurableSet (E i)) (hpos : ∀ i ∈ s, P (E i) ≠ 0) :
    (∫⁻ ω, (coverTime s E ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ => P)).toReal =
      ∑ B ∈ s.powerset with B.Nonempty, (-1 : ℝ) ^ (#B + 1) / P.real (⋃ i ∈ B, E i) := by
  have h := hasSum_measureReal_natCast_lt_coverTime P hE hpos
  rw [lintegral_enat_eq_tsum_measure_lt _ (measurable_coverTime hE)]
  simp only [← ofReal_measureReal (measure_ne_top _ _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) h.summable, h.tsum_eq,
    ENNReal.toReal_ofReal (h.nonneg fun n => measureReal_nonneg)]

end ProbabilityTheory.RejectionSampling
