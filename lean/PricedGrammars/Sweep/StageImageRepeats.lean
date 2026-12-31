/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.RepeatMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.ImageLawDiscovery
import PricedGrammars.Sweep.StageDiscoveryRate

/-!
# Repeats of a staged run read through a map

A staged run draws independently on a countable set `T`, the draw of index `i` from the law of
its stage (`StageClock.sweepMeasure`). Send every draw through a fixed map `f : T → Y`. A draw
whose image repeats an earlier image may have a new outcome, but a draw whose outcome repeats an
earlier outcome always repeats its image. So the run's image repeats at least as often as the run
itself: run by run the image's distinct count `U^f(M)` is at most the run's `U(M)`, and the
expected repeat fraction `1 − E[U^f(M)]/M` of the images is at least the run's
`rep(M) = 1 − E[U(M)]/M`. The same holds stage by stage: the new images a stage brings are at
most the new outcomes it brings.

The other direction needs a bound on the fibres. If at most `K` points of positive mass under some
stage law share an image, then almost surely `U(M) ≤ K·U^f(M)`, and a run whose repeat fraction is
at most `δ` has an image repeat fraction at most `1 − (1 − δ)/K`; a run read within the budget `δ`
by a repeat measure is such a run. The bound on the fibres cannot be dropped:
`ImageRepeatsWitness` sends a run with no repeats to one point.

## Main results

* `StageClock.repeatFraction_le_one_sub_integral_distinctCountUpto_comp` — the floor
  `rep(M) ≤ 1 − E[U^f(M)]/M`, for every staged run and every map `f : T → Y` into any type.
* `StageClock.integral_sub_distinctCountUpto_comp_le` — the floor by stage:
  `E U^f(b) − E U^f(a) ≤ E U(b) − E U(a)` for `a ≤ b`.
* `StageClock.ae_distinctCountUpto_le_mul_comp` — with at most `K` points of positive mass under
  some stage law in every fibre, almost surely `U(M) ≤ K·U^f(M)`.
* `StageClock.one_sub_integral_distinctCountUpto_comp_le_of_boundedFibers` — the ceiling: under
  the same bound on the fibres, `rep(M) ≤ δ` gives `1 − E[U^f(M)]/M ≤ 1 − (1 − δ)/K`.
* `StageClock.one_sub_integral_distinctCountUpto_comp_le_of_runReading_le` — the ceiling at a
  run of `M ≥ 1` draws read within `δ` by a repeat measure.
* `StageClock.sweepMeasure_map`, `StageClock.integral_distinctCountUpto_map` — for `Y` countable
  with measurable singletons, the run of the image laws is the image of the run, and its expected
  distinct count is `E[U^f(M)]`.
* `StageClock.repeatFraction_le_repeatFraction_map`,
  `StageClock.repeatFraction_map_le_of_boundedFibers` — the floor and the ceiling stated with the
  repeat fraction of the run of the image laws, for `Y` countable with measurable singletons.

## Modeling decisions

* **The run.** `T` is countable with measurable singletons, the standing setting of
  `StageClock.runDrawFamily`; the stage laws are any probability laws and the checkpoints any
  sequence, so no phase, charge or grammar enters.
* **The image repeat fraction without a law on `Y`.** `1 − E[U^f(M)]/M` is read under the run's
  own law `StageClock.sweepMeasure`, so `Y` needs no σ-algebra and no countability. Where `Y` is
  countable with measurable singletons the image laws form a run of their own, and
  `StageClock.integral_distinctCountUpto_map` identifies the two readings.
* **A map reads a law; nothing is installed.** Every law here is a stage law of the run or its
  image under `f`; no law is formed from another by any other operation.
* **The bound on the fibres** counts only points of positive mass under some stage law: points
  that no stage draws do not count. It is
  `ProbabilityTheory.Occupancy.BoundedFibers f (Measure.sum law) K` written out.
* **Junk values.** At `M = 0` every repeat fraction is `1` (`x / 0 = 0`); at `K = 0` the ceiling
  reads `1`. Both theorems hold there as stated.

## Scope

* The floor needs nothing; the ceiling needs the bound on the fibres, and it cannot be dropped
  (`ImageRepeatsWitness.not_ceiling_const`). The ceiling is attained at `K = M` on a run with no
  repeats, by a map that sends its first `M` draws to one point
  (`ImageRepeatsWitness.ceiling_attained`).
* Expected repeat fractions at a fixed number of draws; no limit in `M` is taken, and the
  repeat measure of the run is read only through
  `StageClock.mul_le_integral_distinctCountUpto_of_runReading_le`.

## Tags

repeat fraction, distinct count, staged run, image, fibre
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ProbabilityTheory.Occupancy

end ProbabilityTheory.Occupancy

namespace PricedGrammars.StageClock

open ProbabilityTheory.Occupancy

section AnyImage

variable {T Y : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **Every draw of the run has positive mass under its stage law**, almost surely. -/
theorem ae_stageLawAt_singleton_ne_zero (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) :
    ∀ᵐ ω ∂sweepMeasure N law, ∀ i, (stageLawAt N law i : Measure T) {ω i} ≠ 0 := by
  rw [ae_all_iff]
  intro i
  set μ : Measure T := (stageLawAt N law i : Measure T)
  have hnull : μ {x | μ {x} = 0} = 0 := by
    rw [← Set.biUnion_of_singleton {x | μ {x} = 0}]
    exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun x hx ↦ hx
  have hmeas : MeasurableSet {x | μ {x} = 0} := (Set.to_countable _).measurableSet
  have hmap := Measure.infinitePi_map_eval (fun i ↦ (stageLawAt N law i : Measure T)) i
  rw [sweepMeasure_eq, ae_iff]
  have : {ω : ℕ → T | ¬ μ {ω i} ≠ 0} = (fun ω ↦ ω i) ⁻¹' {x | μ {x} = 0} := by
    ext ω
    simp
  rw [this, ← Measure.map_apply (measurable_pi_apply i) hmeas, hmap]
  exact hnull

/-- The distinct count of the images of the first `M` draws is integrable under the run's law,
for a map into any type. -/
theorem integrable_distinctCountUpto_comp (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (f : T → Y) (M : ℕ) :
    Integrable (fun ω ↦ distinctCountUpto M (f ∘ ω)) (sweepMeasure N law) := by
  have hmeas : Measurable fun ω : ℕ → T ↦ distinctCountUpto M (f ∘ ω) :=
    (measurable_of_countable fun x : Fin M → T ↦ ((distinctCount (f ∘ x) : ℕ) : ℝ)).comp
      (measurable_prefixSample M)
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (distinctCountUpto_nonneg M _)]
  exact (distinctCountUpto_comp_le f M ω).trans (distinctCountUpto_le M ω)

/-- **The floor**: the expected fraction of the first `M` draws whose image repeats an earlier
image is at least the run's repeat fraction, for every map. -/
theorem repeatFraction_le_one_sub_integral_distinctCountUpto_comp (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure T) (f : T → Y) (M : ℕ) :
    (runDrawFamily N law M).repeatFraction ≤
      1 - (∫ ω, distinctCountUpto M (f ∘ ω) ∂sweepMeasure N law) / M := by
  rw [repeatFraction_runDrawFamily]
  have hle : ∫ ω, distinctCountUpto M (f ∘ ω) ∂sweepMeasure N law ≤
      ∫ ω, distinctCountUpto M ω ∂sweepMeasure N law :=
    integral_mono (integrable_distinctCountUpto_comp N law f M)
      (integrable_distinctCountUpto N law M) fun ω ↦ distinctCountUpto_comp_le f M ω
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  gcongr

/-- **The floor by stage**: for `a ≤ b`, the draws `a, …, b − 1` bring in expectation at most as
many new images as new outcomes. -/
theorem integral_sub_distinctCountUpto_comp_le (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (f : T → Y) {a b : ℕ} (hab : a ≤ b) :
    (∫ ω, distinctCountUpto b (f ∘ ω) ∂sweepMeasure N law) -
        ∫ ω, distinctCountUpto a (f ∘ ω) ∂sweepMeasure N law ≤
      (∫ ω, distinctCountUpto b ω ∂sweepMeasure N law) -
        ∫ ω, distinctCountUpto a ω ∂sweepMeasure N law := by
  rw [← integral_sub (integrable_distinctCountUpto_comp N law f b)
      (integrable_distinctCountUpto_comp N law f a),
    ← integral_sub (integrable_distinctCountUpto N law b) (integrable_distinctCountUpto N law a)]
  exact integral_mono ((integrable_distinctCountUpto_comp N law f b).sub
      (integrable_distinctCountUpto_comp N law f a))
    ((integrable_distinctCountUpto N law b).sub (integrable_distinctCountUpto N law a))
    fun ω ↦ distinctCountUpto_comp_sub_le f hab ω

/-- **Bounded fibres bound the distinct count by the image's**: if at most `K` points of positive
mass under some stage law share an image, then almost surely `U(M) ≤ K·U^f(M)`, `U(M)` the distinct
count of the first `M` draws and `U^f(M)` that of their images under `f`. -/
theorem ae_distinctCountUpto_le_mul_comp (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (f : T → Y) (K : ℕ)
    (hK : ∀ y, (f ⁻¹' {y} ∩ {x | ∃ j, (law j : Measure T) {x} ≠ 0}).encard ≤ K) (M : ℕ) :
    ∀ᵐ ω ∂sweepMeasure N law, distinctCountUpto M ω ≤ K * distinctCountUpto M (f ∘ ω) := by
  set μ : Measure T := Measure.sum fun j ↦ (law j : Measure T)
  have hμ : ∀ x, μ {x} ≠ 0 ↔ ∃ j, (law j : Measure T) {x} ≠ 0 := by
    intro x
    simp [μ, Measure.sum_apply _ (measurableSet_singleton x), ENNReal.tsum_eq_zero]
  have hB : BoundedFibers f μ K := by
    intro y
    have : {x | μ {x} ≠ 0} = {x | ∃ j, (law j : Measure T) {x} ≠ 0} := by
      ext x
      exact hμ x
    rw [this]
    exact hK y
  filter_upwards [ae_stageLawAt_singleton_ne_zero N law] with ω hω
  have h := hB.distinctCount_le_mul (prefixSample M ω) (fun i ↦ (hμ _).2 ⟨stageOf N i, hω i⟩)
  unfold distinctCountUpto
  exact_mod_cast h

/-- **The ceiling at bounded fibres**: if at most `K` points of positive mass under some stage law
share an image, a run whose first `M` draws have repeat fraction at most `δ` has an image repeat
fraction at most `1 − (1 − δ)/K`. Here the image repeat fraction is `1 − E[U^f(M)]/M`, `U^f(M)` the
distinct count of the images under `f` of the first `M` draws. -/
theorem one_sub_integral_distinctCountUpto_comp_le_of_boundedFibers (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure T) (f : T → Y) (K : ℕ)
    (hK : ∀ y, (f ⁻¹' {y} ∩ {x | ∃ j, (law j : Measure T) {x} ≠ 0}).encard ≤ K)
    (M : ℕ) {δ : ℝ} (hδ : (runDrawFamily N law M).repeatFraction ≤ δ) :
    1 - (∫ ω, distinctCountUpto M (f ∘ ω) ∂sweepMeasure N law) / M ≤ 1 - (1 - δ) / K := by
  rw [repeatFraction_runDrawFamily] at hδ
  set A := ∫ ω, distinctCountUpto M ω ∂sweepMeasure N law
  set B := ∫ ω, distinctCountUpto M (f ∘ ω) ∂sweepMeasure N law
  have hB0 : 0 ≤ B := integral_nonneg fun ω ↦ distinctCountUpto_nonneg M _
  have hAB : A ≤ K * B := by
    rw [← integral_const_mul]
    exact integral_mono_ae (integrable_distinctCountUpto N law M)
      ((integrable_distinctCountUpto_comp N law f M).const_mul _)
      (ae_distinctCountUpto_le_mul_comp N law f K hK M)
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp only [Nat.cast_zero, div_zero, sub_zero, tsub_le_iff_right, le_add_iff_nonneg_right]
    positivity
  have hK' : (0 : ℝ) < K := by exact_mod_cast hKpos
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [CharP.cast_eq_zero, div_zero, sub_zero] at hδ ⊢
    have : (1 - δ) / K ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hK'.le
    linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (1 - δ) * M ≤ A := by
    have : 1 - δ ≤ A / M := by linarith
    rwa [le_div_iff₀ hM'] at this
  have h2 : (1 - δ) / K ≤ B / M := by
    rw [div_le_div_iff₀ hK' hM']
    nlinarith
  linarith

/-- **The ceiling at a run read within a budget**: if at most `K` points of positive mass under some
stage law share an image, a run of `M ≥ 1` draws read within `δ` by a repeat measure has an image
repeat fraction at most `1 − (1 − δ)/K`. Here the image repeat fraction is `1 − E[U^f(M)]/M`,
`U^f(M)` the distinct count of the images under `f` of the first `M` draws. -/
theorem one_sub_integral_distinctCountUpto_comp_le_of_runReading_le (N : ℕ → ℕ)
    (law : ℕ → ProbabilityMeasure T) (f : T → Y) (K : ℕ)
    (hK : ∀ y, (f ⁻¹' {y} ∩ {x | ∃ j, (law j : Measure T) {x} ≠ 0}).encard ≤ K)
    (R : RepeatMeasure T) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (h : R.runReading (runDrawFamily N law M) ≤ δ) :
    1 - (∫ ω, distinctCountUpto M (f ∘ ω) ∂sweepMeasure N law) / M ≤ 1 - (1 - δ) / K := by
  refine one_sub_integral_distinctCountUpto_comp_le_of_boundedFibers N law f K hK M ?_
  have h1 := mul_le_integral_distinctCountUpto_of_runReading_le N law R hM h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [repeatFraction_runDrawFamily, sub_le_comm, le_div_iff₀ hM']
  exact h1

end AnyImage

section CountableImage

variable {T Y : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]

omit [MeasurableSingletonClass Y] [Countable Y] in
/-- **The run of the image laws is the image of the run**: drawing each stage from the image law
of its stage law gives the law of the sequence of images. -/
theorem sweepMeasure_map (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (f : T → Y) :
    sweepMeasure N (fun j ↦ (law j).map (measurable_of_countable f).aemeasurable) =
      (sweepMeasure N law).map (fun ω i ↦ f (ω i)) := by
  rw [sweepMeasure_eq, sweepMeasure_eq,
    Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable f)]
  rfl

/-- The expected distinct count of the run of the image laws is the expected distinct count of
the images of the run. -/
theorem integral_distinctCountUpto_map (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (f : T → Y) (M : ℕ) :
    ∫ ω, distinctCountUpto M ω
        ∂sweepMeasure N (fun j ↦ (law j).map (measurable_of_countable f).aemeasurable) =
      ∫ ω, distinctCountUpto M (f ∘ ω) ∂sweepMeasure N law := by
  have h := (integrable_distinctCountUpto N
    (fun j ↦ (law j).map (measurable_of_countable f).aemeasurable) M).aestronglyMeasurable
  rw [sweepMeasure_map] at h ⊢
  rw [integral_map]
  · rfl
  · exact (measurable_pi_lambda _ fun i ↦ (measurable_of_countable f).comp
      (measurable_pi_apply i)).aemeasurable
  · exact h

/-- **The floor, at the run of the image laws**: its repeat fraction is at least the run's. -/
theorem repeatFraction_le_repeatFraction_map (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (f : T → Y) (M : ℕ) :
    (runDrawFamily N law M).repeatFraction ≤
      (runDrawFamily N (fun j ↦ (law j).map (measurable_of_countable f).aemeasurable)
        M).repeatFraction := by
  rw [repeatFraction_runDrawFamily N (fun j ↦ (law j).map (measurable_of_countable f).aemeasurable),
    integral_distinctCountUpto_map]
  exact repeatFraction_le_one_sub_integral_distinctCountUpto_comp N law f M

/-- **The ceiling, at the run of the image laws**: if at most `K` points of positive mass under
some stage law share an image, a run whose repeat fraction is at most `δ` gives a run of image
laws whose repeat fraction is at most `1 − (1 − δ)/K`. -/
theorem repeatFraction_map_le_of_boundedFibers (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (f : T → Y) (K : ℕ)
    (hK : ∀ y, (f ⁻¹' {y} ∩ {x | ∃ j, (law j : Measure T) {x} ≠ 0}).encard ≤ K)
    (M : ℕ) {δ : ℝ} (hδ : (runDrawFamily N law M).repeatFraction ≤ δ) :
    (runDrawFamily N (fun j ↦ (law j).map (measurable_of_countable f).aemeasurable)
      M).repeatFraction ≤ 1 - (1 - δ) / K := by
  rw [repeatFraction_runDrawFamily N (fun j ↦ (law j).map (measurable_of_countable f).aemeasurable),
    integral_distinctCountUpto_map]
  exact one_sub_integral_distinctCountUpto_comp_le_of_boundedFibers N law f K hK M hδ

end CountableImage

end PricedGrammars.StageClock
