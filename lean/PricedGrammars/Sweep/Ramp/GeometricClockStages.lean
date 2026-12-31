/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapContract
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.Ramp.SizeCapNestingFinite
import PricedGrammars.Sweep.Ramp.StageSizeFactorMonotone
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The first three stages on the geometric clock

On the geometric clock from one draw the checkpoints read `1, 3, 9, 25`, so the first three stages
draw `3`, `6` and `16` times. This module writes out what each of these stages reads: the expected
hits and the miss probability its history gives an outcome. It also reads the point masses of a ramp
over any history of probability laws, and, on any checkpoints with slack, the law of a stage of the
sweep at which some level qualifies.

## Main results

* `StageClock.geometricCheckpoints_one_three` — the fourth checkpoint is `25`.
* `StageClock.stageDrawCount_geometricCheckpoints_one` — the stages draw `3`, `6`, `16` times.
* `StageClock.earlierStages_geometricCheckpoints_zero`, `…_one`, `…_two` — the draws, the expected
  hits and the miss probability of the history of stages `0`, `1` and `2`.
* `Ramp.exists_truncatedProjection_singleton_eq` — where the base's masses and the history's miss
  probabilities are constant on the truncated size classes, the base charges every outcome, the
  history consists of probability laws and the stage has at least one draw, the ramp at the exact
  measure has point masses `P(τ)·e^{−λ φ(τ)}/Z`, `φ(τ)` the chance that a draw of `τ` repeats.
* `ClassInvariantLaw.eq_of_isMember_truncatedSize_one` — at level `1` the truncated family of a
  probability law is the law alone, when every size is at least `1`.
* `CappedRamp.stageLaws_spec_of_exists` — a stage of the sweep at which some level qualifies, on
  checkpoints with slack: its strength is finite, its law is the ramp at its frontier and strength,
  and at a positive strength its reading is the budget.
* `CappedRamp.exists_isQualifyingLevel_of_isMember_lt` — on finitely many outcomes, a member of the
  family strictly within the budget makes some level qualify, for a base charging every outcome, a
  history of probability laws, a stage of at least one draw and a tolerance `η ≥ 0`.

## Modeling decisions

* The history of a stage is `StageClock.earlierStages`, for any laws in the written-out histories,
  where nothing is assumed about how they were chosen; in `CappedRamp.stageLaws_spec_of_exists` the
  laws are the sweep's own.
* The expected hits and miss probabilities are read in `ℝ`.

## Scope

* The written-out histories are those of the first three stages on the clock
  `StageClock.geometricCheckpoints 1`.

## Tags

sweep, stage, geometric clock, exact measure, ramp, point masses
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace StageClock

/-! ### The clock -/

/-- **The geometric clock from `1` has fourth checkpoint `25 = ⌈9e⌉`.** -/
@[simp]
lemma geometricCheckpoints_one_three : geometricCheckpoints 1 3 = 25 := by
  rw [geometricCheckpoints_eq, roundedCheckpoints_succ,
    ← geometricCheckpoints_eq, geometricCheckpoints_one_two, id,
    Nat.ceil_eq_iff (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  norm_num
  constructor <;> linarith

/-- **The first three stages of the geometric clock from `1` draw `3`, `6` and `16` times.** -/
theorem stageDrawCount_geometricCheckpoints_one :
    stageDrawCount (geometricCheckpoints 1) (geometricCheckpoints 1 (0 + 1)) 0 = 3 ∧
      stageDrawCount (geometricCheckpoints 1) (geometricCheckpoints 1 (1 + 1)) 1 = 6 ∧
      stageDrawCount (geometricCheckpoints 1) (geometricCheckpoints 1 (2 + 1)) 2 = 16 := by
  have hN := isSlackCheckpoints_geometricCheckpoints_one
  refine ⟨?_, ?_, ?_⟩
  · rw [hN.stageDrawCount_zero le_rfl, geometricCheckpoints_one_one]
  · rw [hN.stageDrawCount_succ (k := 0) le_rfl, geometricCheckpoints_one_one,
      geometricCheckpoints_one_two]
  · rw [hN.stageDrawCount_succ (k := 1) le_rfl, geometricCheckpoints_one_two,
      geometricCheckpoints_one_three]

variable {T : Type*} [MeasurableSpace T]

/-- On the geometric clock from `1`, stage `0` has an empty history, for any sequence of stage laws:
no draws, no expected hits and miss probability one. -/
theorem earlierStages_geometricCheckpoints_zero (law : ℕ → ProbabilityMeasure T) :
    (earlierStages (geometricCheckpoints 1) law 0).drawCount = 0 ∧
      ∀ τ, ∑ k ∈ (earlierStages (geometricCheckpoints 1) law 0).stages,
          ((earlierStages (geometricCheckpoints 1) law 0).count k : ℝ) *
            ((earlierStages (geometricCheckpoints 1) law 0).law k {τ}).toReal = 0 ∧
        ((earlierStages (geometricCheckpoints 1) law 0).missProb τ).toReal = 1 := by
  have h : (earlierStages (geometricCheckpoints 1) law 0).stages = ∅ := Finset.univ_eq_empty
  simp [Occupancy.DrawFamily.drawCount, Occupancy.DrawFamily.missProb, h]

/-- **The history of stage `1`**: three draws from stage `0`'s law, on the geometric clock from `1`
and for any sequence of stage laws. -/
theorem earlierStages_geometricCheckpoints_one (law : ℕ → ProbabilityMeasure T) :
    (earlierStages (geometricCheckpoints 1) law 1).drawCount = 3 ∧
      ∀ τ, ∑ k ∈ (earlierStages (geometricCheckpoints 1) law 1).stages,
          ((earlierStages (geometricCheckpoints 1) law 1).count k : ℝ) *
            ((earlierStages (geometricCheckpoints 1) law 1).law k {τ}).toReal =
          3 * ((law 0 : Measure T) {τ}).toReal ∧
        ((earlierStages (geometricCheckpoints 1) law 1).missProb τ).toReal =
          (1 - ((law 0 : Measure T) {τ}).toReal) ^ 3 := by
  have hN := isSlackCheckpoints_geometricCheckpoints_one
  have hs : (earlierStages (geometricCheckpoints 1) law 1).stages = Finset.univ := rfl
  have hc : (earlierStages (geometricCheckpoints 1) law 1).count (0 : Fin 1) = 3 :=
    (hN.stageDrawCount_zero (hN.strictMono.monotone (by norm_num))).trans
      geometricCheckpoints_one_one
  have hl : (earlierStages (geometricCheckpoints 1) law 1).law (0 : Fin 1) = law 0 := rfl
  refine ⟨?_, fun τ => ⟨?_, ?_⟩⟩
  · rw [Occupancy.DrawFamily.drawCount, hs, Fin.sum_univ_one, hc]
  · rw [hs, Fin.sum_univ_one, hc, hl]
    norm_num
  · rw [Occupancy.DrawFamily.missProb, hs, Fin.prod_univ_one, hc, hl, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- **The history of stage `2`**: three draws from stage `0`'s law and six from stage `1`'s, on the
geometric clock from `1` and for any sequence of stage laws. -/
theorem earlierStages_geometricCheckpoints_two (law : ℕ → ProbabilityMeasure T) :
    (earlierStages (geometricCheckpoints 1) law 2).drawCount = 9 ∧
      ∀ τ, ∑ k ∈ (earlierStages (geometricCheckpoints 1) law 2).stages,
          ((earlierStages (geometricCheckpoints 1) law 2).count k : ℝ) *
            ((earlierStages (geometricCheckpoints 1) law 2).law k {τ}).toReal =
          3 * ((law 0 : Measure T) {τ}).toReal + 6 * ((law 1 : Measure T) {τ}).toReal ∧
        ((earlierStages (geometricCheckpoints 1) law 2).missProb τ).toReal =
          (1 - ((law 0 : Measure T) {τ}).toReal) ^ 3 *
            (1 - ((law 1 : Measure T) {τ}).toReal) ^ 6 := by
  have hN := isSlackCheckpoints_geometricCheckpoints_one
  have hs : (earlierStages (geometricCheckpoints 1) law 2).stages = Finset.univ := rfl
  have hc : (earlierStages (geometricCheckpoints 1) law 2).count (0 : Fin 2) = 3 :=
    (hN.stageDrawCount_zero (hN.strictMono.monotone (by norm_num))).trans
      geometricCheckpoints_one_one
  have hc1 : (earlierStages (geometricCheckpoints 1) law 2).count (1 : Fin 2) = 6 := by
    refine (hN.stageDrawCount_succ (k := 0) (hN.strictMono.monotone (by norm_num))).trans ?_
    rw [geometricCheckpoints_one_one, geometricCheckpoints_one_two]
  have hl : (earlierStages (geometricCheckpoints 1) law 2).law (0 : Fin 2) = law 0 := rfl
  have hl1 : (earlierStages (geometricCheckpoints 1) law 2).law (1 : Fin 2) = law 1 := rfl
  refine ⟨?_, fun τ => ⟨?_, ?_⟩⟩
  · rw [Occupancy.DrawFamily.drawCount, hs, Fin.sum_univ_two, hc, hc1]
  · rw [hs, Fin.sum_univ_two, hc, hc1, hl, hl1]
    norm_num
  · rw [Occupancy.DrawFamily.missProb, hs, Fin.prod_univ_two, hc, hc1, hl, hl1, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

end StageClock

namespace Ramp

open Occupancy ClassInvariantLaw

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **The point masses of the ramp at the exact measure.** At a level `J` on whose truncated size
classes the base's point masses and the history's miss probabilities `h` are constant, the ramp at
strength `λ` has, for one normaliser `0 < Z ≤ 1`, the point masses
`Q(τ) = P(τ)·e^{−λ(1 − h(τ)(1 − Q(τ))^{m − 1})}/Z`. Here the base `P` is a probability law charging
every outcome, the laws of the history are probability laws, and the stage has `m ≥ 1` draws. -/
theorem exists_truncatedProjection_singleton_eq (P : ProbabilityMeasure T) (sz : T → ℕ)
    {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ}
    (hm : 1 ≤ m) (lam : ℝ≥0) (J : ℕ) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0)
    (hcls : ∀ τ τ', truncatedSize sz J τ = truncatedSize sz J τ' →
      (P : Measure T) {τ} = (P : Measure T) {τ'} ∧ F.missProb τ = F.missProb τ') :
    ∃ Z : ℝ, 0 < Z ∧ Z ≤ 1 ∧ ∀ τ,
      ((truncatedProjection P sz J exactMeasure F m lam : Measure T) {τ}).toReal =
        ((P : Measure T) {τ}).toReal * Real.exp (-(lam * (1 - (F.missProb τ).toReal *
          (1 - ((truncatedProjection P sz J exactMeasure F m lam : Measure T) {τ}).toReal) ^
            (m - 1)))) / Z := by
  obtain ⟨Z, hZ0, hZ1, hpt, -, -⟩ :=
    exists_normalizer_truncatedProjection P sz exactMeasure hF hm lam J
  refine ⟨Z, hZ0, hZ1, fun τ => ?_⟩
  set Q := truncatedProjection P sz J exactMeasure F m lam
  have hQ : ∀ σ, truncatedSize sz J σ = truncatedSize sz J τ →
      (Q : Measure T) {σ} = (Q : Measure T) {τ} := fun σ hσ => by
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    rw [hpt σ, hpt τ, hσ, (hcls σ τ hσ).1]
  have hg : ∀ σ, truncatedSize sz J σ = truncatedSize sz J τ →
      exactMeasure.grad F m σ ((Q : Measure T) {σ}).toReal =
        1 - (F.missProb τ).toReal * (1 - ((Q : Measure T) {τ}).toReal) ^ (m - 1) := fun σ hσ => by
    rw [grad_exactMeasure, hQ σ hσ, (hcls σ τ hσ).2]
  have hst : staleness (P : Measure T) (truncatedSize sz J) exactMeasure F Q m
      (truncatedSize sz J τ) = ENNReal.ofReal
        (1 - (F.missProb τ).toReal * (1 - ((Q : Measure T) {τ}).toReal) ^ (m - 1)) :=
    le_antisymm (staleness_le_ofReal_of_grad_le _ _ _ _ _ _ _ fun σ hσ => (hg σ hσ).le)
      (ofReal_le_staleness_of_le_grad _ _ _ _ _ _ _
        (fun h => hP τ (measure_mono_null (fun σ hσ => congrArg _ (Set.mem_singleton_iff.1 hσ)) h))
        fun σ hσ => (hg σ hσ).ge)
  have h0 : 0 ≤ 1 - (F.missProb τ).toReal * (1 - ((Q : Measure T) {τ}).toReal) ^ (m - 1) := by
    have h1 := RepeatMeasure.toReal_measure_singleton_le_one (Q : Measure T) τ
    have h2 : (F.missProb τ).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using F.missProb_le_one τ)
    have h3 := pow_le_one₀ (n := m - 1) (sub_nonneg.2 h1)
      (by linarith [ENNReal.toReal_nonneg (a := (Q : Measure T) {τ})])
    have h4 := pow_nonneg (sub_nonneg.2 h1) (m - 1)
    nlinarith [ENNReal.toReal_nonneg (a := F.missProb τ)]
  have := hpt τ
  rwa [hst, ENNReal.toReal_ofReal h0] at this

end Ramp

end PricedGrammars

namespace ClassInvariantLaw

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **At level `1` the truncated family is the base alone**, for a probability base, when every size
is at least `1`: every member of the base's class-invariant family over the sizes truncated at `1`
is the base. -/
theorem eq_of_isMember_truncatedSize_one {P : Measure T} [IsProbabilityMeasure P] {sz : T → ℕ}
    (hsz : ∀ τ, 1 ≤ sz τ) {Q : Measure T} (hQ : IsMember P (truncatedSize sz ((1 : ℕ) : ℕ∞)) Q) :
    Q = P := by
  obtain ⟨f, hf, hZ, hfl⟩ := hQ
  have hQp : IsProbabilityMeasure Q := IsMember.isProbabilityMeasure ⟨f, hf, hZ, hfl⟩
  have hone : ∀ τ, truncatedSize sz ((1 : ℕ) : ℕ∞) τ = 1 := fun τ => by
    rw [truncatedSize_eq, Nat.cast_one]
    exact min_eq_right (by exact_mod_cast hsz τ)
  set c := (classNormalizer P (truncatedSize sz ((1 : ℕ) : ℕ∞)) f)⁻¹ * (f 1 : ℝ≥0∞)
  have hpt : ∀ A : Set T, Q A = c * P A := fun A => by
    rw [← Measure.tsum_indicator_apply_singleton Q A MeasurableSet.of_discrete,
      ← Measure.tsum_indicator_apply_singleton P A MeasurableSet.of_discrete,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    by_cases hτ : τ ∈ A
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ, hfl, factorLaw_singleton, hone,
        mul_assoc]
    · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, mul_zero]
  have hc : c = 1 := by simpa using (hpt Set.univ).symm
  ext A _
  rw [hpt A, hc, one_mul]

end ClassInvariantLaw

namespace PricedGrammars.CappedRamp

open Ramp Occupancy ClassInvariantLaw StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **A stage at which some level qualifies**: its strength is finite, its law is the ramp truncated
at its frontier at that strength, that law reads at most the budget, and exactly the budget when the
strength is positive. Here the base is a probability law, the stage laws are those of the sweep at
any ratio cap, and the checkpoints have slack. -/
theorem stageLaws_spec_of_exists (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {δ η : ℝ} {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) (k : ℕ)
    (h : ∃ J, IsQualifyingLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) k)
      (stageDrawCount N (N (k + 1)) k) J) :
    stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) k ≠ ⊤ ∧
      stageLaws C P sz R δ η N k = truncatedProjection P sz
        (stageFrontier C P sz R δ η N (stageLaws C P sz R δ η N) k) R
        (earlierStages N (stageLaws C P sz R δ η N) k) (stageDrawCount N (N (k + 1)) k)
        (stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) k).toNNReal ∧
      R.reading (earlierStages N (stageLaws C P sz R δ η N) k) (stageLaws C P sz R δ η N k)
        (stageDrawCount N (N (k + 1)) k) ≤ δ ∧
      (0 < stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) k →
        R.reading (earlierStages N (stageLaws C P sz R δ η N) k) (stageLaws C P sz R δ η N k)
          (stageDrawCount N (N (k + 1)) k) = δ) := by
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) k).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) k i
  have hm := hN.stageDrawCount_pos k
  have hs := (truncationLevel_spec C P sz R δ η _ _ h).1.2.2.1
  have hlaw := stageLaws_eq_of_exists C P sz R k h
  refine ⟨hs, hlaw, ?_, fun hpos => ?_⟩
  · exact (congrArg (fun μ : ProbabilityMeasure T => R.reading
      (earlierStages N (stageLaws C P sz R δ η N) k) (μ : Measure T)
        (stageDrawCount N (N (k + 1)) k)) hlaw).trans_le (isLeast_leastStrength P sz _ R hF hm hs).1
  · exact (congrArg (fun μ : ProbabilityMeasure T => R.reading
      (earlierStages N (stageLaws C P sz R δ η N) k) (μ : Measure T)
        (stageDrawCount N (N (k + 1)) k)) hlaw).trans
          (reading_truncatedProjection_eq_of_leastStrength_pos P sz _ R hF hm hs hpos)

/-- **On finitely many outcomes a member strictly within the budget makes some level qualify**, at
every tolerance `η ≥ 0` (a base charging every outcome, a history of probability laws, a stage of at
least one draw). -/
theorem exists_isQualifyingLevel_of_isMember_lt [Finite T] (C : RatioCap T)
    (P : ProbabilityMeasure T) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (R : RepeatMeasure T) {κ : Type*} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ η : ℝ}
    (hη : 0 ≤ η) {Q : Measure T} (hQ : IsMember (P : Measure T) sz Q)
    (hlt : R.reading F Q m < δ) : ∃ J, IsQualifyingLevel C P sz R δ η F m J := by
  by_contra hno
  exact absurd (le_reading_of_isClosureMember_of_not_exists C P hP sz R hF hm hη hno
    hQ.isClosureMember) (not_le.2 hlt)

end PricedGrammars.CappedRamp
