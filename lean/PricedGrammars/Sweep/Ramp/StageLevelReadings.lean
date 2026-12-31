/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapContract
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.Ramp.SizeCapNestingFinite
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# Reading a stage of the sweep level by level

To follow the sweep by hand on one grammar, one needs members of a size family with prescribed
masses, the stages the base already serves, and a reason for a level not to qualify. This module
gives the three.

## Main results

* `ClassInvariantLaw.exists_isMember_truncatedSize_of_hasSum` — a positive factor of the size,
  constant from `J` on, whose masses `P(τ)·f(|τ|)` against a probability base `P` sum to `1`, is the
  factor of a member of the family truncated at `J`.
* `ClassInvariantLaw.exists_isClosureMember_of_hasSum` — the same for a nonnegative factor and the
  closure of the family.
* `CappedRamp.stage_eq_base_of_reading_le` — where the base reads within the budget and the
  history's density ratios at or beyond some level `J ≥ 1` are finite, on a clock with slack and at
  a nonnegative tolerance, the stage's strength is zero and its law is the base.
* `CappedRamp.two_mul_le_stageGap` — the truncation gap of a level, read at the level's certificate
  where that is finite, is at least `2λ(N − 1)·P(τ₀)`, `N` the draws of the run and `τ₀` any outcome
  of size at or beyond the level, over a history of probability laws at a stage of at least one
  draw.

## Modeling decisions

* Factors are real functions of the size; the masses are read in `ℝ`.
* The stages are those of `CappedRamp.stageLaws` at any ratio cap.

## Scope

* The lower bound on the gap keeps its linear term only.

## Tags

sweep, stage, frontier, truncation gap, size family
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace ClassInvariantLaw

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

omit [Countable T] in
/-- **The law with a normalised factor**: a nonnegative factor `f` of the size whose masses
`P(τ)·f(|τ|)` against a probability base `P` sum to `1` has normaliser `1`, and its law has those
point masses. -/
lemma factorLaw_of_hasSum (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hsum : HasSum (fun τ => (P {τ}).toReal * f (sz τ)) 1) :
    classNormalizer P sz (fun n => (f n).toNNReal) = 1 ∧
      ∀ τ, (factorLaw P sz (fun n => (f n).toNNReal) {τ}).toReal =
        (P {τ}).toReal * f (sz τ) := by
  have hZ : classNormalizer P sz (fun n => (f n).toNNReal) = 1 := by
    rw [classNormalizer_eq, ← ENNReal.ofReal_one, ← hsum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun τ => mul_nonneg ENNReal.toReal_nonneg (hf _))
        hsum.summable]
    refine tsum_congr fun τ => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
      mul_comm]
    rfl
  refine ⟨hZ, fun τ => ?_⟩
  rw [factorLaw_singleton, hZ, inv_one, one_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (hf _), mul_comm]

/-- **A member with prescribed masses**: a positive factor `f` of the size, constant from `J` on,
whose masses `P(τ)·f(|τ|)` against a probability base `P` sum to `1`, is the factor of a member of
the family truncated at `J`. -/
theorem exists_isMember_truncatedSize_of_hasSum (P : Measure T) [IsProbabilityMeasure P]
    (sz : T → ℕ) (J : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 < f n) (hJ : ∀ n, J ≤ n → f n = f J)
    (hsum : HasSum (fun τ => (P {τ}).toReal * f (sz τ)) 1) :
    ∃ Q : Measure T, IsProbabilityMeasure Q ∧ IsMember P (truncatedSize sz J) Q ∧
      ∀ τ, (Q {τ}).toReal = (P {τ}).toReal * f (sz τ) := by
  obtain ⟨hZ, hpt⟩ := factorLaw_of_hasSum P sz (fun n => (hf n).le) hsum
  have hQ : IsMember P (truncatedSize sz J) (factorLaw P sz fun n => (f n).toNNReal) :=
    (isMember_truncatedSize_iff P sz J _).2 ⟨_, fun n => Real.toNNReal_pos.2 (hf n),
      fun n hn => by rw [hJ n hn], by rw [hZ]; exact ENNReal.one_ne_top, rfl⟩
  exact ⟨_, hQ.isProbabilityMeasure, hQ, hpt⟩

/-- **A member of the closure with prescribed masses**: a nonnegative factor `f` of the size whose
masses `P(τ)·f(|τ|)` against a probability base `P` sum to `1` is the factor of a member of the
closure of the family. -/
theorem exists_isClosureMember_of_hasSum (P : Measure T) [IsProbabilityMeasure P]
    (sz : T → ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hsum : HasSum (fun τ => (P {τ}).toReal * f (sz τ)) 1) :
    ∃ Q : Measure T, IsProbabilityMeasure Q ∧ IsClosureMember P sz Q ∧
      ∀ τ, (Q {τ}).toReal = (P {τ}).toReal * f (sz τ) := by
  obtain ⟨hZ, hpt⟩ := factorLaw_of_hasSum P sz hf hsum
  have hQ : IsClosureMember P sz (factorLaw P sz fun n => (f n).toNNReal) :=
    ⟨_, by rw [hZ]; exact one_ne_zero, by rw [hZ]; exact ENNReal.one_ne_top, rfl⟩
  exact ⟨_, hQ.isProbabilityMeasure, hQ, hpt⟩

end ClassInvariantLaw

namespace PricedGrammars.CappedRamp

open Ramp Occupancy ClassInvariantLaw StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **A stage the base already serves.** On a clock with slack, at any ratio cap and over any repeat
measure, where the base reads at most the budget and the history's density ratios at or beyond some
level `J ≥ 1` are finite, at every tolerance `η ≥ 0` the stage's strength is zero and its law is the
base. -/
theorem stage_eq_base_of_reading_le (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {δ η : ℝ} {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (hη : 0 ≤ η) (k : ℕ) {J : ℕ} (hJ : 1 ≤ J)
    (hK : ∀ i ∈ (earlierStages N (stageLaws C P sz R δ η N) k).stages,
      tailDensityRatio ((earlierStages N (stageLaws C P sz R δ η N) k).law i) (P : Measure T) sz J ≠
        ⊤)
    (hb : R.reading (earlierStages N (stageLaws C P sz R δ η N) k) (P : Measure T)
      (stageDrawCount N (N (k + 1)) k) ≤ δ) :
    stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) k = 0 ∧
      stageLaws C P sz R δ η N k = P := by
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) k).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) k i
  have hm := hN.stageDrawCount_pos k
  have h0 : ∀ J : ℕ∞, leastStrength P sz J R
      (earlierStages N (stageLaws C P sz R δ η N) k) (stageDrawCount N (N (k + 1)) k) δ = 0 :=
    fun J => (leastStrength_eq_zero_iff P sz J R hF hm).2 hb
  have hq : ∃ J, IsQualifyingLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) k)
      (stageDrawCount N (N (k + 1)) k) J := by
    refine ⟨J, hJ, ⟨P, isMember_self _ _, hb⟩, by rw [h0]; exact ENNReal.zero_ne_top,
      sharpTailBound_ne_top C hK, ?_⟩
    rw [h0, ENNReal.toNNReal_zero, stageGap, NNReal.coe_zero, sharpGap_zero_left]
    exact hη
  have hs : stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) k = 0 := h0 _
  refine ⟨hs, Subtype.ext ?_⟩
  rw [stageLaws_eq_of_exists C P sz R k hq, hs, ENNReal.toNNReal_zero]
  exact minimizer_zero P _ R hF hm

/-- **The truncation gap from below**: where the certificate of a level `J` at a ratio cap is
finite, the gap read at that certificate is at least `2λ(N − 1)·P(τ₀)`, `λ` the strength, `N` the
draws of the run and `τ₀` any outcome of size at least `J`. Here the laws of the history are
probability laws and the stage has at least one draw. -/
theorem two_mul_le_stageGap {κ : Type*} (C : RatioCap T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ} (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0) {J : ℕ} {τ₀ : T} (hJ : J ≤ sz τ₀)
    (hne : sharpTailBound C P sz R F m lam J ≠ ⊤) :
    2 * lam * (((F.drawCount + m - 1 : ℕ) : ℝ) * ((P : Measure T) {τ₀}).toReal) ≤
      stageGap C P sz R F m lam J (sharpTailBound C P sz R F m lam J).toReal := by
  have : Nonempty T := ⟨τ₀⟩
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) m
  obtain ⟨Z, hZ0, hZ1, -, hcls, -⟩ := Ramp.exists_normalizer_truncatedProjection P sz R hF hm lam J
  have hcap : 1 ≤ sharpDensityBound C P sz R F m lam J := by
    refine le_max_of_le_left (le_trans ?_ (C.valid_trunc P sz R hF hm lam J hZ0 hcls))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hZ0).2 hZ1)
  have hroot : (P : Measure T) {τ₀} ≤ collisionTail (P : Measure T) sz J ^ ((1 : ℝ) / 2) := by
    have h := ENNReal.rpow_le_rpow (sq_le_collisionTail (P : Measure T) sz hJ)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
      mul_one_div_cancel (two_ne_zero' ℝ), ENNReal.rpow_one] at h
  have ht : ((F.drawCount + m - 1 : ℕ) : ℝ) * ((P : Measure T) {τ₀}).toReal ≤
      (sharpTailBound C P sz R F m lam J).toReal := by
    have h : ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) * (P : Measure T) {τ₀} ≤
        sharpTailBound C P sz R F m lam J := by
      rw [sharpTailBound]
      refine mul_le_mul' ?_ hroot
      simpa using mul_le_mul' (le_refl ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞)) hcap
    have h' := ENNReal.toReal_mono hne h
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h'
  have ht0 := ENNReal.toReal_nonneg (a := sharpTailBound C P sz R F m lam J)
  have hl := lam.coe_nonneg
  have hmin : 0 ≤ min (2 * R.bound F m *
      (Real.exp (2 * lam * (sharpTailBound C P sz R F m lam J).toReal) - 1))
      (gapConstant C P sz R F m lam J *
        (Real.exp (2 * lam * (sharpTailBound C P sz R F m lam J).toReal) - 1) ^ 2) :=
    le_min (mul_nonneg (by positivity) (sub_nonneg.2 (Real.one_le_exp (by positivity))))
      (mul_nonneg (gapConstant_nonneg C P sz R F m lam J) (sq_nonneg _))
  rw [stageGap, sharpGap]
  have := mul_nonneg hl hmin
  have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2 * lam)
  linarith

end PricedGrammars.CappedRamp
