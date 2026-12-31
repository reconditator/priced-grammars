/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.RepeatMeasure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.ExactRepeatMeasure
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.StageCheckpoints

/-!
# The stage part, the run totals and the own discovery of a stage, over a repeat measure

A run draws in stages at checkpoints `N_0 < N_1 < ⋯`; a repeat measure `ℛ`
(`RepeatMeasure`) reads its repeats. This file proves three facts about a staged
run, at every repeat measure, that lower bounds on the expected size of stage laws are read
from.

* **The stage part dominates the stage's own repeats.** A stage of `m` draws from `Q` adds `m`
  times its stage part, and the stage part is at least the stage's own expected repeats per
  draw, `1 − E U_Q(m)/m`, `U_Q(m)` the distinct outcomes of the `m` draws taken alone (the
  reading dominates the expected repeats on the stage alone, and the stage part does not fall
  when the history grows).
* **The run totals.** Write `T_j` for the run total of the history of stage `j`. On a slack clock
  `T_{j+1} = N_{j+1}·ℛ(N; μ_j)`, `ℛ(N; μ_j)` the reading of stage `j` against its history, and
  `T_{j+1}` is `T_j` plus `n_j` times the stage part of stage `j`.
* **The own discovery of a stage.** On a slack clock, if the history of stage `j` extended by the
  stage has expected repeat fraction at most `δ`, the stage's own `n_j` draws discover at least
  `n_j − δ N_{j+1}` outcomes, with `n_j ≥ (1 − 1/e) N_{j+1}`.

## Main results

* `RepeatMeasure.stagePartOf_zero_le` — the stage part does not fall when the history grows from the
  empty one, over a profile of probability laws and against a probability law `Q`.
* `RepeatMeasure.sub_expectedDistinct_single_le_mul_stagePart` — over a history of
  probability laws, against a probability law `Q`: `m − E U_Q(m) ≤ m·ℛ_st(Q)`.
* `Ramp.total_earlierStages_succ_eq`, `Ramp.total_earlierStages_succ_eq_add` — on a slack clock,
  `T_{j+1} = N_{j+1}·ℛ(N; μ_j)`, with `ℛ(N; μ_j)` the reading of stage `j` against its history, and
  `T_{j+1} = T_j + n_j·ℛ_st`.
* `StageClock.sub_le_expectedDistinct_single_of_repeatFraction_le` — on a slack clock, if the
  history of stage `j` extended by the stage has expected repeat fraction at most `δ`, the stage's
  own draws discover at least `n_j − δ N_{j+1}`; and `n_j ≥ (1 − 1/e) N_{j+1}`.

## Modeling decisions

* **Every repeat measure.** Only the fields of `RepeatMeasure` enter: run
  consistency, the monotonicity of the stage part in the history, and domination of the expected
  repeats.
* **Stages read the clock.** The history of stage `j` is `StageClock.earlierStages N law j`, its
  own draws `StageClock.stageDrawCount N (N (j + 1)) j`, on a slack clock
  (`IsSlackCheckpoints`).
* **Laws named, not built.** The stage laws are an arbitrary sequence of probability laws.

## Scope

* No floor on the expected size of a stage law is stated here: neither a logarithmic floor nor a
  linear one under heavy derivations. The facts above are ingredients only, and they hold for
  every sequence of stage laws, budgeted or not.
* The bounds are one-sided, and no upper bound on the expected size is proved here.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, staged run, stage part, run total, expected distinct count, own discovery
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T]

/-! ### The stage part against the stage's own repeats -/

end Ramp

section

open Ramp
open ClassInvariantLaw Occupancy StageClock
variable {T : Type*} [MeasurableSpace T]

namespace RepeatMeasure

variable (R : RepeatMeasure T)

/-- The stage part does not fall when the history grows from the empty one. Here `Q` and the laws of
the history's profile are probability laws. -/
lemma stagePartOf_zero_le {p : Multiset (Measure T × ℕ)} (hp : IsLawProfile p) (m : ℕ)
    (Q : Measure T) [IsProbabilityMeasure Q] :
    stagePartOf R.gradient 0 m Q ≤ stagePartOf R.gradient p m Q := by
  induction p using Multiset.induction_on with
  | empty => exact le_rfl
  | cons x p ih =>
    have hp' : IsLawProfile p := fun y hy => hp y (Multiset.mem_cons_of_mem hy)
    have hx : IsProbabilityMeasure x.1 := hp x (Multiset.mem_cons_self _ _)
    obtain ⟨μ, n⟩ := x
    exact (ih hp').trans (R.stagePart_le_cons p μ Q n m hp' hx inferInstance)

/-- The law profile of one stage of `m` draws from `Q`. -/
lemma _root_.PricedGrammars.Occupancy.DrawFamily.lawProfile_single (Q : Measure T)
    (m : ℕ) : (DrawFamily.single Q m).lawProfile = (Q, m) ::ₘ 0 := by
  simp [DrawFamily.lawProfile, DrawFamily.single]

/-- **The stage part is at least the stage's own expected repeats per draw**: over a history of
probability laws, a stage of `m` draws from a probability law `Q` has
`m − E U_Q(m) ≤ m·ℛ_st(Q)`, `U_Q(m)` the distinct outcomes of the `m` draws taken alone. -/
theorem sub_expectedDistinct_single_le_mul_stagePart {κ : Type*} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (Q : Measure T) [IsProbabilityMeasure Q] (m : ℕ) :
    (m : ℝ) - (DrawFamily.single Q m).expectedDistinct.toReal ≤ m * R.stagePart F m Q := by
  have h0 : IsLawProfile (0 : Multiset (Measure T × ℕ)) := fun x hx => absurd hx (by simp)
  have hrep := R.profileRepeats_le_histTotal _ (h0.cons Q m)
  rw [R.histTotal_cons 0 Q m h0 inferInstance, R.histTotal_zero, zero_add,
    ← DrawFamily.lawProfile_single, profileRepeats_lawProfile] at hrep
  have hdc : (DrawFamily.single Q m).drawCount = m := by
    simp [DrawFamily.drawCount, DrawFamily.single]
  rw [hdc] at hrep
  refine hrep.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact R.stagePartOf_zero_le (isLawProfile_lawProfile hF) m Q

end RepeatMeasure

end

namespace Ramp

open ClassInvariantLaw Occupancy StageClock
variable {T : Type*} [MeasurableSpace T]

/-! ### The run totals along a staged run -/

/-- **The run total after stage `j`**: on a slack clock, the history of stage `j + 1` has run total
`N_{j+1}` times the reading of stage `j` against its own history. -/
theorem total_earlierStages_succ_eq {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (R : RepeatMeasure T) (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    R.total (earlierStages N law (j + 1)) =
      N (j + 1) * R.reading (earlierStages N law j) (law j) (stageDrawCount N (N (j + 1)) j) := by
  have hprof : (earlierStages N law (j + 1)).lawProfile =
      ((earlierStages N law j).extend (law j) (stageDrawCount N (N (j + 1)) j)).lawProfile := by
    rw [DrawFamily.lawProfile_extend, lawProfile_earlierStages_succ hN law j]
  have hNpos : (0 : ℝ) < N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
  rw [RepeatMeasure.reading, RepeatMeasure.runReading, drawCount_extend_earlierStages,
    RepeatMeasure.total, RepeatMeasure.total, hprof, mul_div_cancel₀ _ hNpos.ne']

/-- **Run consistency between consecutive histories**: on a slack clock, the history of stage
`j + 1` has run total that of stage `j` plus `n_j` times stage `j`'s stage part, `n_j` the draws of
stage `j`. -/
theorem total_earlierStages_succ_eq_add {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (R : RepeatMeasure T) (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    R.total (earlierStages N law (j + 1)) = R.total (earlierStages N law j) +
      stageDrawCount N (N (j + 1)) j *
        R.stagePart (earlierStages N law j) (stageDrawCount N (N (j + 1)) j) (law j) := by
  have hprof : (earlierStages N law (j + 1)).lawProfile =
      ((earlierStages N law j).extend (law j) (stageDrawCount N (N (j + 1)) j)).lawProfile := by
    rw [DrawFamily.lawProfile_extend, lawProfile_earlierStages_succ hN law j]
  have h := R.total_extend (fun i _ =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i)
    (law j : Measure T) (stageDrawCount N (N (j + 1)) j)
  rw [RepeatMeasure.total] at h ⊢
  rw [hprof, h, RepeatMeasure.total]

end Ramp

/-! ### The own discovery of a stage -/

namespace StageClock

open Occupancy

/-- **The own discovery of a stage.** On a slack clock, if the history of stage `j` extended by
the stage's `n_j` draws from its law has expected repeat fraction at most `δ`, those draws taken
alone discover in expectation at least `n_j − δ N_{j+1}` outcomes; and `n_j ≥ (1 − 1/e) N_{j+1}`.
-/
theorem sub_le_expectedDistinct_single_of_repeatFraction_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure T) {δ : ℝ} (j : ℕ)
    (h : ((earlierStages N law j).extend (law j) (stageDrawCount N (N (j + 1)) j)).repeatFraction
      ≤ δ) :
    (stageDrawCount N (N (j + 1)) j : ℝ) - δ * N (j + 1) ≤
        (DrawFamily.single (law j : Measure T) (stageDrawCount N (N (j + 1)) j)
          ).expectedDistinct.toReal ∧
      (1 - Real.exp (-1)) * N (j + 1) ≤ stageDrawCount N (N (j + 1)) j := by
  set m := stageDrawCount N (N (j + 1)) j with hm
  set F := earlierStages N law j with hFdef
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hNpos : (0 : ℝ) < N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
  -- the extended family discovers at least `(1 − δ) N_{j+1}`
  rw [DrawFamily.repeatFraction_eq, drawCount_extend_earlierStages] at h
  have hext : (1 - δ) * N (j + 1) ≤ (F.extend (law j) m).expectedDistinct.toReal := by
    have : 1 - δ ≤ (F.extend (law j) m).expectedDistinct.toReal / N (j + 1) := by linarith
    rwa [le_div_iff₀ hNpos] at this
  -- the history discovers at most its draws
  have hFt : F.expectedDistinct ≠ ⊤ := DrawFamily.expectedDistinct_ne_top _ hF
  have hSt := (DrawFamily.single (law j : Measure T) m).expectedDistinct_ne_top fun _ _ => by
    change IsProbabilityMeasure ((law j : ProbabilityMeasure T) : Measure T)
    infer_instance
  have hle := F.expectedDistinct_extend_le_add_single (law j : Measure T) m
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hFt, hSt⟩) hle
  rw [ENNReal.toReal_add hFt hSt] at hreal
  have hFle : F.expectedDistinct.toReal ≤ F.drawCount := by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (F.expectedDistinct_le_drawCount hF)
    rwa [ENNReal.toReal_natCast] at this
  have hsum : (m : ℝ) + F.drawCount = N (j + 1) := by
    exact_mod_cast stageDrawCount_add_drawCount_earlierStages N law j
  refine ⟨by linarith, ?_⟩
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  rcases j with _ | k
  · rw [hm, hN.stageDrawCount_zero le_rfl]
    have : (0 : ℝ) ≤ N (0 + 1) := Nat.cast_nonneg _
    nlinarith
  · rw [hm, hN.stageDrawCount_succ le_rfl, Nat.cast_sub (hN.le_succ (k + 1))]
    have hexp := hN.exp_mul_le (k + 1)
    have heinv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have : (N (k + 1) : ℝ) ≤ Real.exp (-1) * N (k + 1 + 1) := by
      have := mul_le_mul_of_nonneg_left hexp he.le
      rw [← mul_assoc, heinv, one_mul] at this
      exact this
    linarith

end StageClock

end PricedGrammars
