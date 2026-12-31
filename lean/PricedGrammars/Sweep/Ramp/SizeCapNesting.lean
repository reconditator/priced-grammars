/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapStages
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The repeat budget of the sweep at any ratio cap only gets harder

A run draws in stages at checkpoints with slack; a repeat measure `ℛ`
(`RepeatMeasure`) reads the run, and the stage laws at a ratio cap `C`
(`CappedRamp.stageLaws C`) are chosen against the earlier stages under a budget `δ`. Stage
`j`'s budget asks that the reading `ℛ(N (j + 1); Q)` of the run, stage `j` drawn from `Q`, be at
most `δ`. When the history of stage `j` reads at most `δ` per draw and stage `j`'s own law spends
the whole budget, every law meeting stage `j + 1`'s budget meets stage `j`'s
(`Ramp.reading_earlierStages_le_of_succ`, for any stage laws). Along the sweep at the cap
`C`, a qualifying frontier at every stage supplies both conditions at every stage of positive least
strength; the cap enters only through which level qualifies.

## Main results

All at every ratio cap `C`, every repeat measure, on a countable set of outcomes with measurable
points, a probability base and a size map, on checkpoints with slack.

* `CappedRamp.total_earlierStages_stageLaws_le` — if a level qualifies at every stage before
  `j`, the sweep's history of stage `j` reads at most `δ` per draw.
* `CappedRamp.stageLaws_budget_nested` — assuming a qualifying level at every stage: at a
  stage of positive least strength at its frontier, at every truncation `J ∈ ℕ ∪ {∞}`, every member
  of the truncated family meeting stage `j + 1`'s budget meets stage `j`'s.
* `CappedRamp.monotone_iInf_discreteRelEntropy_stageLaws_budget` — under the same assumption,
  the least relative entropy at which a member of the family truncated at `J` meets stage `j`'s
  budget is nondecreasing in `j`.
* `CappedRamp.discreteRelEntropy_stageLaws_le_succ` — under the same assumption, the stage
  laws' relative entropy does not fall from `j` to `j + 1` when stage `j`'s least strength is zero
  or the frontier does not rise.

## Modeling decisions

* **Law-generic and cap-generic.** Every statement takes any ratio cap `C`
  (`CappedRamp.RatioCap.{0}`, the stage laws' history index being `Fin j`); nothing reads a
  particular cap or a field of the interface; `CappedRamp.RatioCap.ramp` is one instance.
* **Cap-free steps by name.** The one-stage nesting, the history of stage `j + 1` as a law
  profile and the exact spending of the budget at a positive least strength are those of
  `RampBudgetAttainability`, which hold for any stage laws.
* **Budgets read against the sweep's own history**: "stage `j`'s budget met by `Q`" is
  `R.reading (StageClock.earlierStages N law j) Q n_j ≤ δ`.
* **The qualifying hypothesis** is that at every stage some level qualifies at the cap `C`
  (`CappedRamp.IsQualifyingLevel C`), so that each stage law is the truncated ramp at the
  frontier and its finite least strength; nothing is assumed about the base.
* **Relative entropy** is `InformationTheory.discreteRelEntropy`, in `[0, ∞]`; the least
  relative entropy meeting a budget is an infimum in `[0, ∞]`, `⊤` when no member meets it.
* Each stage law is named by its extremal property; nothing edits a probability.

## Scope

* The sweep statements are conditional on a qualifying level at every stage at the cap `C`; this
  module does not prove that a level qualifies.
* The nesting is proved at stages whose least strength at the frontier is positive.
* Nothing here says the least strength itself is monotone along the sweep.
* The comparison of the stage laws' relative entropies is proved only when stage `j`'s least
  strength is zero or the frontier of stage `j + 1` is at most that of stage `j`; across a rising
  frontier it is not claimed.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, repeat budget, ratio cap, sweep, nested budgets, least strength, relative entropy
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
  (R : RepeatMeasure T) {δ η : ℝ} {N : ℕ → ℕ} {σ : ℝ}

/-- **The history of the sweep at a ratio cap reads within the budget.** On checkpoints with
slack, if a level qualifies at the cap `C` at every stage before `j`, the run total of the sweep's
history of stage `j` is at most `δ` times its draws. -/
theorem total_earlierStages_stageLaws_le (hN : IsSlackCheckpoints N σ) (j : ℕ)
    (hq : ∀ i < j, ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) i) (stageDrawCount N (N (i + 1)) i) J) :
    R.total (earlierStages N (stageLaws C P sz R δ η N) j) ≤
      δ * (earlierStages N (stageLaws C P sz R δ η N) j).drawCount := by
  set law := stageLaws C P sz R δ η N with hlawdef
  cases j with
  | zero =>
    have h0 : (earlierStages N law 0).lawProfile = 0 := by
      simp [DrawFamily.lawProfile, earlierStages]
    have hd : (earlierStages N law 0).drawCount = 0 := by
      simp [DrawFamily.drawCount, earlierStages]
    rw [RepeatMeasure.total, h0, R.histTotal_zero, hd, Nat.cast_zero, mul_zero]
  | succ i =>
    have hF := fun k (_ : k ∈ (StageClock.earlierStages N law i).stages) =>
      RepeatPenalty.isProbabilityMeasure_earlierStages_law N law i k
    have hm : 1 ≤ stageDrawCount N (N (i + 1)) i := hN.stageDrawCount_pos i
    obtain ⟨hqi, -⟩ := truncationLevel_spec C P sz R δ η _ _ (hq i (Nat.lt_succ_self i))
    have hlaw : law i = Ramp.truncatedProjection P sz
        (truncationLevel C P sz R δ η (earlierStages N law i) (stageDrawCount N (N (i + 1)) i))
        R (earlierStages N law i) (stageDrawCount N (N (i + 1)) i)
        (Ramp.leastStrength P sz
          (truncationLevel C P sz R δ η (earlierStages N law i)
            (stageDrawCount N (N (i + 1)) i))
          R (earlierStages N law i) (stageDrawCount N (N (i + 1)) i) δ).toNNReal :=
      (stageLaws_eq C P sz R δ η N i).trans
        (stageLawStep_of_exists C P sz R δ η _ _ (hq i (Nat.lt_succ_self i)))
    have hread : R.reading (earlierStages N law i) (law i) (stageDrawCount N (N (i + 1)) i) ≤ δ :=
      by rw [hlaw]; exact (Ramp.isLeast_leastStrength P sz _ R hF hm hqi.2.2.1).1
    have hprof : (earlierStages N law (i + 1)).lawProfile =
        ((earlierStages N law i).extend (law i) (stageDrawCount N (N (i + 1)) i)).lawProfile := by
      rw [DrawFamily.lawProfile_extend, Ramp.lawProfile_earlierStages_succ hN law i]
    have hd := drawCount_earlierStages_succ hN law i
    have hd' := drawCount_extend_earlierStages N law i
    have hNpos : (0 : ℝ) < N (i + 1) := by exact_mod_cast hN.one_le (i + 1)
    rw [RepeatMeasure.reading, RepeatMeasure.runReading, hd']
      at hread
    rw [RepeatMeasure.total, hprof, hd]
    rw [div_le_iff₀ hNpos] at hread
    exact hread

/-- **The budgets of the sweep at a ratio cap nest.** On checkpoints with slack, if a level
qualifies at the cap `C` at every stage of the sweep: at a stage `j` of positive least strength at
its frontier, at every truncation `J ∈ ℕ ∪ {∞}`, every member of the family truncated at `J` that
meets stage `j + 1`'s budget meets stage `j`'s. -/
theorem stageLaws_budget_nested (hN : IsSlackCheckpoints N σ)
    (hq : ∀ i, ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) i) (stageDrawCount N (N (i + 1)) i) J)
    (J : ℕ∞) (j : ℕ)
    (hlam : 0 < Ramp.leastStrength P sz
      (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j))
      R (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) δ) :
    ∀ Q : Measure T, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q →
      R.reading (earlierStages N (stageLaws C P sz R δ η N) (j + 1)) Q
          (stageDrawCount N (N (j + 1 + 1)) (j + 1)) ≤ δ →
        R.reading (earlierStages N (stageLaws C P sz R δ η N) j) Q
          (stageDrawCount N (N (j + 1)) j) ≤ δ := by
  intro Q hQ hQδ
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) j i
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  obtain ⟨hqj, -⟩ := truncationLevel_spec C P sz R δ η _ _ (hq j)
  have hlaw := (stageLaws_eq C P sz R δ η N j).trans
    (stageLawStep_of_exists C P sz R δ η _ _ (hq j))
  set law := stageLaws C P sz R δ η N with hlawdef
  have htight : δ ≤ R.reading (earlierStages N law j) (law j) (stageDrawCount N (N (j + 1)) j) :=
    by rw [hlaw, Ramp.reading_truncatedProjection_eq_of_leastStrength_pos P sz _ R hF hm
      hqj.2.2.1 hlam]
  exact Ramp.reading_earlierStages_le_of_succ hN R law j
    (total_earlierStages_stageLaws_le C P sz R hN j fun i _ => hq i) htight Q hQδ

/-- **The least relative entropy meeting the budget is nondecreasing along the sweep at a ratio
cap.** On checkpoints with slack, if a level qualifies at the cap `C` at every stage of the sweep:
at every truncation `J ∈ ℕ ∪ {∞}`, the infimum in `[0, ∞]` of `KL(Q ‖ P)` over the members `Q`
of the family truncated at `J` that meet stage `j`'s budget is nondecreasing in `j`. -/
theorem monotone_iInf_discreteRelEntropy_stageLaws_budget (hN : IsSlackCheckpoints N σ)
    (hq : ∀ i, ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) i) (stageDrawCount N (N (i + 1)) i) J)
    (J : ℕ∞) :
    Monotone (fun j : ℕ => ⨅ (Q : Measure T)
      (_ : ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q ∧
        R.reading (earlierStages N (stageLaws C P sz R δ η N) j) Q
          (stageDrawCount N (N (j + 1)) j) ≤ δ),
      InformationTheory.discreteRelEntropy Q (P : Measure T)) := by
  refine monotone_nat_of_le_succ fun j => ?_
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) j i
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  rcases eq_zero_or_pos (Ramp.leastStrength P sz
      (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j))
      R (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) δ)
    with hlam | hlam
  · have hb := (Ramp.leastStrength_eq_zero_iff P sz _ R hF hm).1 hlam
    refine le_trans (iInf₂_le (P : Measure T) ⟨isMember_self _ _, hb⟩) ?_
    rw [InformationTheory.discreteRelEntropy_self]
    exact zero_le
  · exact le_iInf₂ fun Q hQ => iInf₂_le Q
      ⟨hQ.1, stageLaws_budget_nested C P sz R hN hq J j hlam Q hQ.1 hQ.2⟩

/-- **The stage laws' relative entropy from the base does not fall along the sweep at a ratio
cap**, from stage `j` to stage `j + 1` when stage `j`'s least strength is zero or the frontier of
stage `j + 1` is at most that of stage `j`; on checkpoints with slack, if a level qualifies at the
cap `C` at every stage of the sweep. -/
theorem discreteRelEntropy_stageLaws_le_succ (hN : IsSlackCheckpoints N σ)
    (hq : ∀ i, ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) i) (stageDrawCount N (N (i + 1)) i) J) :
    ∀ j : ℕ, (Ramp.leastStrength P sz
        (truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
          (stageDrawCount N (N (j + 1)) j))
        R (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) δ =
          0 ∨
      truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) (j + 1))
          (stageDrawCount N (N (j + 1 + 1)) (j + 1)) ≤
        truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
          (stageDrawCount N (N (j + 1)) j)) →
      InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N j : Measure T) (P : Measure T)
          ≤
        InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N (j + 1) : Measure T) (P :
            Measure T) := by
  intro j h
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) j i
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  have hF1 := fun i
      (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) (j + 1)).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) (j + 1) i
  have hm1 : 1 ≤ stageDrawCount N (N (j + 1 + 1)) (j + 1) := hN.stageDrawCount_pos (j + 1)
  obtain ⟨hqj, -⟩ := truncationLevel_spec C P sz R δ η _ _ (hq j)
  obtain ⟨hqj1, -⟩ := truncationLevel_spec C P sz R δ η _ _ (hq (j + 1))
  have hlaw := (stageLaws_eq C P sz R δ η N j).trans
    (stageLawStep_of_exists C P sz R δ η _ _ (hq j))
  have hlaw1 := (stageLaws_eq C P sz R δ η N (j + 1)).trans
    (stageLawStep_of_exists C P sz R δ η _ _ (hq (j + 1)))
  set law := stageLaws C P sz R δ η N with hlawdef
  rcases eq_zero_or_pos (Ramp.leastStrength P sz
      (truncationLevel C P sz R δ η (earlierStages N law j) (stageDrawCount N (N (j + 1)) j))
      R (earlierStages N law j) (stageDrawCount N (N (j + 1)) j) δ) with hlam | hlam
  · rw [hlaw, hlam, ENNReal.toNNReal_zero, Ramp.truncatedProjection_zero P R sz _ hF hm,
      InformationTheory.discreteRelEntropy_self]
    exact zero_le
  · have hJ := h.resolve_left hlam.ne'
    have hopt := Ramp.leastStrength_optimal P sz _ R hF hm hqj.2.2.1
      (congrArg (fun μ : ProbabilityMeasure T => (μ : Measure T)) hlaw)
    have hopt1 := Ramp.leastStrength_optimal P sz _ R hF1 hm1 hqj1.2.2.1
      (congrArg (fun μ : ProbabilityMeasure T => (μ : Measure T)) hlaw1)
    have hmem := ClassInvariantLaw.IsMember.of_truncatedSize_le hJ hopt1.1
    exact (hopt.2.2 _ hmem (stageLaws_budget_nested C P sz R hN hq _ j hlam _ hmem
      hopt1.2.1)).1

end CappedRamp

end PricedGrammars
