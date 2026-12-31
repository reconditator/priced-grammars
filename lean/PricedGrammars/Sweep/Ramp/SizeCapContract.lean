/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapStages
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Sweep.ExactRepeatMeasure
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.SizeCapInvariant
import PricedGrammars.Sweep.Ramp.SizeCapNesting
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The contract of a budgeted sweep at any ratio cap

A run draws in stages at checkpoints `N_0 < N_1 < ⋯`; a repeat measure `ℛ`
(`RepeatMeasure`) reads its repeats, and at a ratio cap `C`
(`CappedRamp.RatioCap`) each stage's law is chosen against the earlier stages under a budget
`δ` on the reading, at a truncation tolerance `η`. This file names, as one proposition on a
sequence of stage laws, what such a budgeted sweep at the cap `C` guarantees at every stage, and
proves that the sweep `CappedRamp.stageLaws C` meets it, at every ratio cap.

The guarantee at stage `j`, with the history `StageClock.earlierStages N law j` and the stage's own
draw count `StageClock.stageDrawCount N (N (j + 1)) j`: the frontier `J_j`
(`CappedRamp.stageFrontier C`) qualifies at the sharp certificate at `C` and is at most every level
qualifying at `C`; the stage law is the ramp of the family truncated at `J_j` at the least strength
`λ_j` (`CappedRamp.stageStrength C`), a member of that family; the stage reads at most `δ`, exactly
`δ` when `λ_j > 0`; the run reads at most `δ` at the end of the stage, and so does its expected
repeat fraction; the history's run total is at most `δ` times its draws; the stage law has finite
largest density ratio against the base; and the budgets nest at the stages of positive strength, the
least relative entropy meeting the budget is nondecreasing along the sweep, and so is the stage
laws' relative entropy where the strength vanishes or the frontier does not grow.

## Main definitions

* `CappedRamp.stageFrontier` — the frontier `J_j` at the cap `C` of stage `j` of a sequence
  of stage laws.
* `CappedRamp.stageStrength` — the least strength `λ_j` meeting the budget at that frontier.
* `CappedRamp.IsBudgetedSweep` — the contract at the cap `C`: the guarantees above at every
  stage.

## Main results

* `CappedRamp.isBudgetedSweep_stageLaws` — at every ratio cap `C`, against a probability base
  charging every outcome of a countable set with measurable singletons, with unbounded sizes of
  positive base mass, on checkpoints with slack, at a budget `δ > 0` and a tolerance `η > 0`: the
  sweep `CappedRamp.stageLaws C` over every repeat measure is a budgeted sweep at `C`.
* `CappedRamp.IsBudgetedSweep.exists_singleton_eq_mul` — for every budgeted sweep at a ratio
  cap `C`, the law of a stage is, point by point, a function of the size times the base.
* `Skeleton.ratioCap_isBudgetedSweep_of_derivations` — the sweep is a budgeted sweep on the
  derivations of a productive grammar with a proper, strictly positive, subcritical base, the node
  count as the size, when a cyclic component is reachable from the start, at every ratio cap, on
  checkpoints with slack, at `δ > 0` and `η > 0`.

## Modeling decisions

* **A proposition on a sequence of laws, at a cap.** `IsBudgetedSweep C P sz R δ η N law` reads only
  the cap `C`, the base `P`, the size map `sz`, the repeat measure `R`, the budget, the tolerance,
  the clock `N` and the laws `law`; every field is a statement about `law` at every stage. The cap
  enters only through the qualifying levels at `C`, hence the frontier, and through it the strength;
  a field that names none of the three reads no cap. The cap is a `CappedRamp.RatioCap.{0}`, the
  history of stage `j` being indexed by `Fin j`.
* **The guarantees are fields, not consequences.** The contract lists the facts read about a
  stage — the qualification, the minimality of the frontier, the identity of the stage law, its
  membership, the readings, the run total, the density ratio, the exact repeat fraction and the
  nesting statements — so that no result stated through it re-derives them from the recursion.
  Several fields follow from others on a slack clock; they are listed all the same.
* **Cap-free steps by name.** The exact-measure domination, the least-strength facts and the
  density ratio of a ramp are those of `Ramp` and `ExactRepeatMeasure`; the induction
  along the sweep and the nesting at `C` are those of `SizeCapInvariant` and `SizeCapNesting`.
* **The exact repeat fraction through domination.** The two repeat-fraction fields are the
  expected repeat fraction of the run (`Occupancy.DrawFamily.repeatFraction`), bounded by `δ`
  because every repeat measure reads a run at least as high as the exact one.
* **Laws named, not built.** Every stage law is named by an extremal property of the family of
  the base. A generator draws a stage law from the draw law of
  the node counter's conditional rows at its frontier (`Skeleton.stage_drawLaw_theory`); the
  door share vector pricing it is not formed.

## Scope

* The contract is proved for the sweep only under the hypotheses of
  `CappedRamp.isBudgetedSweep_stageLaws`: a base charging every outcome and unbounded sizes of
  positive base mass (on the derivations, a cyclic component reachable from the start), on
  checkpoints with slack, at `δ > 0` and `η > 0`. With bounded sizes (an acyclic reach) nothing here
  says whether the sweep is budgeted: a level may fail to qualify and the fallback law is not
  covered.
* The contract carries no rate: no bound on the frontier, the strength, the relative entropy or
  the expected size of a stage law, and no discovery count beyond the repeat-fraction bound, at
  any cap.
* The relative entropy of consecutive stage laws is compared only where the earlier stage's
  strength is zero or the frontier does not grow; otherwise no comparison is claimed.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, repeat budget, ratio cap, budgeted sweep, frontier, least strength, contract
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T]

/-- **The frontier of stage `j` at the cap `C`** of a sequence of stage laws: the frontier
(`CappedRamp.truncationLevel C`) against the history of the stages before `j` under `law`, with the
stage's own draw count, at the budget `δ` and the tolerance `η`: the least qualifying level, and,
where no level qualifies, `1 +` the largest size of an outcome of positive base mass (JUNK VALUE `1`
where those sizes are unbounded). -/
noncomputable abbrev stageFrontier (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (j : ℕ) : ℕ :=
  truncationLevel C P sz R δ η (earlierStages N law j) (stageDrawCount N (N (j + 1)) j)

/-- **The strength of stage `j` at the cap `C`** of a sequence of stage laws: the least strength
(`Ramp.leastStrength`, in `[0, ∞]`) meeting the budget `δ` in the family truncated at
the stage's frontier at `C`, against its history and with its own draw count. -/
noncomputable abbrev stageStrength (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T)
    (j : ℕ) : ℝ≥0∞ :=
  Ramp.leastStrength P sz (stageFrontier C P sz R δ η N law j) R (earlierStages N law j)
    (stageDrawCount N (N (j + 1)) j) δ

/-- **A budgeted sweep over a repeat measure at the cap `C`**: a sequence of stage laws `law` on the
clock `N` that, at every stage `j`, has a frontier that qualifies at `C` and is at most every level
qualifying at `C`, uses the ramp of the family truncated at the frontier at the least strength,
keeps the stage's and the run's readings and the run's expected repeat fraction within the budget
`δ` (the stage reading exactly `δ` at a positive strength), keeps the history's run total within `δ`
per draw, has finite largest density ratio against the base, and whose budgets nest at the stages of
positive strength, with the least relative entropy meeting the budget nondecreasing and the stage
laws' relative entropy nondecreasing where the strength vanishes or the frontier does not grow. -/
structure IsBudgetedSweep (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) (δ η : ℝ) (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) :
    Prop where
  /-- The frontier of every stage qualifies at the sharp certificate at the cap. -/
  qualifying : ∀ j, IsQualifyingLevel C P sz R δ η (earlierStages N law j)
    (stageDrawCount N (N (j + 1)) j) (stageFrontier C P sz R δ η N law j)
  /-- The frontier is at most every level qualifying at the cap. -/
  frontier_le : ∀ j J, IsQualifyingLevel C P sz R δ η (earlierStages N law j)
    (stageDrawCount N (N (j + 1)) j) J → stageFrontier C P sz R δ η N law j ≤ J
  /-- The stage law is the ramp of the family truncated at the frontier, at the least
  strength. -/
  law_eq : ∀ j, law j = Ramp.truncatedProjection P sz
    (stageFrontier C P sz R δ η N law j) R (earlierStages N law j)
    (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
  /-- The stage law is a member of the family truncated at the frontier. -/
  isMember : ∀ j, ClassInvariantLaw.IsMember (P : Measure T)
    (truncatedSize sz (stageFrontier C P sz R δ η N law j)) (law j)
  /-- The stage reads at most `δ`. -/
  stageReading_le : ∀ j,
    R.reading (earlierStages N law j) (law j) (stageDrawCount N (N (j + 1)) j) ≤ δ
  /-- At a positive strength the stage reads exactly `δ`. -/
  stageReading_eq : ∀ j, 0 < stageStrength C P sz R δ η N law j →
    R.reading (earlierStages N law j) (law j) (stageDrawCount N (N (j + 1)) j) = δ
  /-- The run reads at most `δ` at the end of every stage. -/
  runReading_le : ∀ j, R.runReading (runDrawFamily N law (N (j + 1))) ≤ δ
  /-- The history's run total is at most `δ` times its draws. -/
  total_le : ∀ j, R.total (earlierStages N law j) ≤ δ * (earlierStages N law j).drawCount
  /-- The stage law has finite largest density ratio against the base. -/
  maxDensityRatio_ne_top : ∀ j, RepeatPenalty.maxDensityRatio (law j : Measure T) P ≠ ⊤
  /-- The run's expected repeat fraction is at most `δ` at the end of every stage. -/
  repeatFraction_le : ∀ j, (runDrawFamily N law (N (j + 1))).repeatFraction ≤ δ
  /-- The expected repeat fraction of the history extended by the stage is at most `δ`. -/
  stageRepeatFraction_le : ∀ j,
    ((earlierStages N law j).extend (law j) (stageDrawCount N (N (j + 1)) j)).repeatFraction ≤ δ
  /-- At a stage of positive strength, at every truncation, a member meeting the next stage's
  budget meets this stage's. -/
  budget_nested : ∀ (J : ℕ∞) (j : ℕ), 0 < stageStrength C P sz R δ η N law j →
    ∀ Q : Measure T, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q →
      R.reading (earlierStages N law (j + 1)) Q (stageDrawCount N (N (j + 1 + 1)) (j + 1)) ≤ δ →
        R.reading (earlierStages N law j) Q (stageDrawCount N (N (j + 1)) j) ≤ δ
  /-- At every truncation, the least relative entropy meeting the budget is nondecreasing. -/
  monotone_entropy : ∀ J : ℕ∞, Monotone (fun j : ℕ => ⨅ (Q : Measure T)
    (_ : ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q ∧
      R.reading (earlierStages N law j) Q (stageDrawCount N (N (j + 1)) j) ≤ δ),
    InformationTheory.discreteRelEntropy Q (P : Measure T))
  /-- The stage laws' relative entropy does not fall from a stage of zero strength, or where
  the frontier does not grow. -/
  entropy_le_succ : ∀ j, (stageStrength C P sz R δ η N law j = 0 ∨
      stageFrontier C P sz R δ η N law (j + 1) ≤ stageFrontier C P sz R δ η N law j) →
    InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) ≤
      InformationTheory.discreteRelEntropy (law (j + 1) : Measure T) (P : Measure T)

variable [MeasurableSingletonClass T] [Countable T]

/-- **The sweep at a ratio cap is a budgeted sweep.** At every ratio cap `C`, against a base
charging every outcome, with unbounded sizes of positive base mass, on checkpoints with slack, at a
budget `δ > 0` and a tolerance `η > 0`, the stage laws `CappedRamp.stageLaws C` over every
repeat measure meet the contract `CappedRamp.IsBudgetedSweep C`. -/
theorem isBudgetedSweep_stageLaws (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    IsBudgetedSweep C P sz R δ η N (stageLaws C P sz R δ η N) := by
  have hthq := stageLaws_exists_isQualifyingLevel C P hP sz hunb R hN hδ hη
  have hthm := stageLaws_maxDensityRatio_ne_top C P hP sz hunb R hN hδ hη
  have hthr := stageLaws_runReading_le C P hP sz hunb R hN hδ hη
  have hq : ∀ i, ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) i) (stageDrawCount N (N (i + 1)) i) J :=
    fun i => hthq i
  have hspec := fun i => truncationLevel_spec C P sz R δ η _ _ (hq i)
  have hlaw := fun i =>
    (stageLaws_eq C P sz R δ η N i).trans (stageLawStep_of_exists C P sz R δ η _ _ (hq i))
  have hF := fun i k (_ : k ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) i).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) i k
  have hm := fun i => hN.stageDrawCount_pos i
  have hread : ∀ i, R.reading (earlierStages N (stageLaws C P sz R δ η N) i)
      (stageLaws C P sz R δ η N i) (stageDrawCount N (N (i + 1)) i) ≤ δ := fun i => by
    rw [hlaw i]
    exact (Ramp.isLeast_leastStrength P sz _ R (hF i) (hm i) (hspec i).1.2.2.1).1
  refine
    { qualifying := fun i => (hspec i).1
      frontier_le := fun i J hJ => not_lt.1 fun h => (hspec i).2 J h hJ
      law_eq := hlaw
      isMember := fun i => by
        rw [stageLaws_eq C P sz R δ η N i]
        exact isMember_stageLawStep_of_exists C P sz R δ η _ _ (hq i)
      stageReading_le := hread
      stageReading_eq := fun i hpos => by
        rw [hlaw i]
        exact Ramp.reading_truncatedProjection_eq_of_leastStrength_pos P sz _ R (hF i)
          (hm i) (hspec i).1.2.2.1 hpos
      runReading_le := fun i => hthr i
      total_le := fun i => total_earlierStages_stageLaws_le C P sz R hN i fun i' _ => hq i'
      maxDensityRatio_ne_top := fun i => hthm i
      repeatFraction_le := fun i => ?_
      stageRepeatFraction_le := fun i => ?_
      budget_nested := fun J i hpos => stageLaws_budget_nested C P sz R hN hq J i hpos
      monotone_entropy := monotone_iInf_discreteRelEntropy_stageLaws_budget C P sz R hN hq
      entropy_le_succ := discreteRelEntropy_stageLaws_le_succ C P sz R hN hq }
  · have hd : (runDrawFamily N (stageLaws C P sz R δ η N) (N (i + 1))).drawCount ≠ 0 := by
      rw [drawCount_runDrawFamily]
      have := hN.one_le (i + 1)
      omega
    rw [← Ramp.runReading_exactMeasure hd]
    exact (Ramp.runReading_exactMeasure_le R fun k _ =>
      (stageLaws C P sz R δ η N k).2).trans (hthr i)
  · have hd : stageDrawCount N (N (i + 1)) i +
        (earlierStages N (stageLaws C P sz R δ η N) i).drawCount ≠ 0 :=
      Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (hm i) (Nat.le_add_right _ _))
    rw [← Ramp.reading_exactMeasure _ _ hd]
    exact (Ramp.reading_exactMeasure_le R (hF i) _ _).trans (hread i)

end CappedRamp

/-- **A stage law of a budgeted sweep is the base times a factor of the size.** For a budgeted
sweep at a ratio cap `C` and every stage `j` there is `W : ℕ → ℝ≥0∞` with
`law j {τ} = W (sz τ) · P {τ}` for every outcome `τ`. -/
theorem CappedRamp.IsBudgetedSweep.exists_singleton_eq_mul {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {C : CappedRamp.RatioCap.{0} T}
    {P : ProbabilityMeasure T} {sz : T → ℕ} {R : RepeatMeasure T} {δ η : ℝ} {N : ℕ → ℕ}
    {law : ℕ → ProbabilityMeasure T} (hsw : CappedRamp.IsBudgetedSweep C P sz R δ η N law)
    (j : ℕ) :
    ∃ W : ℕ → ℝ≥0∞, ∀ τ, (law j : Measure T) {τ} = W (sz τ) * (P : Measure T) {τ} := by
  obtain ⟨d, -, h, -⟩ := (hsw.isMember j).exists_density
  exact ⟨fun n => d (min (n : ℕ∞) (CappedRamp.stageFrontier C P sz R δ η N law j : ℕ∞)), h⟩

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The sweep on the derivations at a ratio cap is a budgeted sweep.** On a productive grammar
with a proper, strictly positive, subcritical base and a cyclic component reachable from the start,
for every ratio cap `C` and every repeat measure, on a clock with slack, at a budget `δ > 0` and a
tolerance `η > 0`, the stage laws of the sweep at `C`, with the node count as the size, meet the
contract `CappedRamp.IsBudgetedSweep C`. -/
theorem ratioCap_isBudgetedSweep_of_derivations (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    CappedRamp.IsBudgetedSweep C Pm DerivationLaw.nodeCount R δ η N
      (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hunb : {n | (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠
      0}.Infinite := by
    rw [hPm]
    exact G.infinite_setOf_measure_nodeCount_ne_zero hG hcyc hPp hPpos hPsub
  exact CappedRamp.isBudgetedSweep_stageLaws C Pm hP DerivationLaw.nodeCount hunb R hN
    hδ hη

end Skeleton

end PricedGrammars
