/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapStages
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.Ramp.RampDensityRatio
import PricedGrammars.Sweep.Ramp.RampNormalizerBound
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.SizeCapCertificate
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The repeat budget along the sweep at any ratio cap

A run draws in stages at checkpoints with slack; a repeat measure `ℛ`
(`RepeatMeasure`) reads the run's repeats, and at a ratio cap `C`
(`CappedRamp.RatioCap`) the law of each stage is chosen against the earlier stages under a
budget `δ` on the reading (`CappedRamp.stageLaws C`): the ramp of the family truncated at the
least qualifying level `J`, at the least strength `λ(J)` whose ramp keeps the reading within `δ`,
a level qualifying when the truncation gap read at the sharp certificate `ς^c_J(λ(J))`, both at the
cap `C`, is within the tolerance `η`.

This file shows that the construction runs at every ratio cap. A member of the family strictly
within the budget bounds the least strength uniformly in the level from some level on
(`Ramp.leastStrength_le_of_isMember_reading_lt`,
`Ramp.exists_isMember_truncatedSize_reading_lt`). With the history's laws of finite
largest density ratio, the sharp certificate at `λ(J)` and at `C` is at most the crude bound at
that uniform strength (`CappedRamp.sharpTailBound_le_crudeTailBound`), which tends to zero
with the level, and so does the truncation gap: some level qualifies. Along the sweep, a run
within budget at the end of every earlier stage keeps the budget strictly attainable when the
sizes of positive base mass are unbounded (`Ramp.budget_of_earlierStages`); by strong
induction on the stage, every stage of the sweep at `C` qualifies, its law has finite largest
density ratio, and the run reads at most `δ` at its end.

## Main results

All at every ratio cap `C`, over every repeat measure `R`, a probability base on a countable set
with measurable singletons.

* `CappedRamp.exists_isMember_leastStrength_le`, `CappedRamp.eventually_leastStrength_le` —
  against a base charging every outcome, with a history of probability laws and a stage of at
  least one draw, under strict attainability the least strength is bounded from a level on (no
  cap is read).
* `CappedRamp.sharpTailBound_ne_top_of_maxDensityRatio_ne_top`,
  `CappedRamp.tendsto_stageGap_leastStrength`, `CappedRamp.exists_isQualifyingLevel` — with the
  history's laws of finite largest density ratios, the sharp certificate is finite; if also the base
  charges every outcome, the history's laws are probability laws, the stage has at least one draw
  and the budget is strictly attainable, the truncation gap at it tends to zero, and some level
  qualifies at every tolerance `η > 0`, all at the cap `C`.
* `CappedRamp.stageLaws_exists_isQualifyingLevel`, `CappedRamp.stageLaws_maxDensityRatio_ne_top`,
  `CappedRamp.stageLaws_runReading_le` — against a base charging every outcome with unbounded
  sizes of positive base mass, on checkpoints with slack, at `δ > 0` and `η > 0`: at every stage
  of the sweep at `C` a level qualifies, the stage law has finite largest density ratio, and the
  run reads at most `δ` at the end of the stage (by strong induction,
  `CappedRamp.stageLaws_maxDensityRatio_ne_top_and_runReading_le`).
* `Skeleton.ratioCap_frontier_of_derivations`,
  `Skeleton.ratioCap_budget_sweep_of_derivations`,
  `Skeleton.ratioCap_stageLaws_qualifying_of_derivations` — the statements on the
  derivations of a grammar with a proper, strictly positive, subcritical base, the node count as
  the size, at every ratio cap; the budget statement and the qualifying statement on a productive
  grammar, the sweep statements when a cyclic component is reachable from the start.

## Modeling decisions

* **The cap through the interface only.** The cap enters through the stage objects of
  `SizeCapStages` and the certificate lemmas of `SizeCapCertificate` (finiteness of the sharp
  certificate, its comparison with the crude bound), which read the interface fields; no particular
  cap is read. At `CappedRamp.RatioCap.ramp` the stage laws are `Ramp.stageLaws`.
* **Cap-free steps by name.** The bound on the least strength through one competitor, the strict
  attainability in the truncated families, the monotonicity of the crude bound in the strength,
  the budget from earlier stages and the density ratio of a ramp are those of
  `RampBudgetAttainability` and `Ramp`.
* **Generic, then derivations.** On the derivations the base is the derivation law of strictly
  positive subcritical rows (which charges every derivation), the size is the node count, and "the
  sizes of positive base mass are unbounded" is a cyclic component reachable from the start.
* **Hypotheses of the frontier.** The history's laws have finite largest density ratios against
  the base; along the sweep this holds by induction, each earlier stage law being a ramp, whose
  density ratio is at most `e^{λΛ}`.
* **Laws named, not built.** Every law here is a member of the size family NAMED by an extremal
  property; nothing edits a probability. A stage law is drawn from the draw law of the node
  counter's conditional rows at its frontier (`Skeleton.stage_drawLaw_theory`); the door share
  vector pricing it is not formed.

## Scope

* Existence of a qualifying level is proved under strict attainability and finite history
  density ratios; along the sweep, only when the sizes of positive base mass are unbounded (a
  cyclic component reachable). With bounded sizes (the acyclic case) nothing here says whether a
  level qualifies or bounds the fallback's reading.
* No bound on the frontier, the least strength or the stage laws' relative entropy in terms of the
  run's length is proved here, at any cap.
* The frontier statement on the derivations holds at any stage of a slack clock with any earlier
  laws, given their finite density ratios; the strict attainability there is a hypothesis.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, repeat budget, ratio cap, least strength, frontier, sharp certificate, truncation
gap, sweep, strong induction
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

universe u

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type u}

/-! ### A qualifying level at a ratio cap -/

/-- **A member strictly within the budget bounds the least strength from a level on** (no cap is
read). Against a base charging every outcome, a history of probability laws and a stage of at
least one draw: if the budget `δ` is strictly attainable in the size family, some member `Q` of
every family truncated at a level `J ≥ J₀` reads below `δ`, and the least strength `λ(J)` is at
most one constant `B` at every `J ≥ J₀`. -/
theorem exists_isMember_leastStrength_le (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ}
    (hm : 1 ≤ m) {δ : ℝ}
    (hstrict : ∃ Q, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz ⊤) Q ∧ R.reading F
        Q m < δ) :
    ∃ (J₀ : ℕ) (Q : Measure T) (B : ℝ≥0),
      (∀ J : ℕ, J₀ ≤ J → ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q) ∧
      R.reading F Q m < δ ∧ ∀ J : ℕ, J₀ ≤ J → Ramp.leastStrength P sz J R F m δ ≤ B := by
  obtain ⟨J₀, Q, hmem, hlt⟩ :=
    Ramp.exists_isMember_truncatedSize_reading_lt (P : Measure T) hP sz R F hF m hstrict
  have hKL : InformationTheory.discreteRelEntropy Q P ≠ ⊤ :=
    ClassInvariantLaw.discreteRelEntropy_ne_top_of_finite_range
      (ClassInvariantLaw.finite_range_truncatedSize sz J₀) (hmem J₀ le_rfl)
  exact ⟨J₀, Q, _, hmem, hlt, fun J hJ => Ramp.leastStrength_le_of_isMember_reading_lt P sz J R hF
    hm (hmem J hJ) hKL hlt⟩

/-- **The least strength is eventually bounded** (no cap is read). Against a base charging every
outcome, a history of probability laws and a stage of at least one draw: if the budget `δ` is
strictly attainable in the size family, the least strength in the family truncated at `J` is at most
one constant from some level `J` on. -/
theorem eventually_leastStrength_le (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ}
    (hm : 1 ≤ m) {δ : ℝ}
    (hstrict : ∃ Q, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz ⊤) Q ∧ R.reading F
        Q m < δ) :
    ∃ B : ℝ≥0, ∀ᶠ J : ℕ in atTop, Ramp.leastStrength P sz J R F m δ ≤ B := by
  obtain ⟨J₀, -, B, -, -, hlam⟩ := exists_isMember_leastStrength_le P hP sz R F hF hm hstrict
  exact ⟨B, eventually_atTop.2 ⟨J₀, hlam⟩⟩

/-- **The sharp certificate is finite at every strength and level** when the history's laws have
finite largest density ratios against the base. -/
theorem sharpTailBound_ne_top_of_maxDensityRatio_ne_top (C : RatioCap.{u} T)
    (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (hK : ∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≠ ⊤) (m : ℕ) (lam : ℝ≥0)
    (J : ℕ) : sharpTailBound C P sz R F m lam J ≠ ⊤ :=
  sharpTailBound_ne_top C fun k hk => ne_top_of_le_ne_top (hK k hk)
    (Ramp.tailDensityRatio_le_maxDensityRatio _ _ sz J)

/-- **The truncation gap at the sharp certificate tends to zero at a ratio cap.** Against a base
charging every outcome, a history of probability laws of finite largest density ratios, and a stage
of at least one draw: if the budget `δ` is strictly attainable in the size family, the truncation
gap at the sharp certificate `ς^c_J(λ(J))` at the cap `C` tends to zero as `J` grows, `λ(J)` the
least strength meeting the budget in the family truncated at `J`. -/
theorem tendsto_stageGap_leastStrength (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hK : ∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≠ ⊤) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ}
    (hstrict : ∃ Q, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz ⊤) Q ∧ R.reading F
        Q m < δ) :
    Tendsto (fun J : ℕ => stageGap C P sz R F m
        (Ramp.leastStrength P sz J R F m δ).toNNReal J
        (sharpTailBound C P sz R F m (Ramp.leastStrength P sz J R F m δ).toNNReal
          J).toReal)
      atTop (𝓝 0) := by
  obtain ⟨J₀, -, B, -, -, hlam⟩ := exists_isMember_leastStrength_le P hP sz R F hF hm hstrict
  have := nonempty_of_isProbabilityMeasure (P : Measure T)
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) m
  have hcrude : Tendsto (fun J : ℕ =>
      (Ramp.crudeTailBound (P : Measure T) sz R F m B J).toReal) atTop (𝓝 0) := by
    have hA : ((F.drawCount + m - 1 : ℕ) : ℝ≥0∞) *
        max (ENNReal.ofReal (Real.exp (B * R.bound F m)))
          (F.stages.sup fun k => RepeatPenalty.maxDensityRatio (F.law k) P) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (max_ne_top ENNReal.ofReal_ne_top ?_)
      rw [← lt_top_iff_ne_top, Finset.sup_lt_iff bot_lt_top]
      exact fun k hk => lt_top_iff_ne_top.2 (hK k hk)
    have h := ENNReal.Tendsto.const_mul
      (Ramp.tendsto_one_sub_sum_measure_sizeClass (P : Measure T) sz) (Or.inr hA)
    rw [mul_zero] at h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at this
    exact this
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ,
      φ = fun t => 2 * B * t + B * (2 * R.bound F m * (Real.exp (2 * B * t) - 1)) := ⟨_, rfl⟩
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  have hup : Tendsto (fun J : ℕ =>
      φ (Ramp.crudeTailBound (P : Measure T) sz R F m B J).toReal) atTop (𝓝 0) := by
    have := (hφc.tendsto 0).comp hcrude
    rwa [show φ 0 = 0 by simp [hφ]] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun J => Ramp.sharpGap_nonneg (NNReal.coe_nonneg _) hΛ
      (gapConstant_nonneg C P sz R F m _ J) ENNReal.toReal_nonneg) ?_
  refine eventually_atTop.2 ⟨J₀, fun J hJ => ?_⟩
  set l := (Ramp.leastStrength P sz J R F m δ).toNNReal with hl
  have hlB : l ≤ B := by
    simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top (hlam J hJ)
  set c := gapConstant C P sz R F m l J
  have hc : 0 ≤ c := gapConstant_nonneg C P sz R F m l J
  have hs : (sharpTailBound C P sz R F m l J).toReal ≤
      (Ramp.crudeTailBound (P : Measure T) sz R F m B J).toReal :=
    ENNReal.toReal_mono (Ramp.crudeTailBound_ne_top (fun k hk => hK k hk) m B J)
      ((sharpTailBound_le_crudeTailBound C P sz R F m l J).trans
        (Ramp.crudeTailBound_le_of_le (P : Measure T) sz R F m hlB hΛ J))
  have h1 : Ramp.sharpGap l (R.bound F m) c (sharpTailBound C P sz R F m l J).toReal ≤
      Ramp.sharpGap B (R.bound F m) c (sharpTailBound C P sz R F m l J).toReal :=
    Ramp.sharpGap_le_of_le (NNReal.coe_nonneg _) (by exact_mod_cast hlB) hΛ hc
      ENNReal.toReal_nonneg
  have h2 : Ramp.sharpGap B (R.bound F m) c (sharpTailBound C P sz R F m l J).toReal ≤
      Ramp.sharpGap B (R.bound F m) c
        (Ramp.crudeTailBound (P : Measure T) sz R F m B J).toReal :=
    Ramp.monotoneOn_sharpGap (NNReal.coe_nonneg _) hΛ hc
      (Set.mem_Ici.2 ENNReal.toReal_nonneg) (Set.mem_Ici.2 ENNReal.toReal_nonneg) hs
  have h3 : Ramp.sharpGap B (R.bound F m) c
        (Ramp.crudeTailBound (P : Measure T) sz R F m B J).toReal ≤
      φ (Ramp.crudeTailBound (P : Measure T) sz R F m B J).toReal := by
    rw [hφ, Ramp.sharpGap]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_left _ _) B.coe_nonneg)
  exact h1.trans (h2.trans h3)

/-- **The frontier exists at a ratio cap: a level qualifies.** Against a base charging every
outcome, a history of probability laws of finite largest density ratios, and a stage of at least
one draw: if the budget `δ` is strictly attainable in the size family, some level qualifies at
`C` at every tolerance `η > 0`. -/
theorem exists_isQualifyingLevel (C : RatioCap.{u} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k))
    (hK : ∀ k ∈ F.stages, RepeatPenalty.maxDensityRatio (F.law k) P ≠ ⊤) {m : ℕ} (hm : 1 ≤ m)
    {δ η : ℝ} (hη : 0 < η)
    (hstrict : ∃ Q, ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz ⊤) Q ∧ R.reading F
        Q m < δ) :
    ∃ J : ℕ, IsQualifyingLevel C P sz R δ η F m J := by
  obtain ⟨J₀, Q, B, hmem, hlt, hlam⟩ := exists_isMember_leastStrength_le P hP sz R F hF hm hstrict
  have hgap := tendsto_stageGap_leastStrength C P hP sz R F hF hK hm hstrict
  obtain ⟨J, hJ, hJη⟩ := ((eventually_ge_atTop (max J₀ 1)).and
    ((tendsto_order.1 hgap).2 η hη)).exists
  exact ⟨J, le_trans (le_max_right _ _) hJ, ⟨Q, hmem J (le_trans (le_max_left _ _) hJ), hlt.le⟩,
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hlam J (le_trans (le_max_left _ _) hJ)),
    sharpTailBound_ne_top_of_maxDensityRatio_ne_top C P sz R F hK m _ J, hJη.le⟩

/-! ### Along the sweep at a ratio cap -/

variable {N : ℕ → ℕ} {σ : ℝ}

/-- **A stage of the sweep at a ratio cap qualifies once the earlier stages kept the invariant.**
Against a base charging every outcome with unbounded sizes of positive base mass, on checkpoints
with slack, at `δ > 0` and `η > 0`: if every stage law before `i` has finite largest density
ratio against the base and the run read at most `δ` at the end of each of those stages, a level
qualifies at `C` at stage `i`. -/
theorem stageLaws_exists_isQualifyingLevel_of_forall_lt (C : RatioCap.{0} T)
    (P : ProbabilityMeasure T) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i : ℕ)
    (ih : ∀ i' < i,
      RepeatPenalty.maxDensityRatio (stageLaws C P sz R δ η N i' : Measure T) P ≠ ⊤ ∧
      R.runReading (runDrawFamily N (stageLaws C P sz R δ η N) (N (i' + 1))) ≤ δ) :
    ∃ J, IsQualifyingLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) i)
      (stageDrawCount N (N (i + 1)) i) J := by
  have hF := fun k (_ : k ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) i).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) i k
  have hK : ∀ k ∈ (earlierStages N (stageLaws C P sz R δ η N) i).stages,
      RepeatPenalty.maxDensityRatio ((earlierStages N (stageLaws C P sz R δ η N) i).law k) P ≠
        ⊤ :=
    fun k _ => (ih k k.2).1
  have hstrict := ((Ramp.budget_of_earlierStages (P : Measure T) sz hN R
    (stageLaws C P sz R δ η N) i hδ fun i' hi' => (ih i' hi').2).2.2 hunb).1
  exact exists_isQualifyingLevel C P hP sz R _ hF hK (hN.stageDrawCount_pos i) hη hstrict

/-- **The invariant of the sweep at a ratio cap.** Against a base charging every outcome with
unbounded sizes of positive base mass, on checkpoints with slack, at `δ > 0` and `η > 0`: every
stage law of the sweep at `C` has finite largest density ratio against the base, and the run
reads at most `δ` at the end of every stage. By strong induction on the stage. -/
theorem stageLaws_maxDensityRatio_ne_top_and_runReading_le (C : RatioCap.{0} T)
    (P : ProbabilityMeasure T) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i : ℕ) :
    RepeatPenalty.maxDensityRatio (stageLaws C P sz R δ η N i : Measure T) P ≠ ⊤ ∧
    R.runReading (runDrawFamily N (stageLaws C P sz R δ η N) (N (i + 1))) ≤ δ := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  have hF := fun k (_ : k ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) i).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) i k
  have hm := hN.stageDrawCount_pos i
  have hq := stageLaws_exists_isQualifyingLevel_of_forall_lt C P hP sz hunb R hN hδ hη i ih
  have hlaw := (stageLaws_eq C P sz R δ η N i).trans (stageLawStep_of_exists C P sz R δ η _ _ hq)
  have hspec := (truncationLevel_spec C P sz R δ η _ _ hq).1
  refine ⟨?_, ?_⟩
  · rw [hlaw]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Ramp.maxDensityRatio_truncatedProjection_le P sz _ R hF hm _)
  · rw [← Ramp.reading_earlierStages_eq_runReading hN R, hlaw]
    exact (Ramp.isLeast_leastStrength P sz _ R hF hm hspec.2.2.1).1

/-- **Every stage of the sweep at a ratio cap qualifies.** Against a base charging every outcome
with unbounded sizes of positive base mass, on checkpoints with slack, at a budget `δ > 0` and a
tolerance `η > 0`: at every stage `i` of the sweep at the cap `C` a level qualifies at `C`. -/
theorem stageLaws_exists_isQualifyingLevel (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i : ℕ) :
    ∃ J, IsQualifyingLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) i)
      (stageDrawCount N (N (i + 1)) i) J :=
  stageLaws_exists_isQualifyingLevel_of_forall_lt C P hP sz hunb R hN hδ hη i fun i' _ =>
    stageLaws_maxDensityRatio_ne_top_and_runReading_le C P hP sz hunb R hN hδ hη i'

/-- **The stage laws of the sweep at a ratio cap have finite largest density ratio against the
base**, when the base charges every outcome and has unbounded sizes of positive base mass, on
checkpoints with slack, at a budget `δ > 0` and a tolerance `η > 0`. -/
theorem stageLaws_maxDensityRatio_ne_top (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i : ℕ) :
    RepeatPenalty.maxDensityRatio (stageLaws C P sz R δ η N i : Measure T) P ≠ ⊤ :=
  (stageLaws_maxDensityRatio_ne_top_and_runReading_le C P hP sz hunb R hN hδ hη i).1

/-- **The repeat budget along the sweep at a ratio cap.** Against a base charging every outcome with
unbounded sizes of positive base mass, on checkpoints with slack, at a budget `δ > 0` and a
tolerance `η > 0`, the run of the stage laws reads at most `δ` at the end of every stage. -/
theorem stageLaws_runReading_le (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (hunb : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Infinite) (R : RepeatMeasure T)
    (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i : ℕ) :
    R.runReading (runDrawFamily N (stageLaws C P sz R δ η N) (N (i + 1))) ≤ δ :=
  (stageLaws_maxDensityRatio_ne_top_and_runReading_le C P hP sz hunb R hN hδ hη i).2

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The frontier exists on the derivations, at a ratio cap.** On a grammar with a proper,
strictly positive, subcritical base, for every repeat measure and every ratio cap `C`, at stage `j`
of a slack clock whose history's laws have finite largest density ratios against the base: if the
budget `δ` is strictly attainable in the size family, the least strength `λ(J)` is eventually
bounded in `J`, the sharp certificate at `λ(J)` and at `C` is eventually finite, the truncation gap
at it tends to zero, and some level qualifies at `C` at the tolerance `η > 0`. -/
theorem ratioCap_frontier_of_derivations {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : DrawFamily (G.Derivation s) (Fin j)) (hhist : hist = earlierStages N law j)
    (nj : ℕ) (hnj : nj = stageDrawCount N (N (j + 1)) j) (δ : ℝ) {η : ℝ} (hη : 0 < η)
    (hK : ∀ i : Fin j,
      RepeatPenalty.maxDensityRatio (hist.law i) (Pm : Measure (G.Derivation s)) ≠ ⊤)
    (hstrict : ∃ Q : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s)) (truncatedSize
          DerivationLaw.nodeCount ⊤) Q ∧
      R.reading hist Q nj < δ) :
    (∃ B : ℝ≥0, ∀ᶠ J : ℕ in atTop,
      Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ ≤ B) ∧
    (∀ᶠ J : ℕ in atTop,
      CappedRamp.sharpTailBound C Pm DerivationLaw.nodeCount R hist nj
        (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ).toNNReal J ≠
          ⊤) ∧
    Tendsto (fun J : ℕ => CappedRamp.stageGap C Pm DerivationLaw.nodeCount R hist nj
        (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ).toNNReal J
        (CappedRamp.sharpTailBound C Pm DerivationLaw.nodeCount R hist nj
          (Ramp.leastStrength Pm DerivationLaw.nodeCount J R hist nj δ).toNNReal
          J).toReal)
      atTop (𝓝 0) ∧
    ∃ J : ℕ,
      CappedRamp.IsQualifyingLevel C Pm DerivationLaw.nodeCount R δ η hist nj J := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hF : ∀ k ∈ hist.stages, IsProbabilityMeasure (hist.law k) := by
    rw [hhist]
    exact fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ nj := by
    rw [hnj]
    exact hN.stageDrawCount_pos j
  exact ⟨CappedRamp.eventually_leastStrength_le Pm hP DerivationLaw.nodeCount R hist hF hm hstrict,
    Eventually.of_forall fun J => CappedRamp.sharpTailBound_ne_top_of_maxDensityRatio_ne_top C Pm
      DerivationLaw.nodeCount R hist (fun k _ => hK k) nj _ J,
    CappedRamp.tendsto_stageGap_leastStrength C Pm hP DerivationLaw.nodeCount R hist hF
      (fun k _ => hK k) hm hstrict,
    CappedRamp.exists_isQualifyingLevel C Pm hP DerivationLaw.nodeCount R hist hF
      (fun k _ => hK k) hm hη hstrict⟩

/-- **The repeat budget along the sweep on the derivations, at a ratio cap.** On a productive
grammar with a proper, strictly positive, subcritical base, on a slack clock `N`, at a budget
`δ > 0`: if the run with the laws `law` read at most `δ` at the end of every stage before `j`, the
history of stage `j` has run total at most `δ` times its draws and less than `δ·N (j + 1)`, and with
a cyclic component reachable from the start the budget is strictly attainable at stage `j` in the
size family and in its truncation at every large enough `J`. Along the sweep at every ratio cap `C`,
at every tolerance `η > 0` and with a cyclic component reachable, every stage reads at most `δ` at
its end and the budget is strictly attainable at every stage. -/
theorem ratioCap_budget_sweep_of_derivations (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s)) (j : ℕ)
    (hist : DrawFamily (G.Derivation s) (Fin j)) (hhist : hist = earlierStages N law j)
    (nj : ℕ) (hnj : nj = stageDrawCount N (N (j + 1)) j) {δ : ℝ} (hδ : 0 < δ) :
    ((∀ i < j, R.runReading (runDrawFamily N law (N (i + 1))) ≤ δ) →
      R.total hist ≤ δ * hist.drawCount ∧
      R.total hist < δ * N (j + 1) ∧
      (¬ Condensation.IsAcyclicBelow G s →
        (∃ Q : Measure (G.Derivation s),
          ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (truncatedSize DerivationLaw.nodeCount ⊤) Q ∧
          R.reading hist Q nj < δ) ∧
        ∀ᶠ J : ℕ in atTop, ∃ Q : Measure (G.Derivation s),
          ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
            (truncatedSize DerivationLaw.nodeCount J) Q ∧
          R.reading hist Q nj < δ)) ∧
    ∀ η : ℝ, 0 < η → ¬ Condensation.IsAcyclicBelow G s → ∀ i : ℕ,
      R.runReading (runDrawFamily N
        (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) (N (i + 1))) ≤ δ ∧
      (∃ Q : Measure (G.Derivation s),
        ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (truncatedSize DerivationLaw.nodeCount ⊤) Q ∧
        R.reading (earlierStages N
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) i) Q
          (stageDrawCount N (N (i + 1)) i) < δ) ∧
      ∀ᶠ J : ℕ in atTop, ∃ Q : Measure (G.Derivation s),
        ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (truncatedSize DerivationLaw.nodeCount J) Q ∧
        R.reading (earlierStages N
            (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) i) Q
          (stageDrawCount N (N (i + 1)) i) < δ := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hunb : ¬ Condensation.IsAcyclicBelow G s →
      {n | (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠
        0}.Infinite := fun hcyc => by
    rw [hPm]
    exact G.infinite_setOf_measure_nodeCount_ne_zero hG hcyc hPp hPpos hPsub
  refine ⟨fun h => ?_, fun η hη hcyc i => ?_⟩
  · subst hhist hnj
    have hb := Ramp.budget_of_earlierStages (Pm : Measure (G.Derivation s))
      DerivationLaw.nodeCount hN R law j hδ h
    exact ⟨hb.1, hb.2.1, fun hcyc => hb.2.2 (hunb hcyc)⟩
  · have hrr := CappedRamp.stageLaws_runReading_le C Pm hP DerivationLaw.nodeCount (hunb hcyc)
      R hN hδ hη
    have hb := (Ramp.budget_of_earlierStages (Pm : Measure (G.Derivation s))
      DerivationLaw.nodeCount hN R
      (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) i hδ
      fun i' _ => hrr i').2.2 (hunb hcyc)
    exact ⟨hrr i, hb.1, hb.2⟩

/-- **Every stage of the sweep at a ratio cap qualifies, on the derivations.** On a productive
grammar with a proper, strictly positive, subcritical base and a cyclic component reachable from the
start, for every repeat measure and every ratio cap `C`, on a slack clock, at a budget `δ > 0` and
a tolerance `η > 0`: at every stage of the sweep at `C` some level qualifies at `C`. -/
theorem ratioCap_stageLaws_qualifying_of_derivations (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (i : ℕ) :
    ∃ J, CappedRamp.IsQualifyingLevel C Pm DerivationLaw.nodeCount R δ η
      (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) i)
      (stageDrawCount N (N (i + 1)) i) J := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hunb : {n | (Pm : Measure (G.Derivation s)) (DerivationLaw.nodeCount ⁻¹' {n}) ≠
      0}.Infinite := by
    rw [hPm]
    exact G.infinite_setOf_measure_nodeCount_ne_zero hG hcyc hPp hPpos hPsub
  exact CappedRamp.stageLaws_exists_isQualifyingLevel C Pm hP DerivationLaw.nodeCount hunb R hN hδ
    hη i

end Skeleton

end PricedGrammars
