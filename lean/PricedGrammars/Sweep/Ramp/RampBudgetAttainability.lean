/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapStages
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.BoundedDensityRatio
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Sweep.StageDrawCountBounds
import PricedGrammars.Sweep.StageReadingBounds

/-!
# The repeat budget of a staged run over a repeat measure: nesting, attainability along the sweep,
  and the frontier of a stage

A run draws in stages at checkpoints with slack; stage `j` draws `n_j` times from its law against
the history of the earlier stages, and a repeat measure `ℛ` (`RepeatMeasure`) reads
the run's repeats. The law of each stage is chosen against the earlier stages under a budget `δ`
on the reading (`Ramp.stageLaws`): the ramp of the family truncated at the least
qualifying level `J`, at the least strength `λ(J)` whose ramp keeps the reading `ℛ(N; ·)` within
`δ`, a level qualifying when the truncation gap read at the sharp certificate `ς^c_J(λ(J))` is
within the tolerance `η`.

This module names the frontier of a stage of any sequence of stage laws, and supplies ingredients
toward showing that the construction runs. **Nesting:** every repeat measure adds a stage as `m`
times its stage part, and the stage part does not fall when the history grows or the stage
lengthens; hence, when the history of stage `j` reads at most `δ` per draw and stage `j`'s own law
spends at least the whole budget, every law meeting stage `j + 1`'s budget meets stage `j`'s, and a
finite positive least strength spends exactly the whole budget. **Attainability:** if some member of
the family keeps the reading strictly within the budget, so does a member of every truncated family
from some level on, and a member within the budget bounds the least strength. Along the sweep, if
the run read at most `δ` at the end of every earlier stage, the history's run total is at most `δ`
times its draws, hence below `δ·N (j + 1)`; when the sizes of positive base mass are unbounded, the
budget is strictly attainable at the stage.

## Main definitions

* `Ramp.stageFrontier` — the frontier `J_j` of stage `j` of a sequence of stage laws
  (`Ramp.truncationLevel` against its history).

## Main results

All over a repeat measure `R` and a probability base.

Nested budgets (checkpoints with slack, any sequence of stage laws):

* `Ramp.lawProfile_earlierStages_succ` — the history of stage `j + 1` is the history of
  stage `j` with stage `j`'s law and draw count added.
* `Ramp.reading_truncatedProjection_eq_of_leastStrength_pos` — a finite positive least strength
  spends the whole budget: the projection there reads exactly `δ` (history of probability laws, a
  stage of at least one draw).
* `Ramp.reading_earlierStages_le_of_succ` — the nesting at one stage: if the history of
  stage `j` has total at most `δ` times its draws and stage `j`'s law reads at least `δ`, every
  probability law meeting stage `j + 1`'s budget meets stage `j`'s.

Attainability of the budget (a countable set with measurable singletons):

* `Ramp.leastStrength_le_of_isMember_reading_lt` — a member `Q` of the family truncated
  at `J`, of finite relative entropy `K`, with reading `ℛ(N; Q) < δ`, bounds the least strength
  by `m K / (N (δ − ℛ(N; Q))) + 1` (history of probability laws, a stage of at least one draw).
* `Ramp.leastStrength_le_of_spread` — at a stage of at least one draw with `δ > 0`, whose history
  consists of probability laws and has run total at most `δ` times its draws, a size `n` spread at
  the count and a level `J > n`: the least strength at `J` is finite and at most
  `2 ln(1/p_n)/δ + 1`, and some law of the family at `J` reads below `δ`.
* `Ramp.exists_isMember_truncatedSize_reading_lt` — against a base charging every outcome, over a
  history of probability laws, strict attainability in the size family gives a member strictly
  within the budget in every truncated family from a level on.
* `Ramp.total_earlierStages_le_of_runReading_le` — on checkpoints with slack, if the run
  read at most `δ` at the end of every stage before `j`, the history of stage `j` has run total at
  most `δ` times its draws.
* `Ramp.budget_of_earlierStages` — the same, the strict bound `h < δ·N (j + 1)` at
  `δ > 0`, and, with unbounded sizes of positive base mass, strict attainability at stage `j` in
  the size family and in every truncated family from a level on.

## Modeling decisions

* **Generic, then derivations.** The statements take a set of outcomes (countable, with
  measurable points, where the least strength is read), a probability base, a size map and any
  repeat measure; nothing about a grammar enters them. On the derivations the base is the
  derivation law of strictly positive subcritical rows (which charges every derivation), the size
  is the node count, and "the sizes of positive base mass are unbounded" is a cyclic component
  reachable from the start.
* **Only the interface.** The one-stage nesting uses the fields `histTotal_cons`,
  `stagePart_le_cons` and `stagePart_mono` of `RepeatMeasure`: the run total of a
  history extended by a stage, and the stage part not falling as the history grows and as the
  stage lengthens. No property of a particular repeat measure is used.
* **Budgets read against the run's own history.** "Stage `j`'s budget met by `Q`" is
  `R.reading (StageClock.earlierStages N law j) Q n_j ≤ δ`, `n_j` the stage's draws among the
  first `N (j + 1)` (`StageClock.stageDrawCount`).
* **"The run read at most `δ` at the end of stage `i`"** is `R.runReading` of the run's first
  `N (i + 1)` draws (`StageClock.runDrawFamily`); on checkpoints with slack it is the reading
  by which stage `i`'s law is chosen.
* **The frontier is read off any sequence of laws.** It takes the base, the size map, the repeat
  measure, the budget, the tolerance, the clock `N` and an arbitrary sequence of stage laws; it is
  an abbreviation of `Ramp.truncationLevel` at the history of the stages before `j`.
* **The sharp certificate qualifies.** The qualification is `Ramp.IsQualifyingLevel`,
  which reads the truncation gap at `Ramp.sharpTailBound`. The crude bound
  `Ramp.crudeTailBound` enters here only through its monotonicity in the strength
  (`Ramp.crudeTailBound_le_of_le`); that the gap tends to zero is not stated here.
* **One stage at a time.** Every statement is about one stage given its history; no induction
  along the sweep is carried out here.
* **Laws named, not built.** Every law here is a member of the size family NAMED by an extremal
  property (the truncated projection at the least strength), or an argument; nothing edits a
  probability. A stage law is drawn from the draw law of the node counter's conditional rows at its
  frontier (`Skeleton.stage_drawLaw_theory`); the door share vector pricing it is not formed.

## Scope

* No guarantee of a budgeted sweep is stated: nothing says that some level qualifies
  (`Ramp.IsQualifyingLevel`), that every stage of the sweep qualifies, that a sweep's
  stage law is the ramp at the least strength, or that the run reads at most `δ` at its end.
* Strict attainability along the sweep is proved only when the sizes of positive base mass are
  unbounded (a cyclic component reachable); with bounded sizes (the acyclic case) nothing is said
  here.
* The one-stage nesting is conditional on its two hypotheses (the history of stage `j` within
  budget, stage `j`'s law spending at least the whole budget); they are not instantiated along the
  sweep's own stage laws. The budget-spending statement needs a finite, strictly positive least
  strength. Nothing here says the least strength itself is monotone along the stages.
* Each bound on the least strength is an upper bound through one competitor; no lower bound, no
  exact value and no rate in `J` or in the stage is proved here. No statement here is about relative
  entropy beyond that bound.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, repeat budget, staged run, nested budgets, least strength, frontier, sharp
certificate, truncation gap, budgeted sweep
-/

@[expose] public section
section BudgetAttainability

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T]

/-- **The history of stage `j + 1`, as a law profile**: on checkpoints with slack, the history of
stage `j` with stage `j`'s law and draw count added. -/
lemma lawProfile_earlierStages_succ {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure T) (j : ℕ) :
    (earlierStages N law (j + 1)).lawProfile =
      ((law j : Measure T), stageDrawCount N (N (j + 1)) j) ::ₘ
        (earlierStages N law j).lawProfile := by
  simp only [DrawFamily.lawProfile, earlierStages, Fin.univ_val_map, List.ofFn_succ',
    List.concat_eq_append, ← Multiset.coe_add, Multiset.coe_singleton]
  rw [add_comm, Multiset.singleton_add]
  congr 1
  · simp only [Fin.val_last]
    rw [stageDrawCount_earlierStages_succ hN le_rfl]
  · congr 1
    refine List.ofFn_inj.2 (funext fun i => ?_)
    simp only [Fin.val_castSucc]
    rw [stageDrawCount_earlierStages_succ hN i.2.le]

/-- **The budgets nest at one stage, over a repeat measure.** On checkpoints with slack, for any
stage laws: if the history of stage `j` has run total at most `δ` times its draws and stage `j`'s
own law reads at least `δ`, every probability law meeting stage `j + 1`'s budget meets stage
`j`'s. -/
theorem reading_earlierStages_le_of_succ {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (R : RepeatMeasure T) (law : ℕ → ProbabilityMeasure T) (j : ℕ) {δ : ℝ}
    (hhist : R.total (earlierStages N law j) ≤ δ * (earlierStages N law j).drawCount)
    (htight : δ ≤ R.reading (earlierStages N law j) (law j) (stageDrawCount N (N (j + 1)) j))
    (Q : Measure T) [IsProbabilityMeasure Q]
    (hQ : R.reading (earlierStages N law (j + 1)) Q (stageDrawCount N (N (j + 1 + 1)) (j + 1)) ≤
      δ) :
    R.reading (earlierStages N law j) Q (stageDrawCount N (N (j + 1)) j) ≤ δ := by
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hF' := fun i (_ : i ∈ (StageClock.earlierStages N law (j + 1)).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law (j + 1) i
  have hp := isLawProfile_lawProfile hF
  have hprof := lawProfile_earlierStages_succ hN law j
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  have hsum := stageDrawCount_add_drawCount_earlierStages N law (j + 1)
  have hdc' := drawCount_earlierStages_succ hN law j
  have h2 := RepeatPenalty.two_mul_drawCount_earlierStages_le hN law (j + 1)
  have hsum0 := stageDrawCount_add_drawCount_earlierStages N law j
  set H := earlierStages N law j with hH
  set H' := earlierStages N law (j + 1) with hH'
  set m := stageDrawCount N (N (j + 1)) j with hmdef
  set m' := stageDrawCount N (N (j + 1 + 1)) (j + 1) with hm'def
  have hmm : m ≤ m' := by omega
  have hdD : H'.drawCount = H.drawCount + m := by omega
  -- the run total of the longer history
  have htot : R.total H' = R.total H + m * R.stagePart H m (law j) := by
    rw [RepeatMeasure.total, hprof, R.histTotal_cons _ _ _ hp inferInstance]
    rfl
  -- the stage part does not fall
  have hst : R.stagePart H m Q ≤ R.stagePart H' m' Q := by
    have h1 := R.stagePart_le_cons H.lawProfile (law j) Q m m hp inferInstance inferInstance
    have h2 := R.stagePart_mono ((((law j : Measure T)), m) ::ₘ H.lawProfile) Q m m'
      (hp.cons _ _) inferInstance hmm
    change stagePartOf R.gradient H.lawProfile m Q ≤ stagePartOf R.gradient H'.lawProfile m' Q
    rw [hprof]
    exact h1.trans h2
  rw [R.reading_eq hF _ m] at htight ⊢
  rw [R.reading_eq hF' Q m', htot, hdD] at hQ
  set h := R.total H
  set D : ℝ := (H.drawCount : ℝ)
  set c := R.stagePart H m (law j)
  set a := R.stagePart H m Q
  set b := R.stagePart H' m' Q
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0' : (1 : ℝ) ≤ m' := by exact_mod_cast hm.trans hmm
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hpos : (0 : ℝ) < D + m := by linarith
  have hpos' : (0 : ℝ) < ((H.drawCount + m : ℕ) : ℝ) + m' := by positivity
  rw [le_div_iff₀ hpos] at htight
  rw [div_le_iff₀ hpos'] at hQ
  push_cast at hQ
  have hb : b ≤ δ := by
    have : (m' : ℝ) * b ≤ m' * δ := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left (hst.trans hb) (by linarith : (0 : ℝ) ≤ m)]

variable [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **A finite positive least strength spends the whole budget**: the projection at the least
strength reads exactly the budget `δ`. Here the base and the laws of the history are probability
laws, and the stage has at least one draw. -/
theorem reading_truncatedProjection_eq_of_leastStrength_pos (P : ProbabilityMeasure T)
    (sz : T → ℕ) (J : ℕ∞) (R : RepeatMeasure T) {F : DrawFamily T κ} {m : ℕ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (hm : 1 ≤ m) {δ : ℝ}
    (h : leastStrength P sz J R F m δ ≠ ⊤) (hpos : 0 < leastStrength P sz J R F m δ) :
    R.reading F (truncatedProjection P sz J R F m (leastStrength P sz J R F m δ).toNNReal) m =
      δ := by
  set lstar := (leastStrength P sz J R F m δ).toNNReal with hlstar
  have hlst := isLeast_leastStrength P sz J R hF hm h
  have hl0 : 0 < lstar := ENNReal.toNNReal_pos hpos.ne' h
  refine le_antisymm hlst.1 (not_lt.1 fun hlt => ?_)
  have hopen : {lam : ℝ≥0 | R.reading F (truncatedProjection P sz J R F m lam) m < δ} ∈
      𝓝 lstar := (isOpen_lt (continuous_reading_minimizer P (truncatedSize sz J) R hF hm)
        continuous_const).mem_nhds hlt
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds hopen ⟨0, hl0⟩
  obtain ⟨l', h1, h2⟩ := exists_between hl
  have h3 : R.reading F (truncatedProjection P sz J R F m l' : Measure T) m < δ :=
    hsub ⟨h1, h2.le⟩
  exact absurd (hlst.2 h3.le) (not_le.2 h2)

end Ramp

end PricedGrammars

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy StageClock

/-! ### The history of a run within the budget -/

/-- **Earlier stages within budget bound the history's run total**: on checkpoints with slack, if
the run read at most `δ` at the end of every stage before `j`, the history of stage `j` has run
total at most `δ` times its draws. -/
theorem total_earlierStages_le_of_runReading_le {T : Type*} [MeasurableSpace T] {N : ℕ → ℕ}
    {σ : ℝ} (hN : IsSlackCheckpoints N σ) (R : RepeatMeasure T) (law : ℕ → ProbabilityMeasure T)
    (j : ℕ) {δ : ℝ} (h : ∀ i < j, R.runReading (runDrawFamily N law (N (i + 1))) ≤ δ) :
    R.total (earlierStages N law j) ≤ δ * (earlierStages N law j).drawCount := by
  cases j with
  | zero =>
    have h0 : (earlierStages N law 0).lawProfile = 0 := by
      simp [DrawFamily.lawProfile, earlierStages]
    have hd : (earlierStages N law 0).drawCount = 0 := by
      simp [DrawFamily.drawCount, earlierStages]
    rw [RepeatMeasure.total, h0, R.histTotal_zero, hd, Nat.cast_zero, mul_zero]
  | succ i =>
    have hread : R.reading (earlierStages N law i) (law i) (stageDrawCount N (N (i + 1)) i) ≤ δ :=
      (reading_earlierStages_eq_runReading hN R law i).symm ▸ h i (Nat.lt_succ_self i)
    have hprof : (earlierStages N law (i + 1)).lawProfile =
        ((earlierStages N law i).extend (law i) (stageDrawCount N (N (i + 1)) i)).lawProfile := by
      rw [DrawFamily.lawProfile_extend, lawProfile_earlierStages_succ hN law i]
    have hd := drawCount_earlierStages_succ hN law i
    have hd' := drawCount_extend_earlierStages N law i
    have hNpos : (0 : ℝ) < N (i + 1) := by exact_mod_cast hN.one_le (i + 1)
    rw [RepeatMeasure.reading, RepeatMeasure.runReading, hd'] at hread
    rw [RepeatMeasure.total, hprof, hd]
    rw [div_le_iff₀ hNpos] at hread
    exact hread

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-! ### A bound on the least strength -/

/-- **A member strictly within the budget bounds the least strength**: if a member `Q` of the family
truncated at `J`, of finite relative entropy `K`, gives the run a reading `ℛ(N; Q) < δ`, the least
strength is at most `m K / (N (δ − ℛ(N; Q))) + 1`, `N = N_F + m` with `N_F` the draws of the history
and `m` those of the stage. The ramp at that strength has `λ·r ≤ K + λ·r(Q)` per draw (it minimises
the penalised objective), so its reading is within `δ`. Here the base and the laws of the history
are probability laws, and the stage has at least one draw. -/
theorem leastStrength_le_of_isMember_reading_lt (P : ProbabilityMeasure T) (sz : T → ℕ)
    (J : ℕ∞) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    {Q : Measure T} (hQ : ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz J) Q)
    (hK : InformationTheory.discreteRelEntropy Q P ≠ ⊤) (hlt : R.reading F Q m < δ) :
    leastStrength P sz J R F m δ ≤
      Real.toNNReal (m * (InformationTheory.discreteRelEntropy Q P).toReal /
        (((F.drawCount : ℝ) + m) * (δ - R.reading F Q m)) + 1) := by
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
  set N : ℝ := (F.drawCount : ℝ) + m with hNdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : 0 < N := by rw [hNdef]; positivity
  set K := (InformationTheory.discreteRelEntropy Q P).toReal
  set r := (R.perDraw F Q m).toReal
  set g := δ - R.reading F Q m with hg
  have hgpos : 0 < g := sub_pos.2 hlt
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ m * K / (N * g) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg m) hK0) (mul_pos hN hgpos).le
  set lam : ℝ≥0 := Real.toNNReal (m * K / (N * g) + 1) with hlam
  have hlamv : (lam : ℝ) = m * K / (N * g) + 1 := Real.coe_toNNReal _ (by positivity)
  have hlampos : (0 : ℝ) < lam := by rw [hlamv]; exact add_pos_of_nonneg_of_pos hq0 one_pos
  have hmin := isMinimizer_truncatedProjection P R sz J hF hm lam
  have hKl := hmin.discreteRelEntropy_ne_top hm
  have hrl := R.perDraw_ne_top (F := F) (truncatedProjection P sz J R F m lam : Measure T) hm
  have hrQ := R.perDraw_ne_top (F := F) Q hm
  have a : (lagrangian (P : Measure T) R F m lam (truncatedProjection P sz J R F m lam)).toReal ≤
      (lagrangian (P : Measure T) R F m lam Q).toReal :=
    ENNReal.toReal_mono (lagrangian_ne_top_of hK hrQ) (hmin.2 Q hQ)
  rw [toReal_lagrangian hKl hrl, toReal_lagrangian hK hrQ] at a
  refine leastStrength_le (lam := lam) ?_
  rw [reading_eq_mul_toReal_perDraw R hF _ hm, div_le_iff₀ hN]
  have hrep := reading_eq_mul_toReal_perDraw R hF Q hm
  have hδ : δ * N = m * r + g * N := by
    rw [hg, hrep]; field_simp; ring
  have hKl0 : 0 ≤
      (InformationTheory.discreteRelEntropy (truncatedProjection P sz J R F m lam : Measure T)
          P).toReal :=
    ENNReal.toReal_nonneg
  have hlK : m * K ≤ lam * (N * g) := by
    have : m * K / (N * g) ≤ lam := by rw [hlamv]; linarith
    rwa [div_le_iff₀ (by positivity)] at this
  set rl := (R.perDraw F (truncatedProjection P sz J R F m lam : Measure T) m).toReal
  have h1 : (lam : ℝ) * rl ≤ K + lam * r := by linarith
  have h2 : (lam : ℝ) * (m * rl) ≤ lam * (m * r + g * N) := by nlinarith
  rw [hδ]
  exact le_of_mul_le_mul_left h2 hlampos

/-- **The least strength at a level above a spread size.** At a stage whose history consists of
probability laws with run total `h ≤ δ·N_hist`, with `m ≥ 1` draws (`N = N_hist + m`), at `δ > 0`:
let the size `n` be spread at the count (every outcome `τ` of size `n` has `(2N/δ)·P(τ) ≤ p_n`, with
`p_n > 0` the mass of that size under the probability base `P`) and `J > n`. Then some law of the
family of the size truncated at `J` reads below `δ`, and the least strength at `J` is finite and at
most `2 ln(1/p_n)/δ + 1`. -/
theorem leastStrength_le_of_spread (P : ProbabilityMeasure T)
    (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) (hh : R.total F ≤ δ * F.drawCount) {n : ℕ}
    (hpn : (P : Measure T) (sz ⁻¹' {n}) ≠ 0)
    (hn : ∀ τ, sz τ = n → ENNReal.ofReal (2 * (F.drawCount + m) / δ) * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n}))
    {J : ℕ} (hnJ : n < J) :
    (∃ Q : Measure T, IsMember (P : Measure T) (truncatedSize sz J) Q ∧ R.reading F Q m < δ) ∧
      (Ramp.leastStrength P sz J R F m δ).toReal ≤
        2 * -Real.log ((P : Measure T) (sz ⁻¹' {n})).toReal / δ + 1 ∧
      Ramp.leastStrength P sz J R F m δ ≠ ⊤ := by
  set D : ℝ := (F.drawCount : ℝ) with hD
  set pn : ℝ := ((P : Measure T) (sz ⁻¹' {n})).toReal with hpndef
  have hpn0 : 0 < pn := ENNReal.toReal_pos hpn (measure_ne_top _ _)
  have hpn1 : pn ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  set ℓ : ℝ := -Real.log pn with hℓ
  have hℓ0 : 0 ≤ ℓ := neg_nonneg.2 (Real.log_nonpos hpn0.le hpn1)
  set Λ₀ : ℝ := 2 * ℓ / δ + 1 with hΛ₀
  have hΛ₀1 : 1 ≤ Λ₀ := by
    have : 0 ≤ 2 * ℓ / δ := by positivity
    linarith
  have hDm : 0 < D + m := by positivity
  -- the count, raised to `1` where the budget exceeds `2N`
  set X : ℝ := max 1 (2 * (D + m) / δ) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXpos : 0 < X := by linarith
  have hnX : ∀ τ, sz τ = n → ENNReal.ofReal X * (P : Measure T) {τ} ≤
      (P : Measure T) (sz ⁻¹' {n}) := fun τ hτ => by
    rcases max_choice (1 : ℝ) (2 * (D + m) / δ) with h | h <;> rw [hX, h]
    · simpa using measure_mono (μ := (P : Measure T)) (Set.singleton_subset_iff.2
        (show τ ∈ sz ⁻¹' {n} from hτ))
    · exact hn τ hτ
  -- the competitor concentrated on the size `n`
  obtain ⟨Q, hQmem, hQX, hQd⟩ := RepeatPenalty.exists_isMember_concentrated (P : Measure T) sz
    (J := (J : ℕ∞)) (by exact_mod_cast hnJ) (X := ENNReal.ofReal X)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hX1) ENNReal.ofReal_ne_top hpn hnX
  have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQmem)
  have hQX' : ∀ τ, Q {τ} ≤ ENNReal.ofReal X⁻¹ := fun τ => by
    rw [ENNReal.ofReal_inv_of_pos hXpos]
    exact hQX τ
  have hstage := Ramp.mul_stagePart_le_of_le_inv R hF m Q hXpos hQX'
  have hcnt : (((F.drawCount + (m - 1) : ℕ)) : ℝ) ≤ D + m := by
    push_cast [Nat.cast_sub hm]
    linarith
  have hsδ : R.stagePart F m Q ≤ δ / 2 := by
    have h1 : 2 * (D + m) / δ * R.stagePart F m Q ≤ D + m :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (R.stagePart_nonneg hF m Q)).trans
        (hstage.trans hcnt)
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h1
    exact le_of_mul_le_mul_left (by linarith) hDm
  have hread := R.reading_eq hF Q m
  have hgapδ : δ * m / (2 * (D + m)) ≤ δ - R.reading F Q m := by
    rw [hread]
    have hnum : R.total F + m * R.stagePart F m Q ≤ δ * D + m * (δ / 2) := by
      have := mul_le_mul_of_nonneg_left hsδ (by positivity : (0 : ℝ) ≤ m)
      linarith
    have h1 : (R.total F + m * R.stagePart F m Q) / (D + m) ≤ (δ * D + m * (δ / 2)) / (D + m) :=
      div_le_div_of_nonneg_right hnum hDm.le
    have h2 : (δ * D + m * (δ / 2)) / (D + m) = δ - δ * m / (2 * (D + m)) := by
      field_simp
      ring
    linarith
  have hlt : R.reading F Q m < δ := by
    have : 0 < δ * m / (2 * (D + m)) := by positivity
    linarith
  -- its relative entropy
  have hKL : InformationTheory.discreteRelEntropy Q P ≤ ENNReal.ofReal ℓ := by
    refine InformationTheory.discreteRelEntropy_le_of_le_mul_exp (P : Measure T) Q fun τ => ?_
    refine (hQd τ).trans_eq ?_
    congr 1
    rw [hℓ, Real.exp_neg, Real.exp_log hpn0, ENNReal.ofReal_inv_of_pos hpn0,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hKLne : InformationTheory.discreteRelEntropy Q P ≠ ⊤ := ne_top_of_le_ne_top
      ENNReal.ofReal_ne_top hKL
  have hKLr : (InformationTheory.discreteRelEntropy Q P).toReal ≤ ℓ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKL
    rwa [ENNReal.toReal_ofReal hℓ0] at this
  -- the least strength at `J`
  have hlam := Ramp.leastStrength_le_of_isMember_reading_lt P sz J R hF hm hQmem hKLne hlt
  have hfrac : m * (InformationTheory.discreteRelEntropy Q P).toReal / ((D + m) * (δ - R.reading F Q
      m)) ≤
      2 * ℓ / δ := by
    have hpos : 0 < (D + m) * (δ - R.reading F Q m) := mul_pos hDm (by linarith)
    rw [div_le_div_iff₀ hpos hδ]
    have h1 : (D + m) * (δ * m / (2 * (D + m))) = δ * m / 2 := by field_simp
    have h2 : δ * m / 2 ≤ (D + m) * (δ - R.reading F Q m) := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hgapδ hDm.le
    have h3 : m * (InformationTheory.discreteRelEntropy Q P).toReal * δ ≤ m * ℓ * δ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKLr (by positivity : (0 : ℝ) ≤ m)) hδ.le
    linarith [mul_le_mul_of_nonneg_left h2 hℓ0]
  have hx : m * (InformationTheory.discreteRelEntropy Q P).toReal / ((D + m) * (δ - R.reading F Q
      m)) + 1 ≤ Λ₀ := by
    rw [hΛ₀]
    linarith
  have hlamΛ : Ramp.leastStrength P sz J R F m δ ≤ ENNReal.ofReal Λ₀ :=
    hlam.trans (ENNReal.ofReal_le_ofReal hx)
  have hfin : Ramp.leastStrength P sz J R F m δ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlamΛ
  have hlamr : (Ramp.leastStrength P sz J R F m δ).toReal ≤ Λ₀ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlamΛ
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  exact ⟨⟨Q, hQmem, hlt⟩, hlamr, hfin⟩

/-! ### A qualifying level -/

/-- **A member strictly within the budget in every truncated family from a level on.** Against a
base charging every outcome, if some member of the size family gives the run a reading below `δ`,
then so does a member of the family truncated at every level `J ≥ J₀`: when the sizes are bounded,
the member itself; otherwise its reading is above the floor `h/N`, which members with small point
masses approach. Here the base and the laws of the history are probability laws. -/
theorem exists_isMember_truncatedSize_reading_lt (P : Measure T) [IsProbabilityMeasure P]
    (hP : ∀ τ, P {τ} ≠ 0) (sz : T → ℕ) (R : RepeatMeasure T) (F : DrawFamily T κ)
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) {δ : ℝ}
    (hstrict : ∃ Q, ClassInvariantLaw.IsMember P (truncatedSize sz ⊤) Q ∧ R.reading F Q m < δ) :
    ∃ J₀ : ℕ, ∃ Q : Measure T, (∀ J : ℕ, J₀ ≤ J → ClassInvariantLaw.IsMember P (truncatedSize sz J)
        Q) ∧
      R.reading F Q m < δ := by
  obtain ⟨Q, hQ, hlt⟩ := hstrict
  by_cases hbdd : ∃ J₁ : ℕ, ∀ τ, sz τ < J₁
  · obtain ⟨J₁, hJ₁⟩ := hbdd
    exact ⟨J₁, Q, fun J hJ => ClassInvariantLaw.isMember_truncatedSize_of_forall_lt
      (fun τ => lt_of_lt_of_le (hJ₁ τ) hJ) ((isMember_truncatedSize_top_iff P sz Q).1 hQ), hlt⟩
  · push Not at hbdd
    have hunb : {n | P (sz ⁻¹' {n}) ≠ 0}.Infinite := by
      refine Set.infinite_of_forall_exists_gt fun n => ?_
      obtain ⟨τ, hτ⟩ := hbdd (n + 1)
      have hsub : ({τ} : Set T) ⊆ sz ⁻¹' {sz τ} :=
        Set.singleton_subset_iff.2 (Set.mem_preimage.2 (Set.mem_singleton _))
      exact ⟨sz τ, fun h0 => hP τ (measure_mono_null hsub h0), by omega⟩
    have := (ClassInvariantLaw.IsMember.isProbabilityMeasure hQ)
    have hfloor := R.div_le_reading hF Q m
    obtain ⟨J₀, Q', hmem, hlt'⟩ := exists_isMember_reading_lt P sz hunb R F hF m
      (sub_pos.2 (lt_of_le_of_lt hfloor hlt))
    exact ⟨J₀, Q', hmem, by linarith⟩

omit [MeasurableSingletonClass T] [Countable T] in
/-- The crude tail bound is nondecreasing in the strength when the gradient bound is
nonnegative. -/
lemma crudeTailBound_le_of_le (P : Measure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) {lam lam' : ℝ≥0} (hle : lam ≤ lam') (hΛ : 0 ≤ R.bound F m)
    (J : ℕ) : crudeTailBound P sz R F m lam J ≤ crudeTailBound P sz R F m lam' J := by
  unfold crudeTailBound
  gcongr

/-! ### Along the sweep -/

variable {N : ℕ → ℕ} {σ : ℝ}

/-- **Earlier stages within budget keep the budget strictly attainable.** Against a probability
base, on checkpoints `N` with slack, if the run read at most `δ > 0` at the end of every stage
before `j`, the history of stage `j` has run total `h ≤ δ·N_hist < δ·N (j + 1)`, `N_hist` its draws;
with unbounded sizes of positive base mass, some member of the size family, and of the family
truncated at every large enough `J`, gives the run through stage `j` a reading below `δ`. -/
theorem budget_of_earlierStages (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    (hN : IsSlackCheckpoints N σ) (R : RepeatMeasure T) (law : ℕ → ProbabilityMeasure T) (j : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ i < j, R.runReading (runDrawFamily N law (N (i + 1))) ≤ δ) :
    R.total (earlierStages N law j) ≤ δ * (earlierStages N law j).drawCount ∧
    R.total (earlierStages N law j) < δ * N (j + 1) ∧
    ({n | P (sz ⁻¹' {n}) ≠ 0}.Infinite →
      (∃ Q, ClassInvariantLaw.IsMember P (truncatedSize sz ⊤) Q ∧
        R.reading (earlierStages N law j) Q (stageDrawCount N (N (j + 1)) j) < δ) ∧
      ∀ᶠ J : ℕ in atTop, ∃ Q, ClassInvariantLaw.IsMember P (truncatedSize sz J) Q ∧
        R.reading (earlierStages N law j) Q (stageDrawCount N (N (j + 1)) j) < δ) := by
  have h1 := total_earlierStages_le_of_runReading_le hN R law j h
  have htot := stageDrawCount_add_drawCount_earlierStages N law j
  have hpos := hN.stageDrawCount_pos j
  have hlt : ((earlierStages N law j).drawCount : ℝ) < (N (j + 1) : ℝ) := by
    exact_mod_cast (show (earlierStages N law j).drawCount < N (j + 1) by omega)
  have h2 : R.total (earlierStages N law j) < δ * N (j + 1) :=
    lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hlt hδ)
  refine ⟨h1, h2, fun hunb => ?_⟩
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N law j).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hN0 : ((earlierStages N law j).drawCount : ℝ) + stageDrawCount N (N (j + 1)) j =
      N (j + 1) := by
    exact_mod_cast (by omega : (earlierStages N law j).drawCount +
      stageDrawCount N (N (j + 1)) j = N (j + 1))
  have hNpos : (0 : ℝ) < N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
  have hfloor : R.total (earlierStages N law j) /
      (((earlierStages N law j).drawCount : ℝ) + stageDrawCount N (N (j + 1)) j) < δ := by
    rw [hN0, div_lt_iff₀ hNpos]
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨_, ⟨Q, hQ, rfl⟩, -, hQlt⟩ :=
      (isGLB_reading_isMember P sz hunb R (earlierStages N law j) hF
        (stageDrawCount N (N (j + 1)) j)).exists_between hfloor
    exact ⟨Q, hQ, hQlt⟩
  · refine ((tendsto_order.1 (tendsto_sInf_reading_isMember P sz hunb R
      (earlierStages N law j) hF (stageDrawCount N (N (j + 1)) j))).2 δ hfloor).mono
      fun J hJ => ?_
    obtain ⟨_, ⟨Q, hQ, rfl⟩, hQlt⟩ := exists_lt_of_csInf_lt
      (Set.Nonempty.image _
        (⟨P, isMember_self P _⟩ : {Q | ClassInvariantLaw.IsMember P (truncatedSize sz J)
            Q}.Nonempty)) hJ
    exact ⟨Q, hQ, hQlt⟩

end Ramp

end PricedGrammars

end BudgetAttainability

section StageFrontierStrength

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T]

/-- **The frontier of stage `j`** of a sequence of stage laws: the frontier
(`Ramp.truncationLevel`) against the history of the stages before `j` under `law`, with
the stage's own draw count. -/
noncomputable abbrev stageFrontier (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
    (δ η : ℝ) (N : ℕ → ℕ) (law : ℕ → ProbabilityMeasure T) (j : ℕ) : ℕ :=
  truncationLevel P sz R δ η (earlierStages N law j) (stageDrawCount N (N (j + 1)) j)

variable [MeasurableSingletonClass T] [Countable T]

end Ramp

end PricedGrammars

end StageFrontierStrength
