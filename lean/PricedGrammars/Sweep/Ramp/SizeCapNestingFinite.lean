/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapContract
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Sweep.Ramp.RampBudgetAttainability
import PricedGrammars.Sweep.Ramp.RampLeastReadingFinite
import PricedGrammars.Sweep.Ramp.RampRepeatConvexity
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.SizeCapCertificate
import PricedGrammars.Sweep.Ramp.SizeCapInvariant
import PricedGrammars.Sweep.Ramp.SizeCapTruncationGap
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# The budget of the sweep only gets harder on every grammar

The stage laws of the sweep at a ratio cap are chosen against the earlier stages under a repeat
budget `δ`. When some level qualifies at every stage, a law that meets the budget of stage `j + 1`
meets that of stage `j`, wherever the strength of stage `j` is positive. On a grammar with finitely
many derivations a stage may have no qualifying level, and its law is then the least-reading
projection. The budgets nest there too: a law that meets a later budget reads at most `δ` per draw
against every earlier history, and the fallback law of a stage that missed its budget reads no more
against its history than any law of the family, so the argument passes such a stage.

## Main results

On checkpoints with slack, over every repeat measure.

* `Ramp.reading_earlierStages_le_of_succ_of_le_max` — for any stage laws: if each law up to stage
  `j` reads at most the larger of `δ` and the reading of `Q`, and stage `j`'s law reads at least
  `δ`, then `Q` meeting stage `j + 1`'s budget meets the budget of every stage up to `j`.
* `CappedRamp.isQualifyingLevel_of_finite` — on finitely many outcomes, at a tolerance
  `η ≥ 0`: a finite least strength at a level above every size makes that level qualify.
* `CappedRamp.le_reading_of_isClosureMember_of_not_exists` — on finitely many outcomes, against a
  base charging every one and at a tolerance `η ≥ 0`, where no level qualifies every law of the
  closure of the family reads at least `δ`.
* `CappedRamp.stageLaws_budget_nested_of_finite_or` — the nesting along the sweep at a stage of
  positive strength, against a base charging every outcome and at a tolerance `η ≥ 0`, where every
  stage has a qualifying level or the outcomes are finitely many.
* `Skeleton.ratioCap_stageLaws_budget_nested`,
  `Skeleton.ratioCap_monotone_iInf_discreteRelEntropy_budget` — on every productive grammar, with a
  proper, strictly positive, subcritical base, at `δ, η > 0`: the nesting at a stage of positive
  strength, and the least relative entropy that meets the budget is nondecreasing in the stage.
* `Skeleton.ratioCap_discreteRelEntropy_stageLaws_le_succ_of_ne_top` — on every such grammar, at a
  stage `j` whose successor has a finite strength: the relative entropy of the stage law falls by
  at most `η`, and does not fall when stage `j`'s strength is zero or the frontier does not rise.
* `Skeleton.ratioCap_stageStrength_ne_top` — on every such grammar with a cyclic component reachable
  from the start, every stage has a finite strength.

## Modeling decisions

* **"Every stage qualifies, or the outcomes are finitely many"** is what the general statements ask
  of the stages. On the derivations from a start of a productive grammar, with a proper, strictly
  positive, subcritical base, at `δ, η > 0`, it always holds
  (`Skeleton.finite_derivation_or_ratioCap_qualifying`): a cyclic component reachable from the start
  gives the first, no such component gives the second.
* **The strength at a stage where no level qualifies** is the least strength at the level one above
  the largest size; on finitely many outcomes it is `⊤` (`CappedRamp.stageStrength_eq_top_iff`).
* **Budgets read against the sweep's own history**, as in the nesting with a qualifying level at
  every stage; each law is named by its extremal property and nothing edits a probability.

## Scope

* The two statements that compare the relative entropies of consecutive stage laws ask that the
  later stage have a finite strength. The hypothesis is needed: on a grammar with two derivations
  the relative entropy falls by more than the tolerance, at a frontier that does not rise, to a
  stage of infinite strength (`TwoSizesSweepWitness.discreteRelEntropy_stageLaws_two_add_lt`, in
  `PricedGrammars.Witness.TwoSizesSweepWitness`).
* Nothing here says that the strength itself is monotone along the sweep.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.

## Tags

repeat measure, repeat budget, ratio cap, sweep, nested budgets, finitely many derivations,
least-reading projection, relative entropy
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T]

/-- **The budgets nest down to the first stage, over a repeat measure.** On checkpoints with
slack, for any stage laws and any probability law `Q`: if at every stage up to `j` the stage law
reads at most the larger of `δ` and the reading of `Q`, and stage `j`'s law reads at least `δ`,
then `Q` meeting stage `j + 1`'s budget meets the budget of every stage up to `j`. -/
theorem reading_earlierStages_le_of_succ_of_le_max {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) (R : RepeatMeasure T) (law : ℕ → ProbabilityMeasure T) (j : ℕ)
    {δ : ℝ} (Q : Measure T) [IsProbabilityMeasure Q]
    (hmax : ∀ k ≤ j, R.reading (earlierStages N law k) (law k) (stageDrawCount N (N (k + 1)) k) ≤
      max δ (R.reading (earlierStages N law k) Q (stageDrawCount N (N (k + 1)) k)))
    (htight : δ ≤ R.reading (earlierStages N law j) (law j) (stageDrawCount N (N (j + 1)) j))
    (hQ : R.reading (earlierStages N law (j + 1)) Q (stageDrawCount N (N (j + 1 + 1)) (j + 1)) ≤
      δ) :
    ∀ k ≤ j, R.reading (earlierStages N law k) Q (stageDrawCount N (N (k + 1)) k) ≤ δ := by
  set F : (k : ℕ) → DrawFamily T (Fin k) := fun k => earlierStages N law k with hFdef
  set n : ℕ → ℕ := fun k => stageDrawCount N (N (k + 1)) k with hndef
  have hF : ∀ k, ∀ i ∈ (F k).stages, IsProbabilityMeasure ((F k).law i) := fun k =>
    fun l _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law k l
  have hp := fun k => isLawProfile_lawProfile (hF k)
  have hn1 : ∀ k, (1 : ℝ) ≤ n k := fun k => by exact_mod_cast hN.stageDrawCount_pos k
  have hD : ∀ k, ((F (k + 1)).drawCount : ℝ) = (F k).drawCount + n k := fun k => by
    have h1 := stageDrawCount_add_drawCount_earlierStages N law k
    have h2 := drawCount_earlierStages_succ hN law k
    have : (F (k + 1)).drawCount = (F k).drawCount + n k := by
      simp only [hFdef, hndef]; omega
    exact_mod_cast this
  have hnn : ∀ k, n k ≤ n (k + 1) := fun k => by
    have h1 := stageDrawCount_add_drawCount_earlierStages N law k
    have h2 := drawCount_earlierStages_succ hN law k
    have h3 := RepeatPenalty.two_mul_drawCount_earlierStages_le hN law (k + 1)
    have h4 := stageDrawCount_add_drawCount_earlierStages N law (k + 1)
    simp only [hndef]; omega
  have hD0 : ∀ k, (0 : ℝ) ≤ (F k).drawCount := fun k => Nat.cast_nonneg _
  have hpos : ∀ k, (0 : ℝ) < (F k).drawCount + n k := fun k => by linarith [hD0 k, hn1 k]
  have htot : ∀ k, R.total (F (k + 1)) = R.total (F k) + n k * R.stagePart (F k) (n k) (law k) :=
    fun k => by
      rw [RepeatMeasure.total, lawProfile_earlierStages_succ hN law k,
        R.histTotal_cons _ _ _ (hp k) inferInstance]
      rfl
  have hst : ∀ k, R.stagePart (F k) (n k) Q ≤ R.stagePart (F (k + 1)) (n (k + 1)) Q := fun k => by
    have h1 := R.stagePart_le_cons (F k).lawProfile (law k) Q (n k) (n k) (hp k) inferInstance
      inferInstance
    have h2 := R.stagePart_mono ((((law k : Measure T)), n k) ::ₘ (F k).lawProfile) Q (n k)
      (n (k + 1)) ((hp k).cons _ _) inferInstance (hnn k)
    change stagePartOf R.gradient (F k).lawProfile (n k) Q ≤
      stagePartOf R.gradient (F (k + 1)).lawProfile (n (k + 1)) Q
    rw [lawProfile_earlierStages_succ hN law k]
    exact h1.trans h2
  have hmono : Monotone fun k => R.stagePart (F k) (n k) Q := monotone_nat_of_le_succ hst
  -- against the history of stage `j + 1`, the law `Q` reads at most `δ` per draw
  have hb : R.stagePart (F (j + 1)) (n (j + 1)) Q ≤ δ := by
    have h1 : R.reading (F (j + 1)) Q (n (j + 1)) ≤ δ := hQ
    have h2 : δ ≤ R.reading (F j) (law j) (n j) := htight
    rw [R.reading_eq (hF _), div_le_iff₀ (hpos _), htot, hD] at h1
    rw [R.reading_eq (hF _), le_div_iff₀ (hpos _)] at h2
    have h3 : (n (j + 1) : ℝ) * R.stagePart (F (j + 1)) (n (j + 1)) Q ≤ n (j + 1) * δ := by
      nlinarith
    exact le_of_mul_le_mul_left h3 (by linarith [hn1 (j + 1)])
  have hbk : ∀ k ≤ j, R.stagePart (F k) (n k) Q ≤ δ := fun k hk =>
    (hmono (hk.trans (Nat.le_succ j))).trans hb
  -- every history up to stage `j` is within the budget
  have hread : ∀ k ≤ j, R.total (F k) ≤ δ * (F k).drawCount → R.reading (F k) Q (n k) ≤ δ :=
    fun k hk h => by
      rw [R.reading_eq (hF _), div_le_iff₀ (hpos _)]
      nlinarith [mul_le_mul_of_nonneg_left (hbk k hk) (by linarith [hn1 k] : (0 : ℝ) ≤ n k)]
  have hhist : ∀ k ≤ j, R.total (F k) ≤ δ * (F k).drawCount := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (F 0).lawProfile = 0 := by
        simp [hFdef, DrawFamily.lawProfile, earlierStages]
      have hd : (F 0).drawCount = 0 := by
        simp [hFdef, DrawFamily.drawCount, earlierStages]
      rw [RepeatMeasure.total, h0, R.histTotal_zero, hd, Nat.cast_zero, mul_zero]
    | succ k ih =>
      intro hk
      have hk' : k ≤ j := (Nat.le_succ k).trans hk
      have h1 : R.reading (F k) (law k) (n k) ≤ δ :=
        (hmax k hk').trans (max_le le_rfl (hread k hk' (ih hk')))
      rw [R.reading_eq (hF _), div_le_iff₀ (hpos _)] at h1
      rw [htot, hD]
      exact h1
  exact fun k hk => hread k hk (hhist k hk)

end Ramp

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-! ### Finitely many outcomes: a finite strength above every size qualifies -/

/-- **On finitely many outcomes a level above every size qualifies as soon as its least strength is
finite**: the family truncated there is the whole family and no mass lies beyond the level, so the
truncation gap is zero. Here the tolerance `η` is nonnegative, the history consists of probability
laws and the stage has at least one draw. -/
theorem isQualifyingLevel_of_finite [Finite T] (C : RatioCap T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {κ : Type*} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ η : ℝ}
    (hη : 0 ≤ η) {J : ℕ} (hJ : ∀ τ, sz τ < J)
    (h : Ramp.leastStrength P sz J R F m δ ≠ ⊤) :
    IsQualifyingLevel C P sz R δ η F m J := by
  have hJ1 : 1 ≤ J := by
    obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure (P : Measure T)
    exact Nat.one_le_of_lt (hJ τ)
  have hrat : ∀ k ∈ F.stages, Ramp.tailDensityRatio (F.law k) (P : Measure T) sz J ≠ ⊤ := by
    intro k _
    have : Ramp.tailDensityRatio (F.law k) (P : Measure T) sz J = 0 := by
      simp only [Ramp.tailDensityRatio, ENNReal.iSup_eq_zero]
      exact fun τ hτ => absurd (hJ τ) (not_lt.2 hτ)
    rw [this]
    exact ENNReal.zero_ne_top
  have htail : Ramp.collisionTail (P : Measure T) sz J = 0 := by
    rw [Ramp.collisionTail, tsub_eq_zero_iff_le]
    refine le_of_eq ?_
    have := Fintype.ofFinite T
    simp only [Ramp.sizeCollision, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_eq_single_of_mem (sz τ) (Finset.mem_range.2 (hJ τ)) fun n _ hn =>
      Set.indicator_of_notMem (s := sz ⁻¹' {n})
        (fun h => hn (Set.mem_singleton_iff.1 h).symm) _]
    simp
  refine ⟨hJ1, ⟨_, Ramp.isMember_minimizer P _ R F m _,
    (Ramp.isLeast_leastStrength P sz J R hF hm h).1⟩, h, sharpTailBound_ne_top C hrat, ?_⟩
  have h0 : sharpTailBound C P sz R F m (Ramp.leastStrength P sz J R F m δ).toNNReal J = 0 := by
    rw [sharpTailBound, htail, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
  rw [h0, ENNReal.toReal_zero, stageGap, Ramp.sharpGap_zero_right]
  exact hη

/-- **Where no level qualifies, the least reading is at least the budget** (finitely many outcomes,
a base charging every one, a tolerance `η ≥ 0`): a law of the closure strictly within the budget,
mixed with a little of the base, would be a member strictly within it, and a level above every size
would qualify. Here the history consists of probability laws and the stage has at least one draw. -/
theorem le_reading_of_isClosureMember_of_not_exists [Finite T] (C : RatioCap T)
    (P : ProbabilityMeasure T) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ)
    (R : RepeatMeasure T) {κ : Type*} {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) {δ η : ℝ}
    (hη : 0 ≤ η) (hno : ¬ ∃ J, IsQualifyingLevel C P sz R δ η F m J) {Q : Measure T}
    (hQ : IsClosureMember (P : Measure T) sz Q) : δ ≤ R.reading F Q m := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have hQp := hQ.isProbabilityMeasure
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ τ, sz τ < J := by
    have := Fintype.ofFinite T
    exact ⟨Finset.univ.sup sz + 1, fun τ => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ τ))⟩
  set b := R.reading F (P : Measure T) m
  set r := R.reading F Q m
  -- a small share of the base keeps the reading strictly within the budget
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a : ℝ≥0, 0 < a ∧ a ≤ 1 ∧ (a : ℝ) * b + (1 - a) * r < δ := by
    have hc : 0 < |b - r| + 1 := by positivity
    have hpos : 0 < min 1 ((δ - r) / (2 * (|b - r| + 1))) :=
      lt_min one_pos (div_pos (sub_pos.2 hlt) (by positivity))
    refine ⟨⟨_, hpos.le⟩, NNReal.coe_pos.1 hpos, NNReal.coe_le_coe.1 (min_le_left _ _), ?_⟩
    change min 1 ((δ - r) / (2 * (|b - r| + 1))) * b +
      (1 - min 1 ((δ - r) / (2 * (|b - r| + 1)))) * r < δ
    set x := min 1 ((δ - r) / (2 * (|b - r| + 1)))
    have hx : x * (2 * (|b - r| + 1)) ≤ δ - r :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h1 : x * (b - r) ≤ x * |b - r| := mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le
    nlinarith [mul_nonneg hpos.le (abs_nonneg (b - r))]
  have hmem := isMember_truncatedSize_of_forall_lt (J := J) hJ
    (RepeatPenalty.isMember_mix_self hQ ha0 ha1)
  have hsub : ((1 - a : ℝ≥0) : ℝ) = 1 - a := by rw [NNReal.coe_sub ha1, NNReal.coe_one]
  have hrd := R.reading_mix_le hF (P : Measure T) Q ha1 m
  rw [hsub] at hrd
  have hfin := Ramp.leastStrength_ne_top_of_lt P sz J R hF hm hmem
    (InformationTheory.discreteRelEntropy_ne_top_of_finite (P : Measure T) hP _)
    (hrd.trans_lt ha)
  exact hno ⟨J, isQualifyingLevel_of_finite C P sz R hF hm hη hJ hfin⟩

/-! ### The sweep: every stage qualifies, or the outcomes are finitely many -/

variable (C : RatioCap.{0} T) (P : ProbabilityMeasure T) (sz : T → ℕ) (R : RepeatMeasure T)
  {δ η : ℝ} {N : ℕ → ℕ} {σ : ℝ}

omit [MeasurableSingletonClass T] [Countable T] in
/-- Where some level qualifies, the stage law of the sweep is the truncated ramp at the stage's
frontier and strength. -/
lemma stageLaws_eq_of_exists (k : ℕ)
    (h : ∃ J, IsQualifyingLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) k)
      (stageDrawCount N (N (k + 1)) k) J) :
    stageLaws C P sz R δ η N k = Ramp.truncatedProjection P sz
      (stageFrontier C P sz R δ η N (stageLaws C P sz R δ η N) k) R
      (earlierStages N (stageLaws C P sz R δ η N) k) (stageDrawCount N (N (k + 1)) k)
      (stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) k).toNNReal :=
  (stageLaws_eq C P sz R δ η N k).trans (stageLawStep_of_exists C P sz R δ η _ _ h)

/-- **Where no level qualifies the stage law is the least-reading projection** (finitely many
outcomes, a base charging every one). -/
lemma isLeastReadingProjection_stageLaws_of_not_exists [Finite T]
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (k : ℕ)
    (h : ¬ ∃ J, IsQualifyingLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) k)
      (stageDrawCount N (N (k + 1)) k) J) :
    Ramp.IsLeastReadingProjection (P : Measure T) sz R
      (earlierStages N (stageLaws C P sz R δ η N) k) (stageDrawCount N (N (k + 1)) k)
      (stageLaws C P sz R δ η N k : Measure T) := by
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) k).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) k i
  rw [(stageLaws_eq C P sz R δ η N k).trans (stageLawStep_of_not_exists C P sz R δ η _ _ h)]
  exact Ramp.leastReadingProjection_spec P sz R _ _
    (Ramp.exists_isLeastReadingProjection hP sz R _ hF _)

/-- **On finitely many outcomes the strength is infinite exactly where no level qualifies.** Here
the checkpoints have slack, the tolerance `η` is nonnegative and the base charges every outcome. -/
theorem stageStrength_eq_top_iff [Finite T] (hN : IsSlackCheckpoints N σ) (hη : 0 ≤ η)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (k : ℕ) :
    stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) k = ⊤ ↔
      ¬ ∃ J, IsQualifyingLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) k)
        (stageDrawCount N (N (k + 1)) k) J := by
  have hF := fun i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) k).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) k i
  constructor
  · exact fun htop h => (truncationLevel_spec C P sz R δ η _ _ h).1.2.2.1 htop
  · intro hno
    by_contra hfin
    have hset : (sz '' {τ | (P : Measure T) {τ} ≠ 0}).Finite := Set.toFinite _
    have hJ : ∀ τ, sz τ < stageFrontier C P sz R δ η N (stageLaws C P sz R δ η N) k := fun τ => by
      rw [stageFrontier, truncationLevel_of_not_exists C P sz R δ η _ _ hno]
      have := le_csSup hset.bddAbove (Set.mem_image_of_mem sz (show τ ∈ {τ | _} from hP τ))
      omega
    exact hno ⟨_, isQualifyingLevel_of_finite C P sz R hF (hN.stageDrawCount_pos k) hη hJ hfin⟩

/-- **The budgets of the sweep nest, also where the budget was missed.** On checkpoints with
slack, against a base charging every outcome, at a tolerance `η ≥ 0`, where every stage has a
qualifying level or the outcomes are finitely many: at a stage `j` of positive strength, every law
of the closure of the size family that meets stage `j + 1`'s budget meets the budget of every
stage up to `j`. -/
theorem stageLaws_budget_nested_of_finite_or (hN : IsSlackCheckpoints N σ) (hη : 0 ≤ η)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0)
    (hq : Finite T ∨ ∀ i, ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) i) (stageDrawCount N (N (i + 1)) i) J)
    (j : ℕ) (hlam : 0 < stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) j) {Q : Measure T}
    (hQ : IsClosureMember (P : Measure T) sz Q)
    (hQδ : R.reading (earlierStages N (stageLaws C P sz R δ η N) (j + 1)) Q
      (stageDrawCount N (N (j + 1 + 1)) (j + 1)) ≤ δ) :
    ∀ k ≤ j, R.reading (earlierStages N (stageLaws C P sz R δ η N) k) Q
      (stageDrawCount N (N (k + 1)) k) ≤ δ := by
  have := hQ.isProbabilityMeasure
  have hF := fun k i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) k).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) k i
  have hm := fun k => hN.stageDrawCount_pos k
  refine Ramp.reading_earlierStages_le_of_succ_of_le_max hN R _ j Q (fun k _ => ?_) ?_ hQδ
  · by_cases h : ∃ J, IsQualifyingLevel C P sz R δ η
        (earlierStages N (stageLaws C P sz R δ η N) k) (stageDrawCount N (N (k + 1)) k) J
    · refine le_max_of_le_left ?_
      have hs := (truncationLevel_spec C P sz R δ η _ _ h).1.2.2.1
      have hl := (Ramp.isLeast_leastStrength P sz _ R (hF k) (hm k) hs).1
      rw [stageLaws_eq_of_exists C P sz R k h]
      exact hl
    · have : Finite T := hq.resolve_right fun h' => h (h' k)
      exact le_max_of_le_right
        ((isLeastReadingProjection_stageLaws_of_not_exists C P sz R hP k h).2.1 Q hQ)
  · by_cases h : ∃ J, IsQualifyingLevel C P sz R δ η
        (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) J
    · have hs := (truncationLevel_spec C P sz R δ η _ _ h).1.2.2.1
      have he := Ramp.reading_truncatedProjection_eq_of_leastStrength_pos P sz _ R (hF j) (hm j)
        hs hlam
      rw [stageLaws_eq_of_exists C P sz R j h]
      exact he.ge
    · have : Finite T := hq.resolve_right fun h' => h (h' j)
      exact le_reading_of_isClosureMember_of_not_exists C P hP sz R (hF j) (hm j) hη h
        (isLeastReadingProjection_stageLaws_of_not_exists C P sz R hP j h).1

/-- **The least relative entropy meeting the budget is nondecreasing along the sweep**, on
checkpoints with slack, against a base charging every outcome, at a tolerance `η ≥ 0`, where every
stage has a qualifying level or the outcomes are finitely many: at every truncation `J ∈ ℕ ∪ {∞}`,
the infimum of the relative entropy from the base over the members of the family truncated at `J`
that meet stage `j`'s budget is nondecreasing in `j`; the infimum over no law is `⊤`. -/
theorem monotone_iInf_discreteRelEntropy_budget_of_finite_or (hN : IsSlackCheckpoints N σ)
    (hη : 0 ≤ η) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0)
    (hq : Finite T ∨ ∀ i, ∃ J, IsQualifyingLevel C P sz R δ η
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
  have hm := hN.stageDrawCount_pos j
  rcases eq_zero_or_pos (stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) j) with h0 | h0
  · have hb := (Ramp.leastStrength_eq_zero_iff P sz _ R hF hm).1 h0
    refine le_trans (iInf₂_le (P : Measure T) ⟨isMember_self _ _, hb⟩) ?_
    rw [InformationTheory.discreteRelEntropy_self]
    exact zero_le
  · exact le_iInf₂ fun Q hQ => iInf₂_le Q ⟨hQ.1, stageLaws_budget_nested_of_finite_or C P sz R hN hη
      hP hq j h0 hQ.1.of_truncatedSize.isClosureMember hQ.2 j le_rfl⟩

/-- **The relative entropy of the stage laws along the sweep**, on checkpoints with slack, against a
base charging every outcome, at a tolerance `η ≥ 0`, where every stage has a qualifying level or the
outcomes are finitely many, at a stage `j` whose successor has a finite strength, `μ_j` the law of
stage `j` and `P` the base: `KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + η` always, and
`KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P)` when stage `j`'s strength is zero or the frontier does not rise. -/
theorem discreteRelEntropy_stageLaws_le_succ_of_finite_or (hN : IsSlackCheckpoints N σ)
    (hη : 0 ≤ η) (hP : ∀ τ, (P : Measure T) {τ} ≠ 0)
    (hq : Finite T ∨ ∀ i, ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) i) (stageDrawCount N (N (i + 1)) i) J)
    (j : ℕ) (htop : stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) (j + 1) ≠ ⊤) :
    InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N j : Measure T) (P : Measure T) ≤
        InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N (j + 1) : Measure T)
          (P : Measure T) + ENNReal.ofReal η ∧
      (stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) j = 0 ∨
          stageFrontier C P sz R δ η N (stageLaws C P sz R δ η N) (j + 1) ≤
            stageFrontier C P sz R δ η N (stageLaws C P sz R δ η N) j →
        InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N j : Measure T)
            (P : Measure T) ≤
          InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N (j + 1) : Measure T)
            (P : Measure T)) := by
  have hF := fun k i (_ : i ∈ (StageClock.earlierStages N (stageLaws C P sz R δ η N) k).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (stageLaws C P sz R δ η N) k i
  have hm := fun k => hN.stageDrawCount_pos k
  -- stage `j + 1` has a qualifying level, so its law is a member within its budget
  have hq1 : ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) (j + 1))
      (stageDrawCount N (N (j + 1 + 1)) (j + 1)) J := by
    rcases hq with hfin | hq
    · by_contra h
      exact htop ((stageStrength_eq_top_iff C P sz R hN hη hP (j + 1)).2 h)
    · exact hq (j + 1)
  have hs1 := (truncationLevel_spec C P sz R δ η _ _ hq1).1.2.2.1
  have hlaw1 := stageLaws_eq_of_exists C P sz R (j + 1) hq1
  have hmem1 : ClassInvariantLaw.IsMember (P : Measure T)
      (truncatedSize sz (stageFrontier C P sz R δ η N (stageLaws C P sz R δ η N) (j + 1)))
      (stageLaws C P sz R δ η N (j + 1) : Measure T) := by
    rw [stageLaws_eq C P sz R δ η N (j + 1)]
    exact isMember_stageLawStep_of_exists C P sz R δ η _ _ hq1
  have hread1 : R.reading (earlierStages N (stageLaws C P sz R δ η N) (j + 1))
      (stageLaws C P sz R δ η N (j + 1)) (stageDrawCount N (N (j + 1 + 1)) (j + 1)) ≤ δ := by
    have hl := (Ramp.isLeast_leastStrength P sz _ R (hF (j + 1)) (hm (j + 1)) hs1).1
    exact (congrArg (fun μ : ProbabilityMeasure T =>
      R.reading (earlierStages N (stageLaws C P sz R δ η N) (j + 1)) (μ : Measure T)
        (stageDrawCount N (N (j + 1 + 1)) (j + 1))) hlaw1).trans_le hl
  have hcl1 := hmem1.of_truncatedSize.isClosureMember
  have hnest : 0 < stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) j →
      R.reading (earlierStages N (stageLaws C P sz R δ η N) j) (stageLaws C P sz R δ η N (j + 1))
        (stageDrawCount N (N (j + 1)) j) ≤ δ := fun h0 =>
    stageLaws_budget_nested_of_finite_or C P sz R hN hη hP hq j h0 hcl1 hread1 j le_rfl
  by_cases hqj : ∃ J, IsQualifyingLevel C P sz R δ η
      (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) J
  · -- stage `j` has a qualifying level
    have hsj := (truncationLevel_spec C P sz R δ η _ _ hqj).1.2.2.1
    have hlawj := stageLaws_eq_of_exists C P sz R j hqj
    rcases eq_zero_or_pos (stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) j)
      with h0 | h0
    · have hz : InformationTheory.discreteRelEntropy (stageLaws C P sz R δ η N j : Measure T)
          (P : Measure T) = 0 := by
        rw [hlawj, h0, ENNReal.toNNReal_zero, Ramp.truncatedProjection_zero P R sz _ (hF j) (hm j),
          InformationTheory.discreteRelEntropy_self]
      rw [hz]
      exact ⟨zero_le, fun _ => zero_le⟩
    have hopt := Ramp.leastStrength_optimal P sz _ R (hF j) (hm j) hsj
      (congrArg (fun μ : ProbabilityMeasure T => (μ : Measure T)) hlawj)
    refine ⟨?_, fun h => ?_⟩
    · -- the untruncated ramp at stage `j`'s strength compares the two laws
      obtain ⟨-, -, -, hcert, hgap⟩ := (truncationLevel_spec C P sz R δ η _ _ hqj).1
      have hnj := hnest h0
      have htight := Ramp.reading_truncatedProjection_eq_of_leastStrength_pos P sz _ R (hF j)
        (hm j) hsj h0
      set F := earlierStages N (stageLaws C P sz R δ η N) j with hFj
      set m := stageDrawCount N (N (j + 1)) j
      set J := stageFrontier C P sz R δ η N (stageLaws C P sz R δ η N) j with hJdef
      set lam := (stageStrength C P sz R δ η N (stageLaws C P sz R δ η N) j).toNNReal with hlam
      have h2 := truncatedProjection_lagrangian_le_add_stageGap C P hP sz R (hF j) (hm j) lam J rfl
      have hle := iSup_staleness_le_sharpTailBound C P sz R (hF j) (hm j) lam J
      have := nonempty_of_isProbabilityMeasure (P : Measure T)
      have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (Ramp.isLawProfile_lawProfile (hF j)) m
      have hmono := monotoneOn_stageGap C P sz R F m lam J hΛ (Set.mem_Ici.2 ENNReal.toReal_nonneg)
        (Set.mem_Ici.2 ENNReal.toReal_nonneg) (ENNReal.toReal_mono hcert hle)
      have h3 := h2.trans (add_le_add_right (ENNReal.ofReal_le_ofReal (hmono.trans hgap)) _)
      have hmin := (Ramp.isMinimizer_truncatedProjection P R sz ⊤ (hF j) (hm j) lam).2 _
        ((isMember_truncatedSize_top_iff _ sz _).2 hmem1.of_truncatedSize)
      have h4 := h3.trans (add_le_add_left hmin _)
      rw [hlawj]
      have h12 : R.reading F (stageLaws C P sz R δ η N (j + 1) : Measure T) m ≤
          R.reading F (Ramp.truncatedProjection P sz J R F m lam : Measure T) m :=
        hnj.trans htight.ge
      rw [Ramp.reading_eq_mul_toReal_perDraw R (hF j) _ (hm j),
        Ramp.reading_eq_mul_toReal_perDraw R (hF j) _ (hm j)] at h12
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm j
      have hD : (0 : ℝ) < (F.drawCount : ℝ) + m := by positivity
      rw [div_le_div_iff_of_pos_right hD, mul_le_mul_iff_right₀ hm0,
        ENNReal.toReal_le_toReal (R.perDraw_ne_top _ (hm j)) (R.perDraw_ne_top _ (hm j))] at h12
      have hfin : (lam : ℝ≥0∞) *
          R.perDraw F (Ramp.truncatedProjection P sz J R F m lam : Measure T) m ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top _ (hm j))
      refine ENNReal.le_of_add_le_add_right hfin (h4.trans ?_)
      rw [Ramp.lagrangian_eq, add_right_comm]
      gcongr
    · have hle := h.resolve_left h0.ne'
      exact (hopt.2.2 _ (hmem1.of_truncatedSize_le hle) (hnest h0)).1
  · -- stage `j` missed its budget at every finite strength
    have hfin : Finite T := hq.resolve_right fun h' => hqj (h' j)
    have htopj := (stageStrength_eq_top_iff C P sz R (σ := σ) hN hη hP j).2 hqj
    have hproj := isLeastReadingProjection_stageLaws_of_not_exists C P sz R hP j hqj
    have hr := hnest (htopj ▸ ENNReal.coe_lt_top)
    have hle := hproj.2.2 _ hcl1 fun Q' hQ' => hr.trans
      (le_reading_of_isClosureMember_of_not_exists C P hP sz R (hF j) (hm j) hη hqj hQ')
    exact ⟨hle.trans le_self_add, fun _ => hle⟩

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock CappedRamp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Every stage qualifies, or the derivations are finitely many**: a cyclic component reachable
from the start gives the first, none gives the second. Here the grammar is productive, the base is
proper, strictly positive and subcritical, `δ` and `η` are positive and the clock has slack. -/
theorem finite_derivation_or_ratioCap_qualifying (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : RatioCap.{0} (G.Derivation s)) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    Finite (G.Derivation s) ∨ ∀ i, ∃ J, IsQualifyingLevel C Pm DerivationLaw.nodeCount R δ η
      (earlierStages N (stageLaws C Pm DerivationLaw.nodeCount R δ η N) i)
      (stageDrawCount N (N (i + 1)) i) J := by
  by_cases hac : Condensation.IsAcyclicBelow G s
  · exact Or.inl (DerivationCount.finite_derivation_of_acyclicBelow
      ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G s).1 hac))
  · exact Or.inr (ratioCap_stageLaws_qualifying_of_derivations hG hPp hPpos hPsub C Pm hPm R hac
      hN hδ hη)

/-- **The budgets of the sweep nest, on every grammar.** On a productive grammar with a proper,
strictly positive, subcritical base, at every ratio cap `C`, every repeat measure, `δ > 0`,
`η > 0` and every clock with slack: at a stage `j` of positive strength, every member of the size
family truncated at any `J ∈ ℕ ∪ {∞}` that meets stage `j + 1`'s budget meets the budget of every
stage up to `j`. No cyclic component need be reachable, and earlier stages may have missed their
budget. -/
theorem ratioCap_stageLaws_budget_nested (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : RatioCap.{0} (G.Derivation s)) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (J : ℕ∞) (j : ℕ)
    (hlam : 0 < stageStrength C Pm DerivationLaw.nodeCount R δ η N
      (stageLaws C Pm DerivationLaw.nodeCount R δ η N) j) :
    ∀ Q : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (truncatedSize DerivationLaw.nodeCount J) Q →
        R.reading (earlierStages N (stageLaws C Pm DerivationLaw.nodeCount R δ η N) (j + 1)) Q
            (stageDrawCount N (N (j + 1 + 1)) (j + 1)) ≤ δ →
          ∀ k ≤ j, R.reading (earlierStages N (stageLaws C Pm DerivationLaw.nodeCount R δ η N) k) Q
            (stageDrawCount N (N (k + 1)) k) ≤ δ := fun _ hQ hQδ =>
  stageLaws_budget_nested_of_finite_or C Pm DerivationLaw.nodeCount R hN hη.le
    (fun τ => by rw [hPm]; exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ)
    (finite_derivation_or_ratioCap_qualifying hG hPp hPpos hPsub C Pm hPm R hN hδ hη) j hlam
    hQ.of_truncatedSize.isClosureMember hQδ

/-- **The least relative entropy meeting the budget is nondecreasing along the sweep, on every
grammar.** On a productive grammar with a proper, strictly positive, subcritical base, at every
ratio cap, every repeat measure, `δ > 0`, `η > 0` and every clock with slack: at every truncation
`J ∈ ℕ ∪ {∞}`, the infimum of the relative entropy from the base over the members of the family
truncated at `J` that meet stage `j`'s budget is nondecreasing in `j`; the infimum is `⊤` where no
member meets the budget. -/
theorem ratioCap_monotone_iInf_discreteRelEntropy_budget (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : RatioCap.{0} (G.Derivation s)) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (J : ℕ∞) :
    Monotone (fun j : ℕ => ⨅ (Q : Measure (G.Derivation s))
      (_ : ClassInvariantLaw.IsMember (Pm : Measure (G.Derivation s))
          (truncatedSize DerivationLaw.nodeCount J) Q ∧
        R.reading (earlierStages N (stageLaws C Pm DerivationLaw.nodeCount R δ η N) j) Q
          (stageDrawCount N (N (j + 1)) j) ≤ δ),
      InformationTheory.discreteRelEntropy Q (Pm : Measure (G.Derivation s))) :=
  monotone_iInf_discreteRelEntropy_budget_of_finite_or C Pm DerivationLaw.nodeCount R hN hη.le
    (fun τ => by rw [hPm]; exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ)
    (finite_derivation_or_ratioCap_qualifying hG hPp hPpos hPsub C Pm hPm R hN hδ hη) J

/-- **The relative entropy of the stage laws along the sweep, on every grammar.** On a productive
grammar with a proper, strictly positive, subcritical base, at every ratio cap, every repeat
measure, `δ > 0`, `η > 0` and every clock with slack, at a stage `j` whose successor has a finite
strength: from the law of stage `j` to that of stage `j + 1` the relative entropy from the base
falls by at most `η`, and it does not fall when stage `j`'s strength is zero or the frontier does
not rise. -/
theorem ratioCap_discreteRelEntropy_stageLaws_le_succ_of_ne_top (hG : G.Productive)
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} (C : RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (j : ℕ)
    (htop : stageStrength C Pm DerivationLaw.nodeCount R δ η N
      (stageLaws C Pm DerivationLaw.nodeCount R δ η N) (j + 1) ≠ ⊤) :
    let law := stageLaws C Pm DerivationLaw.nodeCount R δ η N
    InformationTheory.discreteRelEntropy (law j : Measure (G.Derivation s))
          (Pm : Measure (G.Derivation s)) ≤
        InformationTheory.discreteRelEntropy (law (j + 1) : Measure (G.Derivation s))
          (Pm : Measure (G.Derivation s)) + ENNReal.ofReal η ∧
      (stageStrength C Pm DerivationLaw.nodeCount R δ η N law j = 0 ∨
          stageFrontier C Pm DerivationLaw.nodeCount R δ η N law (j + 1) ≤
            stageFrontier C Pm DerivationLaw.nodeCount R δ η N law j →
        InformationTheory.discreteRelEntropy (law j : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s)) ≤
          InformationTheory.discreteRelEntropy (law (j + 1) : Measure (G.Derivation s))
            (Pm : Measure (G.Derivation s))) :=
  discreteRelEntropy_stageLaws_le_succ_of_finite_or C Pm DerivationLaw.nodeCount R hN hη.le
    (fun τ => by rw [hPm]; exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ)
    (finite_derivation_or_ratioCap_qualifying hG hPp hPpos hPsub C Pm hPm R hN hδ hη) j htop

/-- **With a cyclic component reachable every stage of the sweep has a finite strength.** Here the
grammar is productive, the base is proper, strictly positive and subcritical, `δ` and `η` are
positive and the clock has slack. -/
theorem ratioCap_stageStrength_ne_top (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : RatioCap.{0} (G.Derivation s)) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) (hcyc : ¬ Condensation.IsAcyclicBelow G s)
    {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (j : ℕ) :
    stageStrength C Pm DerivationLaw.nodeCount R δ η N
      (stageLaws C Pm DerivationLaw.nodeCount R δ η N) j ≠ ⊤ :=
  (truncationLevel_spec C Pm DerivationLaw.nodeCount R δ η _ _
    (ratioCap_stageLaws_qualifying_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη
      j)).1.2.2.1

end Skeleton

end PricedGrammars
