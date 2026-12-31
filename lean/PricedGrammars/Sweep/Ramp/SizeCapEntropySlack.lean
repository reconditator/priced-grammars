/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapContract
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.SizeCapCertificate
import PricedGrammars.Sweep.Ramp.SizeCapTruncationGap
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# From a stage to the next, the relative entropy of a budgeted sweep falls by at most the
  truncation tolerance

Along a budgeted sweep at a ratio cap `C` (`CappedRamp.IsBudgetedSweep C`), the stage law
`μ_j` is the ramp of the family truncated at the frontier `J_j`, at the least strength `λ_j`. Write
`ℒ_j(Q) = KL(Q ‖ P) + λ_j ℛ_d(Q)` for stage `j`'s Lagrangian (`Ramp.lagrangian` against the
history of the earlier stages, with the stage's draw count `n_j`) and `Q_{λ_j}` for the untruncated
ramp at the same strength. This file proves the three links of one chain, at every stage `j`:

* the excess link: `KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + [ℒ_j(μ_j) − ℒ_j(Q_{λ_j})]`;
* the gap link: `ℒ_j(μ_j) − ℒ_j(Q_{λ_j}) ≤ g_{J_j}(λ_j, ς^c_{J_j}) ≤ η`, the truncation gap at the
  sharp tail certificate;
* the chain's end: `KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + η`.

## Main results

* `CappedRamp.IsBudgetedSweep.discreteRelEntropy_le_add_excess` — the excess link, for any
  budgeted sweep at any ratio cap on a clock with slack (a probability base on a countable set
  with measurable singletons); it also states `λ_j ≠ ⊤`.
* `CappedRamp.IsBudgetedSweep.excess_le_stageGap` — the gap link, on a clock with slack, against a
  base charging every outcome; it also states that `λ_j` and the certificate are finite.
* `CappedRamp.IsBudgetedSweep.discreteRelEntropy_le_succ_add` — the chain's end, under the
  same hypotheses.
* `CappedRamp.IsBudgetedSweep.excess_eq_zero_of_strength_eq_zero` — along a budgeted sweep on a
  clock with slack, at a stage of strength `0` both laws are the base and both Lagrangians are `0`,
  so the excess vanishes; `Skeleton.ratioCap_stageLaws_excess_eq_zero` states it on the derivations.
* `Skeleton.ratioCap_stageLaws_excess_le_stageGap` and
  `Skeleton.ratioCap_stageLaws_discreteRelEntropy_le_succ_add` — the gap link and the chain's end
  for the sweep `CappedRamp.stageLaws C` on the derivations of a productive grammar with a proper,
  strictly positive, subcritical base, a cyclic component reachable from the start, the node count
  as the size, at every ratio cap, every repeat measure, `δ > 0`, `η > 0` and every clock with
  slack.

## Modeling decisions

* **The excess in `[0, ∞]`.** `ℒ_j(μ_j) − ℒ_j(Q_{λ_j})` is the truncated difference of `ℝ≥0∞`;
  since the untruncated ramp minimises `ℒ_j` over a family containing `μ_j`, nothing is truncated.
  The gap is real and enters through `ENNReal.ofReal`, the tolerance `η` likewise.
* **The strength read in `ℝ≥0`.** The stage law reads `λ_j` through `toNNReal`; so do the
  Lagrangian and the untruncated ramp here, and the results state `λ_j ≠ ⊤`.
* **Only the contract is read.** The general results use the fields of `CappedRamp.IsBudgetedSweep`
  (qualification, identity of the stage law, membership, readings and nesting of budgets), the
  minimality of the ramp (`Ramp.isMinimizer_truncatedProjection`) and the truncation gap at the
  frontier (`CappedRamp.truncatedProjection_lagrangian_le_add_stageGap`); the derivation results
  obtain the contract from `Skeleton.ratioCap_isBudgetedSweep_of_derivations`.
* **Laws named, not built.** Every law here is named by an extremal property of the family of the
  base; nothing edits a probability.

## Scope

* The bounds are one-sided: the relative entropy may fall by up to `η` from one stage to the next;
  no rise is claimed (a rise is proved elsewhere only where the strength vanishes or the frontier
  does not grow, `CappedRamp.IsBudgetedSweep.entropy_le_succ`).
* The gap and chain-end results need a base charging every outcome; on the derivations this is
  the strict positivity and subcriticality of the base, and the contract needs a cyclic component
  reachable from the start. With an acyclic reach nothing here applies.
* No rate in `j` and no bound on the size of `η` relative to the entropy are claimed.
* The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
  The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
  (`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

budgeted sweep, relative entropy, truncation gap, Lagrangian, ratio cap, slack
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {C : RatioCap.{0} T} {P : ProbabilityMeasure T} {sz : T → ℕ} {R : RepeatMeasure T}
  {δ η : ℝ} {N : ℕ → ℕ} {law : ℕ → ProbabilityMeasure T}

/-- **The excess link.** Along a budgeted sweep on a clock with slack, the relative entropy of the
stage law `μ_j` from the base is at most that of `μ_{j+1}` plus the excess of stage `j`'s Lagrangian
at `μ_j` over its value at the untruncated ramp `Q_{λ_j}` at the stage's least strength `λ_j`:
`μ_{j+1}` is a member of the untruncated family meeting stage `j`'s budget, while `μ_j` sits on it.
The strength is finite. -/
theorem IsBudgetedSweep.discreteRelEntropy_le_add_excess
    (hsw : IsBudgetedSweep C P sz R δ η N law) {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    stageStrength C P sz R δ η N law j ≠ ⊤ ∧
      InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) ≤
        InformationTheory.discreteRelEntropy (law (j + 1) : Measure T) (P : Measure T) +
          (Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
              (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
              (law j : Measure T) -
            Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
              (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
              (Ramp.truncatedProjection P sz ⊤ R (earlierStages N law j)
                (stageDrawCount N (N (j + 1)) j)
                (stageStrength C P sz R δ η N law j).toNNReal : Measure T)) := by
  refine ⟨(hsw.qualifying j).2.2.1, ?_⟩
  set F := earlierStages N law j
  set m := stageDrawCount N (N (j + 1)) j
  set lam := (stageStrength C P sz R δ η N law j).toNNReal with hlam
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ m := hN.stageDrawCount_pos j
  have hmem : ClassInvariantLaw.IsMember (P : Measure T) (truncatedSize sz ⊤) (law (j + 1) : Measure
      T) :=
    (isMember_truncatedSize_top_iff _ sz _).2
        (ClassInvariantLaw.IsMember.of_truncatedSize (hsw.isMember (j
        + 1)))
  have hmin := (Ramp.isMinimizer_truncatedProjection P R sz ⊤ hF hm lam).2 _ hmem
  have hS : (lam : ℝ≥0∞) * R.perDraw F (law (j + 1) : Measure T) m ≤
      lam * R.perDraw F (law j : Measure T) m := by
    rcases eq_or_ne lam 0 with h0 | h0
    · simp [h0]
    have hpos : 0 < stageStrength C P sz R δ η N law j :=
      pos_iff_ne_zero.2 fun h => h0 (by rw [hlam, h, ENNReal.toNNReal_zero])
    have h1 := hsw.budget_nested ⊤ j hpos _ hmem (hsw.stageReading_le (j + 1))
    have h2 := hsw.stageReading_eq j hpos
    have h12 := h1.trans h2.ge
    rw [Ramp.reading_eq_mul_toReal_perDraw R hF _ hm,
      Ramp.reading_eq_mul_toReal_perDraw R hF _ hm] at h12
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hD : (0 : ℝ) < (F.drawCount : ℝ) + m := by positivity
    rw [div_le_div_iff_of_pos_right hD, mul_le_mul_iff_right₀ hm0] at h12
    gcongr
    exact (ENNReal.toReal_le_toReal (R.perDraw_ne_top _ hm) (R.perDraw_ne_top _ hm)).1 h12
  have hfin : (lam : ℝ≥0∞) * R.perDraw F (law j : Measure T) m ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (R.perDraw_ne_top _ hm)
  refine ENNReal.le_of_add_le_add_right hfin ?_
  set e := Ramp.lagrangian (P : Measure T) R F m lam (law j : Measure T) -
    Ramp.lagrangian (P : Measure T) R F m lam
      (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T)
  calc InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) +
        lam * R.perDraw F (law j : Measure T) m
      = Ramp.lagrangian (P : Measure T) R F m lam (law j : Measure T) := rfl
    _ ≤ Ramp.lagrangian (P : Measure T) R F m lam
          (Ramp.truncatedProjection P sz ⊤ R F m lam : Measure T) + e := le_add_tsub
    _ ≤ Ramp.lagrangian (P : Measure T) R F m lam (law (j + 1) : Measure T) + e := by
        gcongr
    _ = InformationTheory.discreteRelEntropy (law (j + 1) : Measure T) (P : Measure T) +
          lam * R.perDraw F (law (j + 1) : Measure T) m + e := rfl
    _ ≤ InformationTheory.discreteRelEntropy (law (j + 1) : Measure T) (P : Measure T) +
          lam * R.perDraw F (law j : Measure T) m + e := by gcongr
    _ = InformationTheory.discreteRelEntropy (law (j + 1) : Measure T) (P : Measure T) + e +
          lam * R.perDraw F (law j : Measure T) m := by ring

/-- **The gap link.** Along a budgeted sweep on a clock with slack, against a base charging every
outcome, the excess of stage `j`'s Lagrangian at the stage law over its value at the untruncated
ramp is at most the truncation gap at the frontier's sharp tail certificate, which is at most the
tolerance `η`; the strength and the certificate are finite. -/
theorem IsBudgetedSweep.excess_le_stageGap (hsw : IsBudgetedSweep C P sz R δ η N law)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    stageStrength C P sz R δ η N law j ≠ ⊤ ∧
      sharpTailBound C P sz R (earlierStages N law j) (stageDrawCount N (N (j + 1)) j)
          (stageStrength C P sz R δ η N law j).toNNReal (stageFrontier C P sz R δ η N law j) ≠
        ⊤ ∧
      Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
          (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
          (law j : Measure T) -
        Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
          (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
          (Ramp.truncatedProjection P sz ⊤ R (earlierStages N law j)
            (stageDrawCount N (N (j + 1)) j)
            (stageStrength C P sz R δ η N law j).toNNReal : Measure T) ≤
        ENNReal.ofReal (stageGap C P sz R (earlierStages N law j)
          (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
          (stageFrontier C P sz R δ η N law j)
          (sharpTailBound C P sz R (earlierStages N law j) (stageDrawCount N (N (j + 1)) j)
            (stageStrength C P sz R δ η N law j).toNNReal
            (stageFrontier C P sz R δ η N law j)).toReal) ∧
      stageGap C P sz R (earlierStages N law j) (stageDrawCount N (N (j + 1)) j)
          (stageStrength C P sz R δ η N law j).toNNReal (stageFrontier C P sz R δ η N law j)
          (sharpTailBound C P sz R (earlierStages N law j) (stageDrawCount N (N (j + 1)) j)
            (stageStrength C P sz R δ η N law j).toNNReal
            (stageFrontier C P sz R δ η N law j)).toReal ≤ η := by
  obtain ⟨-, -, hlam, hcert, hgap⟩ := hsw.qualifying j
  refine ⟨hlam, hcert, ?_, hgap⟩
  set F := earlierStages N law j
  set m := stageDrawCount N (N (j + 1)) j
  set lam := (stageStrength C P sz R δ η N law j).toNNReal
  set J := stageFrontier C P sz R δ η N law j
  have hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ m := hN.stageDrawCount_pos j
  have h2 := truncatedProjection_lagrangian_le_add_stageGap C P hP sz R hF hm lam J rfl
  have hle := iSup_staleness_le_sharpTailBound C P sz R hF hm lam J
  have := nonempty_of_isProbabilityMeasure (P : Measure T)
  have hΛ : 0 ≤ R.bound F m := R.gradBound_nonneg (Ramp.isLawProfile_lawProfile hF) m
  have hmono := monotoneOn_stageGap C P sz R F m lam J hΛ (Set.mem_Ici.2 ENNReal.toReal_nonneg)
    (Set.mem_Ici.2 ENNReal.toReal_nonneg) (ENNReal.toReal_mono hcert hle)
  rw [tsub_le_iff_right, hsw.law_eq j]
  exact (h2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hmono))).trans_eq (add_comm _ _)

/-- **At strength zero the excess vanishes.** Along a budgeted sweep on a clock with slack, at a
stage of strength `0` the stage law and the untruncated ramp at the stage's strength are both the
base, and both have Lagrangian `0`. -/
theorem IsBudgetedSweep.excess_eq_zero_of_strength_eq_zero
    (hsw : IsBudgetedSweep C P sz R δ η N law) {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ)
    (h0 : stageStrength C P sz R δ η N law j = 0) :
    (law j : Measure T) = P ∧
      (Ramp.truncatedProjection P sz ⊤ R (earlierStages N law j)
        (stageDrawCount N (N (j + 1)) j)
        (stageStrength C P sz R δ η N law j).toNNReal : Measure T) = P ∧
      Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
        (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
        (law j : Measure T) = 0 ∧
      Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
        (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
        (Ramp.truncatedProjection P sz ⊤ R (earlierStages N law j)
          (stageDrawCount N (N (j + 1)) j)
          (stageStrength C P sz R δ η N law j).toNNReal : Measure T) = 0 ∧
      Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
          (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
          (law j : Measure T) -
        Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
          (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
          (Ramp.truncatedProjection P sz ⊤ R (earlierStages N law j)
            (stageDrawCount N (N (j + 1)) j)
            (stageStrength C P sz R δ η N law j).toNNReal : Measure T) = 0 := by
  have hF : ∀ k ∈ (earlierStages N law j).stages,
      IsProbabilityMeasure ((earlierStages N law j).law k) :=
    fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N law j i
  have hm : 1 ≤ stageDrawCount N (N (j + 1)) j := hN.stageDrawCount_pos j
  have hl : (stageStrength C P sz R δ η N law j).toNNReal = 0 := by rw [h0, ENNReal.toNNReal_zero]
  have h1 : (law j : Measure T) = P := by
    rw [hsw.law_eq j, hl]
    exact Ramp.truncatedProjection_zero P R sz _ hF hm
  have h2 : (Ramp.truncatedProjection P sz ⊤ R (earlierStages N law j)
      (stageDrawCount N (N (j + 1)) j)
      (stageStrength C P sz R δ η N law j).toNNReal : Measure T) = P := by
    rw [hl]
    exact Ramp.truncatedProjection_zero P R sz _ hF hm
  have h3 : Ramp.lagrangian (P : Measure T) R (earlierStages N law j)
      (stageDrawCount N (N (j + 1)) j) (stageStrength C P sz R δ η N law j).toNNReal
      (P : Measure T) = 0 := by
    rw [Ramp.lagrangian_eq, hl, InformationTheory.discreteRelEntropy_self, ENNReal.coe_zero,
      zero_mul, add_zero]
  exact ⟨h1, h2, by rw [h1]; exact h3, by rw [h2]; exact h3, by rw [h1, h3, zero_tsub]⟩

/-- **The relative entropy falls by at most the tolerance.** Along a budgeted sweep on a clock with
slack, against a base `P` charging every outcome, the stage laws `μ_j` satisfy
`KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + η`, `η` the truncation tolerance, at every stage, at a positive
strength and across a rising frontier included. -/
theorem IsBudgetedSweep.discreteRelEntropy_le_succ_add (hsw : IsBudgetedSweep C P sz R δ η N law)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) {σ : ℝ} (hN : IsSlackCheckpoints N σ) (j : ℕ) :
    InformationTheory.discreteRelEntropy (law j : Measure T) (P : Measure T) ≤
      InformationTheory.discreteRelEntropy (law (j + 1) : Measure T) (P : Measure T)
          + ENNReal.ofReal η := by
  obtain ⟨-, h1⟩ := hsw.discreteRelEntropy_le_add_excess hN j
  obtain ⟨-, -, h2, h3⟩ := hsw.excess_le_stageGap hP hN j
  exact h1.trans (add_le_add le_rfl (h2.trans (ENNReal.ofReal_le_ofReal h3)))

end CappedRamp

namespace Skeleton

open ClassInvariantLaw Occupancy StageClock CappedRamp

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The gap link on the derivations.** On a productive grammar with a proper, strictly positive,
subcritical base and a cyclic component reachable from the start, at every ratio cap `C`, every
repeat measure, `δ > 0`, `η > 0` and every clock with slack, at every stage of the sweep
`CappedRamp.stageLaws C` (node count as the size), the Lagrangian excess of the stage law over
the untruncated ramp is at most the truncation gap at the sharp tail certificate, which is at most
`η`; the strength and the certificate are finite. -/
theorem ratioCap_stageLaws_excess_le_stageGap (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : RatioCap.{0} (G.Derivation s)) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (j : ℕ) :
    let law := stageLaws C Pm DerivationLaw.nodeCount R δ η N
    let F := earlierStages N law j
    let m := stageDrawCount N (N (j + 1)) j
    let lam := (stageStrength C Pm DerivationLaw.nodeCount R δ η N law j).toNNReal
    let J := stageFrontier C Pm DerivationLaw.nodeCount R δ η N law j
    stageStrength C Pm DerivationLaw.nodeCount R δ η N law j ≠ ⊤ ∧
      sharpTailBound C Pm DerivationLaw.nodeCount R F m lam J ≠ ⊤ ∧
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R F m lam
          (law j : Measure (G.Derivation s)) -
        Ramp.lagrangian (Pm : Measure (G.Derivation s)) R F m lam
          (Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R F m lam :
            Measure (G.Derivation s)) ≤
        ENNReal.ofReal (stageGap C Pm DerivationLaw.nodeCount R F m lam J
          (sharpTailBound C Pm DerivationLaw.nodeCount R F m lam J).toReal) ∧
      stageGap C Pm DerivationLaw.nodeCount R F m lam J
          (sharpTailBound C Pm DerivationLaw.nodeCount R F m lam J).toReal ≤ η := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  exact (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ
    hη).excess_le_stageGap hP hN j

/-- **At strength zero the excess vanishes, on the derivations.** On a productive grammar with a
proper, strictly positive, subcritical base and a cyclic component reachable from the start, at
every ratio cap `C`, every repeat measure, `δ > 0`, `η > 0` and every clock with slack, at a stage
of strength `0` of the sweep `CappedRamp.stageLaws C` (node count as the size) the stage law and the
untruncated ramp at the stage's strength are both the base's law, and both have Lagrangian `0`. -/
theorem ratioCap_stageLaws_excess_eq_zero (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : RatioCap.{0} (G.Derivation s)) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (j : ℕ) :
    let law := stageLaws C Pm DerivationLaw.nodeCount R δ η N
    let F := earlierStages N law j
    let m := stageDrawCount N (N (j + 1)) j
    let lam := (stageStrength C Pm DerivationLaw.nodeCount R δ η N law j).toNNReal
    stageStrength C Pm DerivationLaw.nodeCount R δ η N law j = 0 →
      (law j : Measure (G.Derivation s)) = Pm ∧
      (Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R F m lam :
        Measure (G.Derivation s)) = Pm ∧
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R F m lam
        (law j : Measure (G.Derivation s)) = 0 ∧
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R F m lam
        (Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R F m lam :
          Measure (G.Derivation s)) = 0 ∧
      Ramp.lagrangian (Pm : Measure (G.Derivation s)) R F m lam
          (law j : Measure (G.Derivation s)) -
        Ramp.lagrangian (Pm : Measure (G.Derivation s)) R F m lam
          (Ramp.truncatedProjection Pm DerivationLaw.nodeCount ⊤ R F m lam :
            Measure (G.Derivation s)) = 0 :=
  (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ
    hη).excess_eq_zero_of_strength_eq_zero hN j

/-- **The relative entropy of the sweep on the derivations falls by at most the tolerance.** On a
productive grammar with a proper, strictly positive, subcritical base `P` and a cyclic component
reachable from the start, at every ratio cap `C`, every repeat measure, `δ > 0`, `η > 0` and every
clock with slack, the stage laws `μ_j` of `CappedRamp.stageLaws C` (node count as the size) satisfy
`KL(μ_j ‖ P) ≤ KL(μ_{j+1} ‖ P) + η` at every stage. -/
theorem ratioCap_stageLaws_discreteRelEntropy_le_succ_add (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V}
    (C : RatioCap.{0} (G.Derivation s)) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (j : ℕ) :
    InformationTheory.discreteRelEntropy (stageLaws C Pm DerivationLaw.nodeCount R δ η N j :
        Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) ≤
      InformationTheory.discreteRelEntropy (stageLaws C Pm DerivationLaw.nodeCount R δ η N (j + 1) :
        Measure (G.Derivation s)) (Pm : Measure (G.Derivation s)) + ENNReal.ofReal η := by
  have hP : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm]
    exact G.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  exact (ratioCap_isBudgetedSweep_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ
    hη).discreteRelEntropy_le_succ_add hP hN j

end Skeleton

end PricedGrammars
