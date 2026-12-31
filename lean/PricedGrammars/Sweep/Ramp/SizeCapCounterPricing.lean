/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.CounterSkeleton
public import PricedGrammars.Sweep.Ramp.SizeCapStages
import PricedGrammars.Sweep.Ramp.BudgetStageCounterPricing
import PricedGrammars.Sweep.Ramp.SizeCapInvariant

/-!
# The stage laws of the sweep at any ratio cap, priced on the counter skeleton

A run draws in stages at the checkpoints of a slack clock; over a repeat measure `ℛ`
(`RepeatMeasure`) and at a ratio cap `C` (`CappedRamp.RatioCap`) the law of
stage `j` is chosen against the earlier stages (`CappedRamp.stageLaws C`): the truncated ramp
at the frontier `𝒥` (`CappedRamp.truncationLevel C`, the least level qualifying at the sharp
certificate at `C`), or, when no level qualifies, the least-reading projection onto the closure of
the size family. This file reads every such stage law as the law of a class factor on the sizes
truncated at the stage's frontier, and hence as a priced law of the counter skeleton `G^𝒥`: a
generator draws it from the draw law of the node counter's conditional rows, and its door share
vector on `G^𝒥`, given by the theorems here, is not formed.

* **The factor of a stage law.** When a level qualifies, the stage law is a member of the family
  truncated at `𝒥`: a factor `f > 0`. When none qualifies, the sizes of positive base mass are
  bounded (with unbounded sizes, a positive budget and a positive tolerance a level qualifies at
  every stage at every cap, `CappedRamp.stageLaws_exists_isQualifyingLevel`), the frontier `1 + max
  size` exceeds every size, and the stage law is the least-reading projection, a member of the
  closure (a factor `f ≥ 0`), or, when there is none, the base (the factor `1`).
* **The pricing on the counter skeleton** is read off the factor by
  `Skeleton.counterLaw_stage_pricing` and `Skeleton.maskedCounterLaw_stage_pricing`.

## Main results

* `CappedRamp.exists_factorLaw_stageLaws` — at every ratio cap `C`, over every repeat measure, on
  checkpoints with slack, at a budget `δ > 0` and a tolerance `η > 0`, against a base charging every
  outcome, every stage law of the sweep at `C` is the law of a class factor (`> 0`, or `≥ 0`) on the
  sizes truncated at the stage's frontier `𝒥 ≥ 1`;
  `CappedRamp.stageLaws_size_mul_eq_of_truncationLevel_le` — hence, for sizes `J ≤ n ≤ n'` at or
  beyond the frontier, the stage law's size factor against the base is constant:
  `μ_j(sz = n) · P(sz = n') = μ_j(sz = n') · P(sz = n)`.
* `Skeleton.ratioCap_stageLaws_counter_pricing` — on a productive grammar, with a proper, strictly
  positive, subcritical base, at every ratio cap `C`, on checkpoints with slack, at a budget `δ > 0`
  and a tolerance `η > 0`, every stage law of the sweep at `C` over a repeat measure is the law of a
  factor whose law on the (masked) counter skeleton at the stage's frontier is drawn rows, strictly
  positive and subcritical, on a skeleton admissible from its start, and is the pricing of its share
  vector at the charge lifted by copying of every admissible charge and every positive start value.

## Modeling decisions

* **Pricing coordinates.** No probability is edited: every stage law is NAMED by its extremal
  property and drawn from the draw law of the node counter's conditional rows
  (`Skeleton.stage_drawLaw_theory`); its door share vector on the counter skeleton
  (`counterShares`, `maskedCounterShares`, at a positive charge of that skeleton) prices to it and
  is not formed.
* **Cap-generic.** The cap `C` (a `CappedRamp.RatioCap.{0}`, the history of stage `j` being
  indexed by `Fin j`) enters only through which level qualifies, hence the frontier `𝒥` and the
  stage law; the factor representation and the pricing on the counter skeleton read neither the
  cap nor a field of the interface. The pricing lemmas of `BudgetStageCounterPricing` are reused
  by name.
* **Law-generic where possible.** The factor representation holds for any countable set of
  outcomes, a base charging every outcome, any size map and any repeat measure; the grammar enters
  only through the counter skeleton.
* **The frontier is the stage's own.** `𝒥` is `CappedRamp.truncationLevel C` of the stage
  against its history (the earlier stages and the stage's draw count), as the stage law reads it.

## Scope

Productive grammars; proper, strictly positive, subcritical bases; the stages of
a slack clock; a positive budget and a positive tolerance (used only to rule out the fallback
when the sizes are unbounded). Nothing here bounds the stage exponents, decides which branch a
stage takes, or proves that a tuple of a certificate grid qualifies, at any cap.

The checkpoints `N` with slack `σ` (`StageClock.IsSlackCheckpoints N σ`) are a hypothesis here.
The instance proved in this library is the geometric checkpoints from `N₀ = 1` with slack `1`
(`StageClock.isSlackCheckpoints_geometricCheckpoints_one`, in `StageClock`).

## Tags

repeat measure, ratio cap, stage law, class factor, counter skeleton, share vector, frontier
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

open ClassInvariantLaw StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **Every stage law of the sweep at a ratio cap is the law of a class factor on the sizes
truncated at the stage's frontier.** At every ratio cap `C`, for a base charging every outcome, the
stages of a slack clock, a budget `δ > 0` and a tolerance `η > 0`: the frontier `J` at `C` of stage
`j` against its history is at least `1`, and the stage law is the law of a factor `f > 0` on the
sizes truncated at `J`, or of a factor `f ≥ 0` there. In the proof the first is the truncated ramp
when a level qualifies, or the base when neither a level qualifies nor a least-reading projection
exists; the second is the least-reading projection when no level qualifies, the sizes of the base
being then bounded (`stageLaws_exists_isQualifyingLevel`) and the frontier above every size. -/
theorem exists_factorLaw_stageLaws (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (hP : ∀ τ, (P : Measure T) {τ} ≠ 0) (sz : T → ℕ) (R : RepeatMeasure T)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (j : ℕ) :
    ∃ J : ℕ, ∃ _ : NeZero J,
      J = truncationLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
        (stageDrawCount N (N (j + 1)) j) ∧
      ((∃ f : ℕ → ℝ, (∀ n, 0 < f n) ∧
          (stageLaws C P sz R δ η N j : Measure T) =
            ClassInvariantLaw.factorLaw (P : Measure T) (truncatedSize sz J) (fun c => (f
                c.toNat).toNNReal)) ∨
        ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧
          (stageLaws C P sz R δ η N j : Measure T) =
            ClassInvariantLaw.factorLaw (P : Measure T) (truncatedSize sz J) (fun c => (f
                c.toNat).toNNReal)) := by
  set F := earlierStages N (stageLaws C P sz R δ η N) j with hF
  set m := stageDrawCount N (N (j + 1)) j with hm
  have hj : stageLaws C P sz R δ η N j = stageLawStep C P sz R δ η F m :=
    stageLaws_eq _ _ _ _ _ _ _ _
  by_cases hex : ∃ J, IsQualifyingLevel C P sz R δ η F m J
  · have hJq := (truncationLevel_spec C P sz R δ η F m hex).1
    set J := truncationLevel C P sz R δ η F m with hJ
    refine ⟨J, ⟨by have := hJq.1; omega⟩, rfl, Or.inl ?_⟩
    obtain ⟨g, hgpos, -, hg⟩ := Ramp.isMember_minimizer P (truncatedSize sz J) R F m
      (Ramp.leastStrength P sz J R F m δ).toNNReal
    refine ⟨fun n => (g (min (n : ℕ∞) J) : ℝ), fun n => hgpos _, ?_⟩
    rw [hj, stageLawStep_of_exists C P sz R δ η F m hex, Ramp.truncatedProjection, hg]
    refine factorLaw_congr _ fun τ => ?_
    have hne : truncatedSize sz J τ ≠ ⊤ := by
      rw [truncatedSize_eq]
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top J) (min_le_right _ _)
    change g _ = ((g (min (((truncatedSize sz J τ).toNat : ℕ) : ℕ∞) J) : ℝ)).toNNReal
    rw [ENat.natCast_toNat hne, truncatedSize_eq, min_assoc, min_self, Real.toNNReal_coe]
  · have hJ1 : truncationLevel C P sz R δ η F m =
        1 + sSup (sz '' {τ | (P : Measure T) {τ} ≠ 0}) :=
      truncationLevel_of_not_exists C P sz R δ η F m hex
    set J := truncationLevel C P sz R δ η F m with hJ
    have hJ0 : NeZero J := ⟨by omega⟩
    have hfin : {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0}.Finite := by
      by_contra hinf
      exact hex (stageLaws_exists_isQualifyingLevel C P hP sz hinf R hN hδ hη j)
    have hsub : sz '' {τ | (P : Measure T) {τ} ≠ 0} ⊆ {n | (P : Measure T) (sz ⁻¹' {n}) ≠ 0} := by
      rintro _ ⟨τ, hτ, rfl⟩
      exact fun h0 => hτ (measure_mono_null (fun x hx => by
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        rfl) h0)
    have hlt : ∀ τ, sz τ < J := fun τ => by
      have := le_csSup (hfin.subset hsub).bddAbove ⟨τ, hP τ, rfl⟩
      omega
    rw [hj, stageLawStep_of_not_exists C P sz R δ η F m hex]
    by_cases hlrp : ∃ Q, Ramp.IsLeastReadingProjection (P : Measure T) sz R F m Q
    · obtain ⟨g, -, -, hg⟩ := (Ramp.leastReadingProjection_spec P sz R F m hlrp).1
      refine ⟨J, hJ0, rfl, Or.inr ⟨fun n => (g n : ℝ), fun n => (g n).2, ?_⟩⟩
      rw [hg]
      refine factorLaw_congr _ fun τ => ?_
      change g _ = ((g (truncatedSize sz J τ).toNat : ℝ)).toNNReal
      rw [truncatedSize_eq, min_eq_left (by exact_mod_cast (hlt τ).le), ENat.toNat_natCast,
        Real.toNNReal_coe]
    · rw [Ramp.leastReadingProjection_of_not_exists P sz R F m hlrp]
      refine ⟨J, hJ0, rfl, Or.inl ⟨fun _ => 1, fun _ => one_pos, ?_⟩⟩
      have h1 : (fun c : ℕ∞ => ((fun _ : ℕ => (1 : ℝ)) c.toNat).toNNReal) = 1 := by
        funext c
        exact Real.toNNReal_one
      rw [h1]
      exact (factorLaw_one (P : Measure T) (truncatedSize sz J)).symm

end CappedRamp

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Every stage law of the sweep at a ratio cap is a priced law of a counter skeleton.** On a
productive grammar, with a proper, strictly positive, subcritical base `P` of law `Pm` from `s`, at
every ratio cap `C`, over any repeat measure, at a budget `δ > 0` and a tolerance `η > 0`, at every
stage `j` of a slack clock, with `J` the stage's frontier at `C` (at least `1`): the stage law is
the law of a factor `f > 0` on the sizes truncated at `J`, whose law on the counter skeleton `G^J`
is drawn rows (the output of a priced grammar, or the rows a cut pricing draws), strictly positive
and subcritical, on a skeleton admissible from its start, and whose share vector at the charge
lifted by copying of every admissible charge and every positive start value is a share vector
pricing that law; or it is the law of a factor `f ≥ 0` there, the node counter with its accepting
sizes kept to the factor's positive classes is not refused at `s` (so the counter skeleton masked at
the start to those classes is formed), and the same holds on it. The counter skeleton is formed at
the proof that the node counter is not refused at `s` (`nodeCounter_not_isConstrainRefused`, from
productivity). -/
theorem ratioCap_stageLaws_counter_pricing (hG : G.Productive) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (s : V)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s))
    (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (R : RepeatMeasure (G.Derivation s)) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {N : ℕ → ℕ} {σ : ℝ} (hN : StageClock.IsSlackCheckpoints N σ)
    (law : ℕ → ProbabilityMeasure (G.Derivation s))
    (hlaw : law = CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) :
    ∀ j : ℕ, ∃ J : ℕ, ∃ _ : NeZero J,
      J = CappedRamp.truncationLevel C Pm DerivationLaw.nodeCount R δ η
        (StageClock.earlierStages N law j) (StageClock.stageDrawCount N (N (j + 1)) j) ∧
      ((∃ f : ℕ → ℝ, (∀ n, 0 < f n) ∧
          (law j : Measure (G.Derivation s)) =
            ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
              (fun c => (f c.toNat).toNNReal) ∧
          (∃ γ' : (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).ProdFun,
            (G.counterSkeleton s J
                (nodeCounter_not_isConstrainRefused (hG s) J)).IsAdmissibleGrammar
              (G.counterStart s J (nodeCounter_not_isConstrainRefused (hG s) J)) γ') ∧
          Skeleton.IsDrawnRows
            (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J))
            (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
          (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsPositiveLaw
            (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
          (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsSubcriticalLaw
            (G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∧
          ∀ γ : G.ProdFun, G.IsAdmissibleGrammar s γ → ∀ γ₀ : ℝ, 0 < γ₀ →
            (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).IsShareVector
              (G.counterShares s J (nodeCounter_not_isConstrainRefused (hG s) J)
                ((G.nodeCounter J).liftedCharge s
                  (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀)
                P f) ∧
            (G.counterSkeleton s J (nodeCounter_not_isConstrainRefused (hG s) J)).chart
                ((G.nodeCounter J).liftedCharge s
                  (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀)
                (G.counterShares s J (nodeCounter_not_isConstrainRefused (hG s) J)
                  ((G.nodeCounter J).liftedCharge s
                    (nodeCounter_not_isConstrainRefused (hG s) J) γ γ₀)
                  P f) =
              G.counterLaw s J (nodeCounter_not_isConstrainRefused (hG s) J) P f) ∨
        ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧
          (law j : Measure (G.Derivation s)) =
            ClassInvariantLaw.factorLaw (Pm : Measure (G.Derivation s))
              (ClassInvariantLaw.truncatedSize DerivationLaw.nodeCount J)
              (fun c => (f c.toNat).toNNReal) ∧
          ∃ hs : ¬ ((G.nodeCounter J).keepAccepting (positiveClasses J f)).IsConstrainRefused s,
          (∃ γ' : (G.maskedCounterSkeleton s J (positiveClasses J f) hs).ProdFun,
            (G.maskedCounterSkeleton s J (positiveClasses J f) hs).IsAdmissibleGrammar
              (G.maskedCounterStart s J (positiveClasses J f) hs) γ') ∧
          Skeleton.IsDrawnRows (G.maskedCounterSkeleton s J (positiveClasses J f) hs)
            (G.maskedCounterLaw s J (positiveClasses J f) hs P f) ∧
          (G.maskedCounterSkeleton s J (positiveClasses J f) hs).IsPositiveLaw
            (G.maskedCounterLaw s J (positiveClasses J f) hs P f) ∧
          (G.maskedCounterSkeleton s J (positiveClasses J f) hs).IsSubcriticalLaw
            (G.maskedCounterLaw s J (positiveClasses J f) hs P f) ∧
          ∀ γ : G.ProdFun, G.IsAdmissibleGrammar s γ → ∀ γ₀ : ℝ, 0 < γ₀ →
            (G.maskedCounterSkeleton s J (positiveClasses J f) hs).IsShareVector
              (G.maskedCounterShares s J (positiveClasses J f) hs
                (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s hs γ γ₀)
                P f) ∧
            (G.maskedCounterSkeleton s J (positiveClasses J f) hs).chart
                (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s hs γ γ₀)
                (G.maskedCounterShares s J (positiveClasses J f) hs
                  (((G.nodeCounter J).keepAccepting (positiveClasses J f)).liftedCharge s hs γ γ₀)
                  P f) =
              G.maskedCounterLaw s J (positiveClasses J f) hs P f) := by
  subst hlaw
  intro j
  have hPm0 : ∀ τ, (Pm : Measure (G.Derivation s)) {τ} ≠ 0 := fun τ => by
    rw [hPm, RootConditioning.derivationMeasure_singleton G hPp hPsub τ]
    exact ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hPpos τ) |>.ne'
  obtain ⟨J, hJ, hJeq, hcase⟩ := CappedRamp.exists_factorLaw_stageLaws C Pm hPm0
    DerivationLaw.nodeCount R hδ hη hN j
  refine ⟨J, hJ, hJeq, ?_⟩
  rcases hcase with ⟨f, hf, hlaw⟩ | ⟨f, hf, hlaw⟩
  · exact Or.inl ⟨f, hf, hlaw, counterLaw_stage_pricing hG hPp hPpos hPsub s J hf⟩
  · have hZ := ClassInvariantLaw.classNormalizer_ne_zero_of_eq_factorLaw hlaw
    rw [hPm] at hZ
    exact Or.inr ⟨f, hf, hlaw, keepAccepting_positiveClasses_not_isConstrainRefused _ J hZ,
      maskedCounterLaw_stage_pricing hPp hPpos hPsub s J hZ⟩

end Skeleton

open ClassInvariantLaw PricedGrammars.StageClock in
/-- **At or beyond the frontier the stage law's size factor against the base is constant.** At every
ratio cap, for a base charging every outcome, on a slack clock, at a budget `δ > 0` and a tolerance
`η > 0`: on the sizes `J ≤ n ≤ n'`, `J` the frontier of stage `j`, `μ_j` its law, `P` the base and
`sz` the size, `μ_j(sz = n) · P(sz = n') = μ_j(sz = n') · P(sz = n)` (the sizes at or beyond the
frontier share one class of the stage law's class factor). -/
theorem CappedRamp.stageLaws_size_mul_eq_of_truncationLevel_le {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T]
    (C : PricedGrammars.CappedRamp.RatioCap T) (P : MeasureTheory.ProbabilityMeasure T)
    (hP : ∀ (τ : T), ((↑P : MeasureTheory.Measure T) : Set T → ENNReal) {τ} ≠ (0 : ENNReal))
    (sz : T → ℕ) (R : PricedGrammars.RepeatMeasure T) {δ η : ℝ}
    (hδ : (0 : ℝ) < δ) (hη : (0 : ℝ) < η) {N : ℕ → ℕ} {σ : ℝ}
    (hN : PricedGrammars.StageClock.IsSlackCheckpoints N σ) (j n n' : ℕ)
    (hn : PricedGrammars.CappedRamp.truncationLevel C P sz R δ η
      (PricedGrammars.StageClock.earlierStages N
        (PricedGrammars.CappedRamp.stageLaws C P sz R δ η N) j)
      (PricedGrammars.StageClock.stageDrawCount N (N (j + (1 : ℕ))) j) ≤ n)
    (hnn' : n ≤ n') : ((↑(PricedGrammars.CappedRamp.stageLaws C P sz R δ η N j) :
    MeasureTheory.Measure T) : Set T → ENNReal) {τ | sz τ = n} * ((↑P : MeasureTheory.Measure T) :
    Set T → ENNReal) {τ | sz τ = n'} = ((↑(PricedGrammars.CappedRamp.stageLaws C P sz R
    δ η N j) : MeasureTheory.Measure T) : Set T → ENNReal) {τ | sz τ = n'} * ((↑P :
    MeasureTheory.Measure T) : Set T → ENNReal) {τ | sz τ = n} := by
  obtain ⟨J, _, hJ, hlaw⟩ := exists_factorLaw_stageLaws C P hP sz R hδ hη hN j
  rw [← hJ] at hn
  obtain ⟨f, -, hf⟩ : ∃ f : ℕ → ℝ, (∀ n, 0 ≤ f n) ∧
      (stageLaws C P sz R δ η N j : Measure T) =
        ClassInvariantLaw.factorLaw (P : Measure T) (truncatedSize sz J) (fun c => (f
            c.toNat).toNNReal) := by
    rcases hlaw with ⟨f, hf0, hf⟩ | h
    · exact ⟨f, fun n => (hf0 n).le, hf⟩
    · exact h
  have hcls : ∀ m, J ≤ m → ∀ τ ∈ {τ | sz τ = m}, truncatedSize sz J τ = (J : ℕ∞) := by
    intro m hm τ hτ
    rw [truncatedSize_eq, show sz τ = m from hτ]
    exact min_eq_right (by exact_mod_cast hm)
  rw [hf, factorLaw_apply_of_forall_eq _ _ _ (hcls n hn),
    factorLaw_apply_of_forall_eq _ _ _ (hcls n' (hn.trans hnn'))]
  ring

end PricedGrammars
