/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.ExactRepeatMeasure
public import PricedGrammars.Sweep.Ramp.SizeCapContract
public import PricedGrammars.Witness.ChainTruncationWitness
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Sweep.FinsetBrackets
import PricedGrammars.Sweep.Ramp.GeometricClockStages
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.Ramp.StageLevelReadings

/-!
# The one-loop grammar: after a stage of strength zero the budgets need not nest

On the grammar `S → a⟨S⟩ | b` at the base `(99/100, 1/100)` every derivation is rare, so the base
itself serves stage `0` within the budget `3/5` and that stage's strength is zero. A law that puts
`999/1000` of its mass on the shortest derivation draws it three times at stage `0`, two draws in
three repeats, and misses stage `0`'s budget. After three draws from the base the same law meets
stage `1`'s budget: the base's three draws are fresh, and they are a third of the run.

## Main results

* `ChainZeroStrengthWitness.budget_not_nested` — the statement above, at every ratio cap, every
  tolerance `η ≥ 0` and every truncation level `J ≥ 2`.

## Modeling decisions

* The grammar is `ChainTruncationWitness.skeleton`; the base is given by its row, which is, at
  every positive charge, the chart image of a share vector.
* The law is one member of the family truncated at `2`, hence of the family at every `J ≥ 2`.

## Scope

* One hand-built grammar, one base and one budget: a witness that the positive strength of the
  earlier stage is needed for the budgets of the sweep to nest.

## Tags

witness, sweep, stage strength, budget, nesting
-/

@[expose] public section

open MeasureTheory PricedGrammars.Occupancy PricedGrammars.Ramp ClassInvariantLaw

open scoped ENNReal NNReal

namespace PricedGrammars.ChainZeroStrengthWitness

open Skeleton DerivationLaw ChainTruncationWitness

/-- **Every proper law of the grammar with the row `(99/100, 1/100)`** is strictly positive and
subcritical. -/
theorem isPositiveLaw_and_isSubcriticalLaw {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hP0 : P 0 = ![99 / 100, 1 / 100]) :
    skeleton.IsPositiveLaw P ∧ skeleton.IsSubcriticalLaw P := by
  have h0 : P 0 0 = 99 / 100 := by rw [hP0]; rfl
  have h1 : P 0 1 = 1 / 100 := by rw [hP0]; rfl
  refine ⟨fun R p => ?_, isSubcriticalLaw_of_meanMatrix_mulVec_lt hPp.1 (d := fun _ => 1)
    (fun _ => one_pos) fun R => ?_⟩
  · fin_cases R
    fin_cases p
    · exact h0.symm ▸ (by norm_num)
    · exact h1.symm ▸ (by norm_num)
  · fin_cases R
    simp [Matrix.mulVec, dotProduct, meanMatrix, h0]
    norm_num

/-- **The budgets need not nest after a stage of strength zero**, on the grammar `S → a⟨S⟩ | b`,
whose start is on a cycle. Every proper law with the row `(99/100, 1/100)` is strictly positive,
subcritical and, at every positive charge, the chart image of a share vector. For the sweep from
it, at every ratio cap, under the exact measure, with the budget `3/5`, every tolerance `η ≥ 0` and
the geometric clock from `1`: stage `0` has strength zero, and some law, a member of the size family
truncated at every `J ≥ 2`, meets stage `1`'s budget and exceeds stage `0`'s. -/
theorem budget_not_nested :
    skeleton.Productive ∧ skeleton.IsPreconditioned 0 ∧
    ¬ Condensation.IsAcyclicBelow skeleton 0 ∧
    ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P), P 0 = ![99 / 100, 1 / 100] →
      skeleton.IsPositiveLaw P ∧ skeleton.IsSubcriticalLaw P ∧
      (∀ γ : skeleton.ProdFun, skeleton.IsPositiveCharge γ →
        ∃ m : skeleton.ProdFun, skeleton.IsShareVector m ∧ skeleton.chart γ m = P) ∧
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
        ∀ (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0)) (η : ℝ), 0 ≤ η →
          let N := StageClock.geometricCheckpoints 1
          let law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (3 / 5) η N
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (3 / 5) η N law 0 = 0 ∧
          ∃ Q : Measure (skeleton.Derivation 0),
            (∀ J : ℕ, 2 ≤ J → IsMember (Pm : Measure (skeleton.Derivation 0))
              (truncatedSize nodeCount J) Q) ∧
            exactMeasure.reading (StageClock.earlierStages N law 1) Q
              (StageClock.stageDrawCount N (N (1 + 1)) 1) ≤ 3 / 5 ∧
            3 / 5 < exactMeasure.reading (StageClock.earlierStages N law 0) Q
              (StageClock.stageDrawCount N (N (0 + 1)) 0) := by
  refine ⟨admissible.1, admissible.2, not_isAcyclicBelow_zero, fun P hPp hP0 => ?_⟩
  obtain ⟨hpos, hsub⟩ := isPositiveLaw_and_isSubcriticalLaw hPp hP0
  refine ⟨hpos, hsub, fun γ hγ => ⟨skeleton.chartInv γ P,
    ChargedChartBijection.isShareVector_chartInv hγ hPp hpos hsub,
    ChargedChartBijection.chart_chartInv hγ hPp hpos hsub⟩, fun Pm hPm C η hη => ?_⟩
  intro N law
  have h0 : P 0 0 = 99 / 100 := by rw [hP0]; rfl
  have h1 : P 0 1 = 1 / 100 := by rw [hP0]; rfl
  -- the base's masses
  have hmass : ∀ k, ((Pm : Measure (skeleton.Derivation 0)) {chainDeriv k}).toReal =
      (99 / 100) ^ k * (1 / 100) := fun k => by
    rw [hPm, RootConditioning.derivationMeasure_singleton _ _ hsub, prob_chainDeriv, h0, h1,
      ENNReal.toReal_ofReal (by positivity)]
  have hle : ∀ τ, ((Pm : Measure (skeleton.Derivation 0)) {τ}).toReal ≤ 1 / 100 := fun τ => by
    rw [eq_chainDeriv τ, hmass]
    have := pow_le_one₀ (n := nodeCount τ - 1) (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num)
    linarith
  set a := chainDeriv 0 with ha
  have hPa : ((Pm : Measure (skeleton.Derivation 0)) {a}).toReal = 1 / 100 := by
    rw [ha, hmass]; norm_num
  have hsz : ∀ τ : skeleton.Derivation 0, nodeCount τ ≤ 1 ↔ τ = a := fun τ => by
    constructor
    · intro h
      rw [eq_chainDeriv τ, Nat.sub_eq_zero_of_le h]
    · rintro rfl
      rw [ha, nodeCount_chainDeriv]
  -- the member
  obtain ⟨Q, hQp, hQm, hQ⟩ := exists_isMember_truncatedSize_of_hasSum
    (Pm : Measure (skeleton.Derivation 0)) nodeCount 2
    (f := fun n => if n ≤ 1 then 999 / 10 else 1 / 990)
    (fun n => by split_ifs <;> norm_num)
    (fun n hn => by rw [if_neg (by omega), if_neg (by omega)])
    (by
      classical
      have e1 := (RepeatPenalty.hasSum_toReal_measure_singleton
        (Pm : Measure (skeleton.Derivation 0))).mul_right (1 / 990 : ℝ)
      have e2 := hasSum_ite_eq a (1 / 100 * (999 / 10 - 1 / 990) : ℝ)
      have e3 := e1.add e2
      norm_num at e3
      refine e3.congr_fun fun τ => ?_
      by_cases h : τ = a
      · rw [if_pos ((hsz τ).2 h), if_pos h, h, hPa]; norm_num
      · rw [if_neg (fun h' => h ((hsz τ).1 h')), if_neg h]; norm_num)
  have hQa : (Q {a}).toReal = 999 / 1000 := by
    rw [hQ, hPa, if_pos ((hsz a).2 rfl)]; norm_num
  have hQs : ∀ τ, τ ≠ a → (Q {τ}).toReal ≤ 1 / 1000 := fun τ hτ => by
    rw [hQ, if_neg (fun h' => hτ ((hsz τ).1 h'))]
    have := hle τ
    linarith
  have hN : StageClock.IsSlackCheckpoints N 1 :=
    StageClock.isSlackCheckpoints_geometricCheckpoints_one
  have hF := fun k i (_ : i ∈ (StageClock.earlierStages N law k).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law k i
  obtain ⟨hm0, hm1, -⟩ := StageClock.stageDrawCount_geometricCheckpoints_one
  obtain ⟨hD0, hh0⟩ := StageClock.earlierStages_geometricCheckpoints_zero law
  obtain ⟨hD1, hh1⟩ := StageClock.earlierStages_geometricCheckpoints_one law
  change StageClock.stageDrawCount N (N (0 + 1)) 0 = 3 at hm0
  change StageClock.stageDrawCount N (N (1 + 1)) 1 = 6 at hm1
  change (StageClock.earlierStages N law 0).drawCount = 0 at hD0
  change (StageClock.earlierStages N law 1).drawCount = 3 at hD1
  -- stage `0` is served by the base
  have hs0 := CappedRamp.stage_eq_base_of_reading_le C Pm nodeCount exactMeasure (δ := 3 / 5) hN hη
    0 (J := 1) le_rfl (fun i hi => by
      have h : (StageClock.earlierStages N law 0).stages = ∅ := Finset.univ_eq_empty
      rw [h] at hi
      exact absurd hi (Finset.notMem_empty i)) (by
      change exactMeasure.reading (StageClock.earlierStages N law 0) _
        (StageClock.stageDrawCount N (N (0 + 1)) 0) ≤ _
      have h := (reading_exactMeasure_mem_of_finset (hF 0)
        (Pm : Measure (skeleton.Derivation 0)) (m := 3) (by norm_num) ∅ (S := 3 / 100)
        (by norm_num) fun τ _ => by
          have := (hh0 τ).1
          have := hle τ
          push_cast
          linarith).2
      rw [hD0] at h
      simp only [Finset.sum_empty] at h
      rw [hm0]
      push_cast at h
      linarith)
  have hl0 : law 0 = Pm := hs0.2
  refine ⟨hs0.1, Q, fun J hJ => IsMember.of_truncatedSize_le hJ hQm, ?_, ?_⟩
  · have h := (reading_exactMeasure_mem_of_finset (hF 1) Q (m := 6) (by norm_num) {a}
      (S := 36 / 1000) (by norm_num) fun τ hτ => by
        have := (hh1 τ).1
        have h2 := hle τ
        have h3 := hQs τ (by simpa using hτ)
        rw [hl0] at this
        push_cast
        linarith).2
    rw [Finset.sum_singleton, Finset.sum_singleton, (hh1 a).1, (hh1 a).2, hD1, hl0, hPa, hQa] at h
    rw [hm1]
    norm_num at h ⊢
    linarith
  · have h := (reading_exactMeasure_mem_of_finset (hF 0) Q (m := 3) (by norm_num) {a}
      (S := 3 / 1000) (by norm_num) fun τ hτ => by
        have := (hh0 τ).1
        have h3 := hQs τ (by simpa using hτ)
        push_cast
        linarith).1
    rw [Finset.sum_singleton, (hh0 a).1, (hh0 a).2, hD0, hQa] at h
    rw [hm0]
    norm_num at h ⊢
    linarith

end PricedGrammars.ChainZeroStrengthWitness
