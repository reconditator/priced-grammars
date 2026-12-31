/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapStages
import PricedGrammars.Sweep.Ramp.RampStageLogBounds
import PricedGrammars.Sweep.Ramp.SizeCapInvariant
import PricedGrammars.Sweep.StageDrawCountBounds

/-!
# One stage's size factor is nondecreasing when its history is no staler at a larger size

A stage law `Q` of the sweep multiplies the base's mass of each size by one factor
`q_n/p_n = e^{−λ ς_n}/Z`, with `ς_n` the staleness of the size `n`: the base's average, over the
outcomes of the size, of the repeat measure's gradient at the mass `Q` gives them. The factor is not
nondecreasing in the size in general
(`ThreeSizesFactorFallWitness.factor_size_two_lt_factor_size_one`). This module gives a condition on
the base and on one stage's history under which it is.

The base puts at most as much mass on a larger outcome as on a smaller one, and the gradient against
the stage's history is, at every candidate mass, at most as large at a larger outcome as at a
smaller one. Suppose the factor were smaller at the larger of two sizes. Then `Q` would put less
mass on each outcome of the larger size than on each outcome of the smaller one, the gradient, being
nondecreasing in the mass, would be at most as large there, and so would the staleness; but a size
of smaller staleness carries the larger factor.

## Main results

* `Ramp.exp_neg_staleness_le_of_grad_antitone` — for a law with point masses `P(τ)·e^{−λ ς_c}/Z` on
  the classes of the sizes truncated at a level: under the two conditions the class factor is
  nondecreasing in the class.
* `Ramp.truncatedProjection_size_mul_le_of_grad_antitone` — hence the size factor of the ramp
  truncated at a level is nondecreasing, multiplied out:
  `Q(sz = n)·P(sz = n') ≤ Q(sz = n')·P(sz = n)` for `n ≤ n'`.
* `CappedRamp.stageLaws_size_mul_le_of_grad_antitone` — the same for a stage law of the sweep at any
  ratio cap, at a stage at which some level qualifies.
* `Skeleton.ratioCap_stageLaws_size_mul_le_of_grad_antitone` — the same on the derivations of a
  productive grammar with a proper, strictly positive, subcritical base and a cyclic component
  reachable from the start, where a level qualifies at every stage.

## Modeling decisions

* **The history no staler at a larger size** is the gradient `R.grad F m τ q` against the history
  `F`, compared at two outcomes `τ`, `τ'` with `sz τ ≤ sz τ'` at every candidate mass `q ∈ [0, 1]`.
  It constrains the history alone; nothing is assumed about the stage law.
* **The base** is assumed to give an outcome of a size at least the mass of every outcome of a size
  at least as large; in particular all outcomes of one size have one mass.

## Scope

One stage at a time: the condition on the history is a hypothesis at that stage, and nothing here
derives it from the stages before. The truncated class at or beyond the level is covered with the
sizes below it. The least-reading projection, the stage law when no level qualifies, is not covered.

## Tags

ramp, stage law, size factor, staleness, repeat measure
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **A lower bound on the gradient over a class bounds its staleness from below**, on a class of
positive base mass. Here the base is a finite measure, and the gradient is read at the masses the
candidate gives the outcomes of the class. -/
theorem ofReal_le_staleness_of_le_grad (P : Measure T) [IsFiniteMeasure P] {ι : Type*}
    (cls : T → ι) (R : RepeatMeasure T) (F : DrawFamily T κ) (Q : Measure T) (m : ℕ) (c : ι)
    (hc : P (cls ⁻¹' {c}) ≠ 0) {a : ℝ}
    (ha : ∀ τ, cls τ = c → a ≤ R.grad F m τ (Q {τ}).toReal) :
    ENNReal.ofReal a ≤ staleness P cls R F Q m c := by
  have hsum : P (cls ⁻¹' {c}) * ENNReal.ofReal a ≤ ∑' τ, (cls ⁻¹' {c}).indicator
      (fun τ => P {τ} * ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal)) τ := by
    rw [← Measure.tsum_indicator_apply_singleton P _ MeasurableSet.of_discrete,
      ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    by_cases hτ : τ ∈ cls ⁻¹' {c}
    · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (ha τ hτ)) _
    · rw [Set.indicator_of_notMem hτ, Set.indicator_of_notMem hτ, zero_mul]
  calc ENNReal.ofReal a
      = (P (cls ⁻¹' {c}))⁻¹ * (P (cls ⁻¹' {c}) * ENNReal.ofReal a) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc (measure_ne_top _ _), one_mul]
    _ ≤ _ := by rw [staleness]; gcongr

/-- **The class factor is nondecreasing.** Let a probability law `Q` have the point masses
`P(τ)·e^{−λ ς_c}/Z`, `Z > 0` and `P` a probability base, on the classes `c` of the sizes truncated
at `J`, `ς` the staleness of `Q` itself against a history of probability laws. If the base's point
masses do not grow with the size and the gradient against the history does not grow with the size at
any candidate mass, then `e^{−λ ς}` at the class of `τ` is at most that at the class of `τ'`
whenever `sz τ ≤ sz τ'` and `τ` has positive base mass. -/
theorem exp_neg_staleness_le_of_grad_antitone (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ)
    (J : ℕ∞) (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (m : ℕ) (lam : ℝ≥0) (Q : Measure T)
    [IsProbabilityMeasure Q] {Z : ℝ} (hZ : 0 < Z)
    (hpt : ∀ τ, (Q {τ}).toReal = (P {τ}).toReal *
      Real.exp (-(lam * (staleness P (truncatedSize sz J) R F Q m (truncatedSize sz J τ)).toReal))
        / Z)
    (hP : ∀ τ τ', sz τ ≤ sz τ' → P {τ'} ≤ P {τ})
    (hgrad : ∀ τ τ', sz τ ≤ sz τ' → ∀ q, 0 ≤ q → q ≤ 1 → R.grad F m τ' q ≤ R.grad F m τ q)
    {τ τ' : T} (hle : sz τ ≤ sz τ') (hτ : P {τ} ≠ 0) :
    Real.exp (-(lam * (staleness P (truncatedSize sz J) R F Q m (truncatedSize sz J τ)).toReal)) ≤
      Real.exp (-(lam *
        (staleness P (truncatedSize sz J) R F Q m (truncatedSize sz J τ')).toReal)) := by
  rcases le_or_gt J (sz τ : ℕ∞) with hJ | hJ
  · rw [truncatedSize_eq, truncatedSize_eq, min_eq_right hJ,
      min_eq_right (hJ.trans (by exact_mod_cast hle))]
  by_contra hlt
  rw [not_le] at hlt
  set f := Real.exp (-(lam *
    (staleness P (truncatedSize sz J) R F Q m (truncatedSize sz J τ)).toReal))
  set f' := Real.exp (-(lam *
    (staleness P (truncatedSize sz J) R F Q m (truncatedSize sz J τ')).toReal))
  have hτc : truncatedSize sz J τ = (sz τ : ℕ∞) := by rw [truncatedSize_eq, min_eq_left hJ.le]
  have hq0 : ∀ σ, 0 ≤ (Q {σ}).toReal := fun σ => ENNReal.toReal_nonneg
  have hq1 : ∀ σ, (Q {σ}).toReal ≤ 1 := fun σ =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hmass := fun σ => (isLawProfile_lawProfile hF).isMassProfile σ
  -- the class of `τ` is its size, on which the masses and the gradients are constant
  have hlow : ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) ≤
      staleness P (truncatedSize sz J) R F Q m (truncatedSize sz J τ) := by
    have h0 : P (truncatedSize sz J ⁻¹' {truncatedSize sz J τ}) ≠ 0 := fun h =>
      hτ (measure_mono_null (fun σ hσ => congrArg _ (Set.mem_singleton_iff.1 hσ)) h)
    refine ofReal_le_staleness_of_le_grad P _ R F Q m _ h0 fun σ hσ => ?_
    have hσ' : sz σ = sz τ := by
      rw [hτc, truncatedSize_eq] at hσ
      rcases min_choice (sz σ : ℕ∞) J with h | h
      · exact_mod_cast h ▸ hσ
      · exact absurd (h ▸ hσ) hJ.ne'
    have hQσ : (Q {σ}).toReal = (Q {τ}).toReal := by
      rw [hpt σ, hpt τ, hσ, le_antisymm (hP τ σ hσ'.ge) (hP σ τ hσ'.le)]
    rw [hQσ]
    exact hgrad σ τ hσ'.le _ (hq0 τ) (hq1 τ)
  have hhigh : staleness P (truncatedSize sz J) R F Q m (truncatedSize sz J τ') ≤
      ENNReal.ofReal (R.grad F m τ (Q {τ}).toReal) := by
    refine staleness_le_ofReal_of_grad_le P _ R F Q m _ fun σ hσ => ?_
    have hσ' : sz τ ≤ sz σ := by
      have h1 : (sz τ : ℕ∞) ≤ truncatedSize sz J τ' :=
        le_min (by exact_mod_cast hle) hJ.le
      rw [← hσ] at h1
      exact_mod_cast h1.trans (min_le_left _ _)
    have hQσ : (Q {σ}).toReal ≤ (Q {τ}).toReal := by
      rw [hpt σ, hpt τ, hσ]
      refine div_le_div_of_nonneg_right (mul_le_mul ?_ hlt.le (Real.exp_pos _).le
        ENNReal.toReal_nonneg) hZ.le
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hP τ σ hσ')
    exact (hgrad τ σ hσ' _ (hq0 σ) (hq1 σ)).trans
      (R.monotoneOn_gradient _ m (hmass τ) ⟨hq0 σ, hq1 σ⟩ ⟨hq0 τ, hq1 τ⟩ hQσ)
  have hne : staleness P (truncatedSize sz J) R F Q m (truncatedSize sz J τ) ≠ ⊤ :=
    ((staleness_le_bound P _ R hF Q m _).trans_lt ENNReal.ofReal_lt_top).ne
  have hst := ENNReal.toReal_mono hne (hhigh.trans hlow)
  refine absurd hlt (not_lt.2 (Real.exp_le_exp.2 (neg_le_neg ?_)))
  exact mul_le_mul_of_nonneg_left hst lam.coe_nonneg

/-- **The size factor of the truncated ramp is nondecreasing** when the base's point masses do not
grow with the size and the gradient against the history does not grow with the size at any candidate
mass, multiplied out: `Q(sz = n)·P(sz = n') ≤ Q(sz = n')·P(sz = n)` for `n ≤ n'`, `Q` the ramp
truncated at any level `J`, at any strength (history of probability laws, a stage of at least one
draw). -/
theorem truncatedProjection_size_mul_le_of_grad_antitone (P : ProbabilityMeasure T) (sz : T → ℕ)
    (R : RepeatMeasure T) {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {m : ℕ} (hm : 1 ≤ m) (lam : ℝ≥0) (J : ℕ)
    (hP : ∀ τ τ', sz τ ≤ sz τ' → (P : Measure T) {τ'} ≤ (P : Measure T) {τ})
    (hgrad : ∀ τ τ', sz τ ≤ sz τ' → ∀ q, 0 ≤ q → q ≤ 1 → R.grad F m τ' q ≤ R.grad F m τ q)
    {n n' : ℕ} (hn : n ≤ n') :
    (truncatedProjection P sz J R F m lam : Measure T) (sz ⁻¹' {n}) *
        (P : Measure T) (sz ⁻¹' {n'}) ≤
      (truncatedProjection P sz J R F m lam : Measure T) (sz ⁻¹' {n'}) *
        (P : Measure T) (sz ⁻¹' {n}) := by
  obtain ⟨Z, hZ, -, hpt, -, -⟩ := exists_normalizer_truncatedProjection P sz R hF hm lam J
  set Q := truncatedProjection P sz J R F m lam
  set f : T → ℝ := fun τ => Real.exp (-(lam * (staleness (P : Measure T) (truncatedSize sz J) R F Q
    m (truncatedSize sz J τ)).toReal)) with hf
  have hpt' : ∀ τ, (Q : Measure T) {τ} = ENNReal.ofReal (f τ / Z) * (P : Measure T) {τ} := by
    intro τ
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Q : Measure T) {τ}), hpt τ, mul_div_assoc,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _),
      mul_comm]
  have hfibre : ∀ (k : ℕ) (τ : T), sz τ = k →
      (Q : Measure T) (sz ⁻¹' {k}) =
        ENNReal.ofReal (f τ / Z) * (P : Measure T) (sz ⁻¹' {k}) := by
    intro k τ hτ
    rw [← Measure.tsum_indicator_apply_singleton (Q : Measure T) _ MeasurableSet.of_discrete,
      ← Measure.tsum_indicator_apply_singleton (P : Measure T) _ MeasurableSet.of_discrete,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun σ => ?_
    by_cases hσ : σ ∈ sz ⁻¹' {k}
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ, hpt' σ, hf]
      simp only
      rw [truncatedSize_eq, truncatedSize_eq, (show sz σ = k from hσ).trans hτ.symm]
    · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem hσ, mul_zero]
  have hex : ∀ k : ℕ, (P : Measure T) (sz ⁻¹' {k}) ≠ 0 →
      ∃ τ, sz τ = k ∧ (P : Measure T) {τ} ≠ 0 := by
    intro k hk
    by_contra h
    push Not at h
    refine hk ?_
    rw [← Measure.tsum_indicator_apply_singleton (P : Measure T) _ MeasurableSet.of_discrete]
    exact ENNReal.tsum_eq_zero.2 fun σ => Set.indicator_apply_eq_zero.2 (h σ)
  rcases eq_or_ne ((P : Measure T) (sz ⁻¹' {n'})) 0 with h' | h'
  · rw [h', mul_zero]
    exact zero_le
  rcases eq_or_ne ((P : Measure T) (sz ⁻¹' {n})) 0 with h | h
  · obtain ⟨τ', -, -⟩ := hex n' h'
    have hQ : (Q : Measure T) (sz ⁻¹' {n}) = 0 := by
      rw [← Measure.tsum_indicator_apply_singleton (Q : Measure T) _ MeasurableSet.of_discrete]
      refine ENNReal.tsum_eq_zero.2 fun σ => Set.indicator_apply_eq_zero.2 fun hσ => ?_
      rw [hpt' σ, measure_mono_null (Set.singleton_subset_iff.2 hσ) h, mul_zero]
    rw [hQ, zero_mul]
    exact zero_le
  obtain ⟨τ, hτ, hτ0⟩ := hex n h
  obtain ⟨τ', hτ', -⟩ := hex n' h'
  have hff : f τ ≤ f τ' := exp_neg_staleness_le_of_grad_antitone (P : Measure T) sz J R hF m lam
    (Q : Measure T) hZ hpt hP hgrad (hτ.trans_le (hn.trans hτ'.ge)) hτ0
  rw [hfibre n τ hτ, hfibre n' τ' hτ', mul_right_comm, mul_right_comm (ENNReal.ofReal (f τ' / Z)),
    mul_assoc, mul_assoc, mul_comm ((P : Measure T) (sz ⁻¹' {n'}))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hff hZ.le)) _

end Ramp

namespace CappedRamp

open ClassInvariantLaw Occupancy StageClock

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **One stage's size factor is nondecreasing when its history is no staler at a larger size.** At
stage `j` of the sweep at any ratio cap, on a clock with slack, let some level qualify. If the
base's point masses do not grow with the size and the gradient against the stages before `j` does
not grow with the size at any candidate mass, then the size factor of the stage law `μ_j` against
the base `P` is nondecreasing: `μ_j(sz = n)·P(sz = n') ≤ μ_j(sz = n')·P(sz = n)` for `n ≤ n'`. -/
theorem stageLaws_size_mul_le_of_grad_antitone (C : RatioCap.{0} T) (P : ProbabilityMeasure T)
    (sz : T → ℕ) (R : RepeatMeasure T) {δ η : ℝ} {N : ℕ → ℕ} {σ : ℝ} (hN : IsSlackCheckpoints N σ)
    (j : ℕ)
    (hq : ∃ J, IsQualifyingLevel C P sz R δ η (earlierStages N (stageLaws C P sz R δ η N) j)
      (stageDrawCount N (N (j + 1)) j) J)
    (hP : ∀ τ τ', sz τ ≤ sz τ' → (P : Measure T) {τ'} ≤ (P : Measure T) {τ})
    (hgrad : ∀ τ τ', sz τ ≤ sz τ' → ∀ q, 0 ≤ q → q ≤ 1 →
      R.grad (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) τ' q ≤
        R.grad (earlierStages N (stageLaws C P sz R δ η N) j) (stageDrawCount N (N (j + 1)) j) τ q)
    {n n' : ℕ} (hn : n ≤ n') :
    (stageLaws C P sz R δ η N j : Measure T) (sz ⁻¹' {n}) * (P : Measure T) (sz ⁻¹' {n'}) ≤
      (stageLaws C P sz R δ η N j : Measure T) (sz ⁻¹' {n'}) * (P : Measure T) (sz ⁻¹' {n}) := by
  rw [stageLaws_eq, stageLawStep_of_exists C P sz R δ η _ _ hq]
  exact Ramp.truncatedProjection_size_mul_le_of_grad_antitone P sz R
    (fun i _ => RepeatPenalty.isProbabilityMeasure_earlierStages_law N _ j i)
    (hN.stageDrawCount_pos j) _ _
    hP hgrad hn

end CappedRamp

namespace Skeleton

open StageClock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **On the derivations of a grammar.** On a productive grammar with a proper, strictly positive,
subcritical base and a cyclic component reachable from the start, for the sweep at any ratio cap and
repeat measure on a clock with slack, at a budget `δ > 0` and a tolerance `η > 0`, the size being
the node count: at every stage `j` whose history's gradient does not grow with the size at any
candidate mass, and at a base whose derivation masses do not grow with the size, the stage law's
size factor against the base is nondecreasing, multiplied out. -/
theorem ratioCap_stageLaws_size_mul_le_of_grad_antitone (G : Skeleton V) (s : V)
    (hG : G.Productive) (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (Pm : ProbabilityMeasure (G.Derivation s))
    (hPm : (Pm : Measure (G.Derivation s)) = G.derivationMeasure P hPp s)
    (C : CappedRamp.RatioCap.{0} (G.Derivation s)) (R : RepeatMeasure (G.Derivation s))
    (hcyc : ¬ Condensation.IsAcyclicBelow G s) (δ : ℝ) (hδ : 0 < δ) (η : ℝ) (hη : 0 < η)
    (N : ℕ → ℕ) (σ : ℝ) (hN : IsSlackCheckpoints N σ)
    (hP : ∀ τ τ' : G.Derivation s, DerivationLaw.nodeCount τ ≤ DerivationLaw.nodeCount τ' →
      τ'.prob P ≤ τ.prob P) (j : ℕ)
    (hgrad : ∀ τ τ' : G.Derivation s, DerivationLaw.nodeCount τ ≤ DerivationLaw.nodeCount τ' →
      ∀ q, 0 ≤ q → q ≤ 1 →
      R.grad (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) j)
          (stageDrawCount N (N (j + 1)) j) τ' q ≤
        R.grad (earlierStages N (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N) j)
          (stageDrawCount N (N (j + 1)) j) τ q)
    (n n' : ℕ) (hn : n ≤ n') :
    (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
          {τ | DerivationLaw.nodeCount τ = n} *
        (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n'} ≤
      (CappedRamp.stageLaws C Pm DerivationLaw.nodeCount R δ η N j : Measure (G.Derivation s))
          {τ | DerivationLaw.nodeCount τ = n'} *
        (Pm : Measure (G.Derivation s)) {τ | DerivationLaw.nodeCount τ = n} := by
  refine CappedRamp.stageLaws_size_mul_le_of_grad_antitone C Pm DerivationLaw.nodeCount R hN j
    (ratioCap_stageLaws_qualifying_of_derivations hG hPp hPpos hPsub C Pm hPm R hcyc hN hδ hη j)
    (fun τ τ' h => ?_) hgrad hn
  rw [hPm, RootConditioning.derivationMeasure_singleton G hPp hPsub,
    RootConditioning.derivationMeasure_singleton G hPp hPsub]
  exact ENNReal.ofReal_le_ofReal (hP τ τ' h)

end Skeleton

end PricedGrammars
