/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws

/-!
# The largest density ratio of a law against a base

A law `μ` on a set of outcomes is compared with a base law `P` through its largest density ratio
`sup_τ μ{τ}/P{τ}` (`RepeatPenalty.maxDensityRatio`), read in `ℝ≥0∞`; its logarithm is the Rényi
divergence of order infinity of `μ` from `P`. This module defines it, and proves that it bounds
the point masses, that a bound on the point masses bounds it, and that a member of the
class-invariant family of `P` truncated at a finite level has a finite largest density ratio.

## Main definitions

* `RepeatPenalty.maxDensityRatio μ P` — `sup_τ μ{τ}/P{τ}` in `ℝ≥0∞`.

## Main results

* `RepeatPenalty.measure_singleton_le_maxDensityRatio_mul` — `μ{τ} ≤ K·P{τ}` at an outcome of
  nonzero finite base mass, `K` the largest density ratio.
* `RepeatPenalty.maxDensityRatio_le_of_le_mul` — a bound `μ{τ} ≤ K·P{τ}` at every outcome bounds
  the largest density ratio by `K`.
* `RepeatPenalty.maxDensityRatio_ne_top_of_isMember_truncatedSize` — a member of the family of a
  probability base truncated at a finite level has a finite largest density ratio (countable
  outcomes with measurable singletons).

## Modeling decisions

* **Ratios in `[0, ∞]`.** The ratio is read with the conventions of `ℝ≥0∞`: `0/0 = 0`, and a
  positive mass on a base-null outcome gives `⊤`.
* **Laws named, not built.** Every law here is an argument or a member of the family named by its
  factor; nothing forms a law from another or edits a probability.

## Scope

Definition and three elementary facts. The lower bound `1 ≤ maxDensityRatio μ P`, for a probability
law against a probability base charging every outcome of a countable set, is
`RepeatPenalty.one_le_maxDensityRatio` in `StageDiscoveryRate`; bounds on the ratio of a particular
stage law are proved where that law is defined.

## Tags

density ratio, Rényi divergence of order infinity, class-invariant family, truncation
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RepeatPenalty

variable {T : Type*} [MeasurableSpace T]

/-- **The largest density ratio** `sup_τ μ{τ}/P{τ}` of a law against the base, in `ℝ≥0∞`.
JUNK-FREE conventions of `ℝ≥0∞`: `0/0 = 0`, and a positive mass on a base-null outcome gives
`⊤`. -/
noncomputable def maxDensityRatio (μ P : Measure T) : ℝ≥0∞ :=
  ⨆ τ, μ {τ} / P {τ}

open Filter Topology in
/-- **The largest density ratio bounds the point masses** at an outcome of nonzero finite base mass:
`μ{τ} ≤ K·P{τ}`, `K` the largest density ratio of the law `μ` against the base `P`. -/
lemma measure_singleton_le_maxDensityRatio_mul {T : Type*} [MeasurableSpace T]
    (μ P : MeasureTheory.Measure T) {τ : T} (h0 : (P : Set T → ENNReal) {τ} ≠ (0 : ENNReal))
    (htop : (P : Set T → ENNReal) {τ} ≠ ⊤) : (μ : Set T → ENNReal) {τ} ≤
    PricedGrammars.RepeatPenalty.maxDensityRatio μ P * (P : Set T → ENNReal) {τ} :=
  calc μ {τ} = μ {τ} / P {τ} * P {τ} := (ENNReal.div_mul_cancel h0 htop).symm
    _ ≤ maxDensityRatio μ P * P {τ} := by
        gcongr
        exact le_iSup (fun τ => μ {τ} / P {τ}) τ

open Filter Topology in
/-- **A bound `μ{τ} ≤ K·P{τ}` at every outcome bounds the largest density ratio** of the law `μ`
against the base `P` by `K`. -/
lemma maxDensityRatio_le_of_le_mul {T : Type*} [MeasurableSpace T] {μ P : MeasureTheory.Measure T}
    {K : ENNReal} (h : ∀ (τ : T), (μ : Set T → ENNReal) {τ} ≤ K * (P : Set T → ENNReal) {τ}) :
    PricedGrammars.RepeatPenalty.maxDensityRatio μ P ≤ K :=
  iSup_le fun τ => ENNReal.div_le_of_le_mul (h τ)

open Filter Topology in
/-- **A member of the family truncated at a finite level has a finite largest density ratio**
against the base. Here the base is a probability law. -/
theorem maxDensityRatio_ne_top_of_isMember_truncatedSize {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {P : MeasureTheory.Measure T}
    [MeasureTheory.IsProbabilityMeasure P] {sz : T → ℕ} {J : ℕ} {Q : MeasureTheory.Measure T}
    (h : ClassInvariantLaw.IsMember P
    (ClassInvariantLaw.truncatedSize sz (↑J : ℕ∞)) Q) :
    PricedGrammars.RepeatPenalty.maxDensityRatio Q P ≠ ⊤ := by
  obtain ⟨c, C, -, hC, hb⟩
      := (ClassInvariantLaw.IsMember.exists_density_bounds_truncatedSize
      h)
  exact ne_top_of_le_ne_top hC (maxDensityRatio_le_of_le_mul fun τ => (hb τ).2)

end RepeatPenalty

end PricedGrammars
