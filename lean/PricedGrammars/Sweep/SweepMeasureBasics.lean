/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module
public import PricedGrammars.Sweep.StageClock


/-!
# The expected size of the first draws of a staged run

A staged run draws independently, the draw of index `i` from the law of its stage; its law is the
product law `StageClock.sweepMeasure N law` on the sequences of outcomes. The expected
total size of the first `n` draws is the sum, over the draws, of the expected size under the law
of each draw's stage: the sum is taken inside the integral and each term is read on its one-draw
marginal.

## Main results

* `StageClock.lintegral_ofReal_sum_size_sweepMeasure` — the expected total size of the first
  `n` draws is `Σ_{i < n} ∫⁻ sz ∂(law of the stage of i)`.

## Modeling decisions

* **The run is the product law.** `StageClock.sweepMeasure` (a `Measure.infinitePi` of
  the stage laws, the stage of a draw read by `StageClock.stageOf`); the size is any map to
  `ℕ`, read in `ℝ≥0∞`.
* **Laws named, not built.** The stage laws are arguments; nothing edits a probability or forms a
  law from another.

## Scope

One bookkeeping identity about the run's law, for any stage laws on a countable space with
measurable points. That the run's law is a probability measure
(`StageClock.isProbabilityMeasure_sweepMeasure`) and what its one-draw marginals are
(`StageClock.lintegral_comp_eval_sweepMeasure`) is proved with the stage schedule, and a lower bound
on the mean distinct count is proved in another module
(`StageClock.mul_le_integral_distinctCountUpto_of_runReading_le`). Nothing here concerns how the
stage laws are chosen.

## Tags

staged run, product measure, marginal, expected size
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace PricedGrammars

namespace StageClock

variable {T : Type*} [MeasurableSpace T]

open Filter Topology in
open scoped NNReal in
/-- **The expected total size of the first `n` draws** of a staged run is the sum, over these draws,
of the expected size under the law of the draw's stage, for any size with values in `ℕ`. -/
theorem lintegral_ofReal_sum_size_sweepMeasure {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (sz : T → ℕ) (N : ℕ → ℕ)
    (law : ℕ → MeasureTheory.ProbabilityMeasure T) (n : ℕ) :
    ∫⁻ (ω : ℕ → T), ENNReal.ofReal (∑ i ∈ Finset.range n, (↑(sz (ω i)) : ℝ))
      ∂PricedGrammars.StageClock.sweepMeasure N law = ∑ i ∈ Finset.range n, ∫⁻ (τ : T),
      (↑(sz τ) : ENNReal) ∂(↑(law (PricedGrammars.StageClock.stageOf N i)) :
      MeasureTheory.Measure T) := by
  have hpt : ∀ ω : ℕ → T, ENNReal.ofReal (∑ i ∈ Finset.range n, (sz (ω i) : ℝ)) =
      ∑ i ∈ Finset.range n, (sz (ω i) : ℝ≥0∞) := fun ω => by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Nat.cast_nonneg _]
    simp
  simp_rw [hpt]
  rw [lintegral_finsetSum (f := fun i (ω : ℕ → T) => (sz (ω i) : ℝ≥0∞)) _ fun i _ =>
    (Measurable.of_discrete (f := fun τ : T => (sz τ : ℝ≥0∞))).comp (measurable_pi_apply i)]
  exact Finset.sum_congr rfl fun i _ =>
    lintegral_comp_eval_sweepMeasure N law i (f := fun τ : T => (sz τ : ℝ≥0∞))
      Measurable.of_discrete

end StageClock

end PricedGrammars
