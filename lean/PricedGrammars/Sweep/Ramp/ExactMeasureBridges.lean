/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.ExactRepeatMeasure

/-!
# The exact measure reads the expected repeats per draw and the coincidence probabilities

A run draws in stages, and the exact measure `Ramp.exactMeasure` is the repeat measure whose
reading is the run's expected repeat fraction (`Ramp.reading_exactMeasure`). This file reads two
more of its objects in the terms of the run itself: its per-draw reading of a candidate stage is
the stage's expected repeats per draw, `(N − 𝔼 U)/m`, and its per-derivation gradient, read in
`ℝ≥0∞`, is the probability `1 − h(τ)(1 − Q{τ})^{m − 1}` that a fresh draw of `τ` coincides with
one of the run's other draws.

## Main results

* `Ramp.perDraw_exactMeasure` — `r(N; Q) = (N − 𝔼 U)/m` at the exact measure, for a history of
  probability laws and a probability candidate.
* `Ramp.ofReal_grad_exactMeasure` — the gradient at the exact measure is the coincidence
  probability of the outcome, for a candidate of point masses at most one.

## Modeling decisions

* **Equalities in `ℝ≥0∞`.** The per-draw readings are compared in `ℝ≥0∞`, where both sides take
  the junk value `⊤` at a stage of no draws with repeats.
* **Hypotheses.** The exact measure's total is the expected repeats `N − 𝔼 U` only when the run's
  laws are probability laws (otherwise the expected distinct count may exceed the draws and the
  truncated difference differs from the real one); the gradient is read as `1 − Q{τ}` in `ℝ`,
  which needs the candidate's point masses at most one.
* **Laws named, not built.** Every law here is an argument; nothing edits a probability.

## Scope

Two identities of the exact measure. Countable outcomes with measurable singletons only, as for
the exact measure. The ramp, its objective, its minimisers and its stationarity form are stated
once, over every repeat measure (`RampRepeatPenalty` and the modules after it); at the exact
measure they are read through these identities and `Ramp.reading_exactMeasure`, and no second
copy of them in the expected repeats is stated.

## Tags

exact measure, repeat measure, coincidence probability, expected repeats
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-- **The exact measure's per-draw reading is the expected repeats per draw of the stage**:
`r(N; Q) = (N − 𝔼 U)/m` at the exact measure, for a history of probability laws and a probability
candidate `Q`, `m` the stage's draws, `N` the run's draws through the stage and `𝔼 U` its expected
number of distinct outcomes. -/
theorem perDraw_exactMeasure {F : DrawFamily T κ}
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) (Q : Measure T)
    [IsProbabilityMeasure Q] (m : ℕ) :
    (exactMeasure : RepeatMeasure T).perDraw F Q m = (F.extend Q m).repeatsPerDraw none := by
  have hF' := RepeatPenalty.isProbabilityMeasure_extend_law hF (Q := Q) m
  have hfin : (F.extend Q m).expectedRepeats ≠ ⊤ := by
    rw [DrawFamily.expectedRepeats_eq]
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) tsub_le_self
  rw [RepeatMeasure.perDraw, total_exactMeasure, ← DrawFamily.toReal_expectedRepeats _ hF',
    ENNReal.ofReal_toReal hfin, DrawFamily.repeatsPerDraw_eq, DrawFamily.count_extend_none]

/-- **The exact measure's per-derivation gradient read in `ℝ≥0∞`** is the coincidence probability
`1 − h(τ)(1 − Q{τ})^{m − 1}` of the outcome `τ`, `h(τ)` its miss probability under the history and
`m` the stage's draws, for a candidate `Q` of point masses at most one. -/
lemma ofReal_grad_exactMeasure (F : DrawFamily T κ) {Q : Measure T} (hQ : ∀ τ, Q {τ} ≤ 1)
    (m : ℕ) (τ : T) :
    ENNReal.ofReal ((exactMeasure : RepeatMeasure T).grad F m τ (Q {τ}).toReal) =
      1 - F.missProb τ * (1 - Q {τ}) ^ (m - 1) := by
  have hmiss : F.missProb τ ≤ 1 := Finset.prod_le_one' fun _ _ => pow_le_one₀ zero_le tsub_le_self
  have hx : F.missProb τ * (1 - Q {τ}) ^ (m - 1) ≤ 1 :=
    mul_le_one' hmiss (pow_le_one₀ zero_le tsub_le_self)
  rw [← ENNReal.ofReal_toReal (a := 1 - F.missProb τ * (1 - Q {τ}) ^ (m - 1))
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
    ENNReal.toReal_sub_of_le hx ENNReal.one_ne_top, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (hQ τ) ENNReal.one_ne_top, ENNReal.toReal_one,
    grad_exactMeasure]

end Ramp

end PricedGrammars
