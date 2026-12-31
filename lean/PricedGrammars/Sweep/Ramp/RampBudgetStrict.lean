/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.RampBudgetStages

/-!
# Strict attainability of the repeat budget

At a stage of a staged run, with the history `F` fixed and `m` draws for the stage, the repeat
budget `δ` is *strictly attainable* in the family `F_J(P)` (the class-invariant family of the
base `P` over the size map truncated at `J`) when some member `Q` of the family gives the run a
reading `ℛ(N; Q) < δ`. This is the strict companion of `Ramp.IsBudgetAttainable` (reading at
most `δ`).

## Main definitions

* `Ramp.IsBudgetStrictlyAttainable P sz J R F m δ` — some member of the family truncated at `J`
  has reading strictly below `δ`.

## Main results

* `Ramp.isBudgetStrictlyAttainable_iff` — the predicate is, by definition, the existence of a
  member `Q` with `ClassInvariantLaw.IsMember P (truncatedSize sz J) Q` and `R.reading F Q m < δ`.
* `Ramp.IsBudgetStrictlyAttainable.isBudgetAttainable` — a budget strictly attainable is
  attainable.

## Modeling decisions

* **Arguments as in `Ramp.IsBudgetAttainable`.** The base is a measure `P` on the outcomes, the
  size map `sz`, the level `J : ℕ∞` (`J = ⊤` is the untruncated family `F(P)`, so one predicate
  covers `F_J(P)` for `J ∈ ℕ` and `F(P)`), the repeat measure `R`, the history `F`, the stage's
  draw count `m` and the budget `δ : ℝ`. No hypothesis is placed on any of them: the predicate is
  a property of these data. Conditions under which some member reads below the budget are
  `Ramp.exists_isMember_truncatedSize_reading_lt` and `Ramp.budget_of_earlierStages`.
* **The reading.** The budget is read on the repeat measure's reading `R.reading F Q m`, the
  same reading that `Ramp.IsBudgetAttainable` and `Ramp.leastStrength` use.

## Scope

A definition, its unfolding and its monotone link to attainability only. Nothing here proves that
the budget is strictly attainable for any data, nor that strict attainability makes the least
strength finite or attained.

## Tags

repeat measure, repeat budget, attainability, truncated family
-/

@[expose] public section

open MeasureTheory

namespace PricedGrammars

namespace Ramp

open ClassInvariantLaw Occupancy

variable {T : Type*} [MeasurableSpace T] {κ : Type*}

/-- **The repeat budget `δ` is strictly attainable in the family truncated at `J`**: some member
`Q` of the class-invariant family of `P` over `truncatedSize sz J`, drawn `m` times after the
history `F`, gives the run a reading `ℛ(N; Q)` strictly below `δ`. -/
def IsBudgetStrictlyAttainable (P : Measure T) (sz : T → ℕ) (J : ℕ∞) (R : RepeatMeasure T)
    (F : DrawFamily T κ) (m : ℕ) (δ : ℝ) : Prop :=
  ∃ Q, ClassInvariantLaw.IsMember P (truncatedSize sz J) Q ∧ R.reading F Q m < δ

/-- Unfolding strict attainability: the predicate written out. -/
theorem isBudgetStrictlyAttainable_iff {P : Measure T} {sz : T → ℕ} {J : ℕ∞}
    {R : RepeatMeasure T} {F : DrawFamily T κ} {m : ℕ} {δ : ℝ} :
    IsBudgetStrictlyAttainable P sz J R F m δ ↔
      ∃ Q, ClassInvariantLaw.IsMember P (truncatedSize sz J) Q ∧ R.reading F Q m < δ :=
  Iff.rfl

/-- **A budget strictly attainable is attainable.** -/
theorem IsBudgetStrictlyAttainable.isBudgetAttainable {P : Measure T} {sz : T → ℕ} {J : ℕ∞}
    {R : RepeatMeasure T} {F : DrawFamily T κ} {m : ℕ} {δ : ℝ}
    (h : IsBudgetStrictlyAttainable P sz J R F m δ) : IsBudgetAttainable P sz J R F m δ :=
  let ⟨Q, hQ, hr⟩ := h
  ⟨Q, hQ, hr.le⟩

end Ramp

end PricedGrammars
