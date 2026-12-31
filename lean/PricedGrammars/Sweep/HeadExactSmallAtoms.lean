/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.HeavyHeadMeasure
import PricedGrammars.Sweep.StageReadingBounds

/-!
# A candidate of small point masses keeps the head-exact reading under its budget

A run draws in stages; its head-exact total at a finite head `H` counts the expected repeats of
every derivation of `H` and the expected coinciding pairs of every other derivation. One more
stage of `m` draws from a law `Q` adds no more to the head-exact total than to the expected
coinciding pairs (the comparison of `PricedGrammars.Sweep.HeavyHeadMeasure`). Through the
union ceiling of the collision measure, a candidate law all of whose point masses are at most `ε`
then adds at most `m ε (N_F + m − 1)` to the head-exact total, `N_F` the draws of the history. So
when the history meets the budget `δ N_F` at a head `H₀`, every head containing `H₀` reads the
extended run at most `δ` as soon as `ε (N_F + m − 1) ≤ δ`.

## Main results

* `Ramp.headExactReading_le_of_measure_singleton_le` — over a history of probability laws
  meeting `headExactTotal H₀ ≤ δ N_F`, a probability law `Q` with every point mass at most `ε`,
  `ε (N_F + m − 1) ≤ δ` and `m ≥ 1`, the head-exact reading of the extended run at every head
  containing `H₀` is at most `δ`.

## Modeling decisions

* **The comparison is per derivation.** The head-exact total is the expected coinciding pairs with
  the terms of the head replaced by the expected repeats (`Ramp.headExactTotal`). The
  increments are compared derivation by derivation, so only the finitely many terms of the head
  are touched and no summability is needed for the comparison itself. The comparison,
  `Ramp.repeatMass_cons_sub_le` and `Ramp.headExactTotal_cons_le`, is in
  `PricedGrammars.Sweep.HeavyHeadMeasure`.
* **The atom bound is a hypothesis.** The bound `ε` on the point masses of the candidate is an
  input, in `ℝ` (`(Q {τ}).toReal ≤ ε`), as in
  `RepeatMeasure.stagePart_le_of_measure_singleton_le`; nothing here says which laws
  have small point masses.
* **Any head containing `H₀`.** The history's budget is read at `H₀`; a larger head lowers the
  history's total (`Ramp.headExactTotal_antitone`), so the conclusion holds at `H₀`
  united with any further set, a heavy head of the candidate among them.

## Scope

The bound is one-sided and uses only the union ceiling of the collision measure: it is not sharp,
and it says nothing when the candidate has a point mass above `δ / (N_F + m − 1)`. The candidate
and the history are probability laws; the comparison it reads
(`Ramp.headExactTotal_cons_le`) needs only masses at most one. No law of a grammar
appears here: whether a family of laws has point masses tending to zero is not addressed.

## Tags

head-exact reading, heavy head, expected repeats, coinciding pairs, atom bound, budget
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Ramp

open Occupancy

variable {T : Type*} [MeasurableSpace T]

variable [MeasurableSingletonClass T] [Countable T] {κ : Type*} {F : DrawFamily T κ}

/-- **A candidate of small point masses keeps the head-exact reading under its budget**: over a
history of probability laws whose head-exact total at `H₀` is at most `δ N_F`, `N_F` the draws of
the history, a probability law `Q` whose point masses are at most `ε`, with `ε (N_F + m − 1) ≤ δ`
and `m ≥ 1`, gives the run extended by `m` draws from `Q` a head-exact reading at most `δ` at every
head containing `H₀`. -/
theorem headExactReading_le_of_measure_singleton_le
    (hF : ∀ k ∈ F.stages, IsProbabilityMeasure (F.law k)) {H₀ H : Finset T} (hH : H₀ ⊆ H)
    (Q : Measure T) [IsProbabilityMeasure Q] {m : ℕ} (hm : 0 < m) {ε δ : ℝ}
    (hQ : ∀ τ, (Q {τ}).toReal ≤ ε) (hε : ε * (F.drawCount + ((m - 1 : ℕ) : ℝ)) ≤ δ)
    (hhist : headExactTotal H₀ F.lawProfile ≤ δ * F.drawCount) :
    headExactReading H F Q m ≤ δ := by
  have hlp := isLawProfile_lawProfile hF
  have hcons := headExactTotal_cons_le H hlp.isMassProfile (fun τ => prob_le_one (μ := Q)) m
  rw [profileCollisions_cons hlp Q m] at hcons
  have hst : stagePartOf collisionGradient F.lawProfile m Q ≤
      ε * (F.drawCount + ((m - 1 : ℕ) : ℝ)) :=
    (collisionMeasure : RepeatMeasure T).stagePart_le_of_measure_singleton_le hF m Q hQ
  have hanti := headExactTotal_antitone hlp hH
  have hN : (0 : ℝ) < (F.extend Q m).drawCount := by
    rw [DrawFamily.drawCount_extend]
    positivity
  unfold headExactReading
  rw [div_le_iff₀ hN, DrawFamily.lawProfile_extend, DrawFamily.drawCount_extend]
  push_cast
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hst hm0, mul_le_mul_of_nonneg_left hε hm0]

end Ramp

end PricedGrammars
