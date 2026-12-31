/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
import PricedGrammars.Classical.Probability.KarlinOccupancy

/-!
# Freezing the factor of a size-family law from a level on

Fix a probability base `P`, a size map `sz`, and a strictly positive factor
`f` on the sizes with finite normaliser; the law `factorLaw P sz f` gives each outcome the mass
`f(sz τ)·P(τ)`, normalised. **Freezing** the factor from a level `J` on — keeping `f n` below `J`
and the single value `f K` from `J` on — gives a member of the size family truncated at `J`
(factors constant from the size `J` on).

## Main results

* `RepeatPenalty.isMember_freeze` — the frozen factor is strictly positive, constant from `J` on,
  and has finite normaliser, so its law is a member of the family truncated at `J`.

## Modeling decisions

* **The frozen factor** is `n ↦ f n` below `J` and `f K` from `J` on, for an arbitrary `K`; every
  level `J : ℕ` (including `0`) is allowed.
* **Laws named, not built.** The frozen law is named by its factor; a generator draws a law of a
  class factor from the draw law of the node counter's conditional rows
  (`Skeleton.stage_drawLaw_theory`), never from an edited probability.

## Scope

Membership only. Nothing here compares the frozen law with the projection it is frozen from: no
bound on the factor's movement, no truncation gap, no Pythagorean or Pinsker comparison of the
truncated and untruncated projections, no certificate of the tail, and nothing on derivations or
along the stages of a run.

## Tags

truncation, size family, frozen factor, membership
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RepeatPenalty

open ClassInvariantLaw

open ProbabilityTheory.Occupancy (tsum_measure_singleton)

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] {κ : Type*}

/-! ### Freezing the factor from a level on -/

/-- **Freezing a factor from `J` on gives a member of the family truncated at `J`**: the law with
factor `f n` at the sizes `n` below `J` and `f K` from `J` on is a member of it, for any size `K`.
Here the base is a probability law and `f` is a strictly positive factor on the sizes with finite
normaliser. -/
theorem isMember_freeze (P : Measure T) [IsProbabilityMeasure P] (sz : T → ℕ) {f : ℕ → ℝ≥0}
    (hf : ∀ n, 0 < f n) (hZ : ClassInvariantLaw.classNormalizer P sz f ≠ ⊤) (J K : ℕ) :
    ClassInvariantLaw.IsMember P (truncatedSize sz J) (ClassInvariantLaw.factorLaw P sz fun n => if
        n < J then f n else f K) := by
  refine (isMember_truncatedSize_iff P sz J _).2 ⟨_, fun n => ?_, fun n hn => ?_, ?_, rfl⟩
  · split_ifs <;> exact hf _
  · rw [if_neg (not_lt.2 hn), if_neg (lt_irrefl J)]
  · refine ne_top_of_le_ne_top (b := ClassInvariantLaw.classNormalizer P sz f + f K)
      (ENNReal.add_ne_top.2 ⟨hZ, ENNReal.coe_ne_top⟩) ?_
    have hP1 : ∑' τ, P {τ} = 1 := ProbabilityTheory.Occupancy.tsum_measure_singleton P
    calc ClassInvariantLaw.classNormalizer P sz (fun n => if n < J then f n else f K)
        ≤ ∑' τ, ((f (sz τ) : ℝ≥0∞) * P {τ} + (f K : ℝ≥0∞) * P {τ}) := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          rw [← add_mul]
          gcongr
          rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
          dsimp only
          split_ifs
          · exact le_self_add
          · exact le_add_self
      _ = ClassInvariantLaw.classNormalizer P sz f + f K := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, hP1, mul_one,
              ClassInvariantLaw.classNormalizer]

end RepeatPenalty

end PricedGrammars
