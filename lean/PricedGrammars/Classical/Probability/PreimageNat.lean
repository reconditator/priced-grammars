/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Level sets of a natural-valued map under a finite measure

The mass a finite measure gives the level sets `sz⁻¹ {n}` of a map to `ℕ` tends to zero as
`n → ∞`.

## Main results

* `MeasureTheory.tendsto_measure_preimage_nat`.

## Modeling decisions

* The space is countable with measurable singletons, so every level set is measurable and the
  level sets partition the space into countably many pieces of finite total mass.

## Scope

* No rate of decay is given.

## Tags

finite measure, level sets, tail
-/

@[expose] public section

namespace MeasureTheory

open MeasureTheory Filter Topology in
open scoped ENNReal NNReal in
/-- The mass a finite measure gives the level sets of a map to `ℕ` tends to zero. -/
theorem tendsto_measure_preimage_nat {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    [Countable T] (μ : MeasureTheory.Measure T) [MeasureTheory.IsFiniteMeasure μ] (sz : T → ℕ) :
    Filter.Tendsto (fun n ↦ (μ : Set T → ENNReal) (sz ⁻¹' {n})) Filter.atTop (nhds (0 : ENNReal)) :=
    by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
  rw [← measure_iUnion (fun i j hij => (Set.disjoint_singleton.2 hij).preimage sz)
    fun _ => MeasurableSet.of_discrete]
  exact measure_ne_top μ _

end MeasureTheory
