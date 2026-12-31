/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# A function chosen among countably many by a measurable label

Let `e` be a map into a countable type whose fibres are measurable, and `H i` a measurable function
for every label `i`. The function `b ↦ H (e b) b`, which reads at `b` the function its own label
names, is measurable.

## Main results

* `measurable_apply_of_measurableSet_fiber` — the function chosen by the label is measurable.

## Modeling decisions

* The measurability of the label is stated on its fibres, so the label type carries no σ-algebra.

## Scope

* The label type is countable. No measure is involved.

## Tags

measurable function, countable partition, fibre
-/

@[expose] public section

/-- **A function chosen by a label with countably many values is measurable**: when the sets
`{b | e b = i}` are measurable and every `H i` is, so is `b ↦ H (e b) b`. -/
theorem measurable_apply_of_measurableSet_fiber {ι β γ : Type*} [Countable ι] [MeasurableSpace β]
    [MeasurableSpace γ] {e : β → ι} (he : ∀ i, MeasurableSet {b | e b = i}) {H : ι → β → γ}
    (hH : ∀ i, Measurable (H i)) : Measurable fun b => H (e b) b := by
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have h : Measurable fun x : ι × β => H x.1 x.2 := measurable_from_prod_countable_right hH
  exact h.comp ((measurable_to_countable' fun i => he i).prodMk measurable_id)

end
