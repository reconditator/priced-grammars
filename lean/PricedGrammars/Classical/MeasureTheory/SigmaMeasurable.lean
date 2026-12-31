/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurability on a sigma type

A sigma type `Σ a, β a` of measurable spaces carries the σ-algebra that makes every fibre
inclusion `Sigma.mk a` measurable and is the largest such. This module records the two facts
that follow: the fibre inclusions are measurable, and a function on the sigma type is measurable
when its restriction to every fibre is.

## Main results

* `measurable_sigmaMk` — the inclusion `Sigma.mk a : β a → Σ a, β a` is measurable.
* `measurable_sigma` — `f : Σ a, β a → γ` is measurable when every `f ∘ Sigma.mk a` is.

## Modeling decisions

* The σ-algebra on the sigma type is Mathlib's instance (an infimum over the fibres of the
  pulled-back σ-algebras); no countability of the index type is assumed.

## Scope

* Only these two facts; no product, disintegration or measure on the sigma type is treated.

## Tags

sigma type, measurable function, fibre
-/

@[expose] public section

/-- The inclusion of a fibre into a sigma type is measurable. -/
theorem measurable_sigmaMk {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)] (a : α) :
    Measurable (Sigma.mk a : β a → Sigma β) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs a

/-- A function on a sigma type is measurable when it is measurable on every fibre. -/
theorem measurable_sigma {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)] {γ : Type*}
    [MeasurableSpace γ] {f : Sigma β → γ} (hf : ∀ a, Measurable (f ∘ Sigma.mk a)) :
    Measurable f :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.2 fun a => hf a hs

end
