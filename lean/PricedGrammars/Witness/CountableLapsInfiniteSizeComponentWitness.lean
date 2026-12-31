/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableLapsInfiniteSizeWitness

/-!
# The one component of the Laps witness

The skeleton on which the forced law of Laps has infinite expected size is one infinite component,
and every production has at most one reference. So the component is linear, and a tree is a single
line.

## Main results

* `CountableSkeleton.LapsInfiniteSizeWitness.component_eq_univ_and_refCount_le_one` — one component,
  infinitely many rules, at most one reference per production.

## Modeling decisions

* The skeleton is that of `PricedGrammars.Witness.CountableLapsInfiniteSizeWitness`.

## Scope

* One skeleton; no law is read.

## Tags

witness, component, linear, Laps
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LapsInfiniteSizeWitness

open Rule

/-- **One infinite linear component**: every rule reaches every rule, the rules are infinitely many,
and every production has at most one reference. -/
theorem component_eq_univ_and_refCount_le_one :
    (∀ R, skeleton.component R = Set.univ) ∧ Infinite Rule ∧
      ∀ (R : Rule) (p : skeleton.Production R), skeleton.refCount p ≤ 1 := by
  refine ⟨fun R => Set.eq_univ_of_forall (mem_component R),
    Infinite.of_injective Rule.walk fun a b h => by injection h, fun R p => ?_⟩
  cases R with
  | hub => cases p <;> simp [refCount, mult]
  | walk d => cases p <;> simp [refCount, mult]
  | gate d => cases p <;> simp [refCount, mult]
  | ladder d i =>
    change (mult (ladder d i) p).degree ≤ 1
    by_cases h : i.1 + 1 < 2 ^ d <;> simp [mult, h]

end LapsInfiniteSizeWitness

end CountableSkeleton

end PricedGrammars
