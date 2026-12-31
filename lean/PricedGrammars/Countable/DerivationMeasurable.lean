/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import PricedGrammars.Countable.Derivations

/-!
# The discrete σ-algebra on the finished derivations of a countable skeleton

The finished derivations from a rule of a countable skeleton form a countable type
(`CountableSkeleton.Derivation.instCountable`). They carry the discrete σ-algebra: every set of
derivations is measurable, so every statistic of a derivation is a random variable and
independent draws of derivations are random variables into this type. On a countable type this is
the only σ-algebra in which points are measurable, so a statement made under any measurable
structure with measurable points is a statement under this one.

## Main definitions

* `CountableSkeleton.Derivation.instMeasurableSpace` — the discrete σ-algebra `⊤`.
* `CountableSkeleton.Derivation.instDiscreteMeasurableSpace` — every set is measurable.

## Main results

* `CountableSkeleton.Derivation.measurableSet` — every set of derivations is measurable.
* `CountableSkeleton.Derivation.measurableSingletonClass` — points are measurable.
* `CountableSkeleton.Derivation.eq_instMeasurableSpace` — any σ-algebra on the derivations in
  which points are measurable is the discrete one.

## Modeling decisions

* Nothing coarser is wanted: the type is countable, and every statistic of a derivation should be
  measurable. This mirrors the discrete σ-algebra on the derivations of a finite skeleton.

## Scope

* Only the finished derivations; the infinite derivations of the tree law live on the production
  arrays, with their own product σ-algebra.

## Tags

countable skeleton, derivation, discrete σ-algebra, measurable singletons
-/

@[expose] public section

namespace PricedGrammars

namespace CountableSkeleton

namespace Derivation

variable {V : Type*} {G : CountableSkeleton V}

/-- **The discrete σ-algebra on the finished derivations** from a rule: every set of derivations
is measurable. -/
instance instMeasurableSpace (R : V) : MeasurableSpace (G.Derivation R) := ⊤

/-- Under the discrete σ-algebra every set of finished derivations is measurable. -/
instance instDiscreteMeasurableSpace (R : V) : DiscreteMeasurableSpace (G.Derivation R) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Every set of finished derivations is measurable. -/
theorem measurableSet {R : V} (A : Set (G.Derivation R)) : MeasurableSet A :=
  MeasurableSet.of_discrete

/-- **Points are measurable** in the discrete σ-algebra on the finished derivations. -/
theorem measurableSingletonClass (R : V) : MeasurableSingletonClass (G.Derivation R) :=
  inferInstance

/-- **The discrete σ-algebra is the only one with measurable points**: any σ-algebra on the
finished derivations from a rule in which points are measurable is the discrete one, so a
statement made under such a structure holds under this one. -/
theorem eq_instMeasurableSpace {R : V} (m : MeasurableSpace (G.Derivation R))
    (hm : @MeasurableSingletonClass _ m) : m = instMeasurableSpace R := by
  ext A
  constructor
  · exact fun _ => MeasurableSpace.measurableSet_top
  · intro _
    let := m
    exact (Set.to_countable A).measurableSet

end Derivation

end CountableSkeleton

end PricedGrammars
