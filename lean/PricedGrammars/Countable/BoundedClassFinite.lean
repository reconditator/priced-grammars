/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BoundedBlocks

/-!
# Bounded blocks and bounded references on a finite skeleton

A skeleton with bounded blocks and boundedly many references per production need not be finite: a
rule may have infinitely many productions. Where every rule has finitely many and every rule is
reached from the start, the two conditions together hold exactly on the skeletons with finitely many
rules.

## Main results

* `CountableSkeleton.finite_iff_exists_hasBoundedBlocks_and_hasBoundedRefs` — the class is the
  finite skeletons.

## Modeling decisions

* Bounded blocks are `CountableSkeleton.HasBoundedBlocks` at some rule set and depth; boundedly many
  references per production is `CountableSkeleton.HasBoundedRefs`.

## Scope

* Finitely many productions at every rule and reach from one rule are assumed.

## Tags

bounded blocks, bounded references, finite skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- On finitely many rules with finitely many productions each, the number of references of a
production is bounded. -/
theorem hasBoundedRefs_of_finite [Finite V] (hrow : G.HasFiniteProductions) :
    G.HasBoundedRefs := by
  have hf : ∀ R, Finite (G.Production R) := hrow
  have hb : (Set.range fun x : Σ R, G.Production R => G.refCount x.2).Finite := Set.finite_range _
  obtain ⟨bd, hbd⟩ := hb.bddAbove
  exact ⟨bd, fun R p => hbd ⟨⟨R, p⟩, rfl⟩⟩

/-- **The two conditions at finitely many productions per rule**: where every rule has finitely many
productions and is reached from the start, the two conditions hold together exactly when the rules
are finitely many. -/
theorem finite_iff_exists_hasBoundedBlocks_and_hasBoundedRefs (hrow : G.HasFiniteProductions)
    {s : V} (hs : ∀ R, G.Reach s R) :
    Finite V ↔ (∃ V₀ n₀, G.HasBoundedBlocks V₀ n₀) ∧ G.HasBoundedRefs :=
  ⟨fun h => ⟨(finite_iff_exists_hasBoundedBlocks hrow hs).1 h, hasBoundedRefs_of_finite hrow⟩,
    fun h => (finite_iff_exists_hasBoundedBlocks hrow hs).2 h.1⟩

end CountableSkeleton

end PricedGrammars
