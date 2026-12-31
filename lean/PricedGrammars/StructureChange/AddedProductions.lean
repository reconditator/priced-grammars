/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarSkeleton
public import PricedGrammars.Skeleton.ReferenceComponents
public import PricedGrammars.StructureChange.BlockLift

/-!
# Adding productions to a skeleton

A skeleton `G'` is `G` with productions added when every rule's productions in `G` embed into its
productions in `G'` by a map `ι` preserving every multiplicity. This file records what such an
addition preserves: productivity, reachability from a start rule, and — when every added production
references only rules already reachable from its own rule — the component of every rule.

## Main results

* `Skeleton.addProductions_monotone` — the three facts together: productive
  rules stay productive, rules reachable from a start rule stay reachable, and every component is
  unchanged when each added production references only rules already reachable from its own
  rule.
* `BlockLift.liftGraph_isPreconditioned_productive` — a productive skeleton preconditioned at `s`
  lifts at any block set to a skeleton with the same two properties at the same start rule.

## Modeling decisions

* **"Adding productions" is an embedding of productions preserving multiplicities.** The maps are
  unbundled (`ι R : G.Production R ↪ G'.Production R` and a multiplicity equation).
* **An added production is a production of `G'` outside the range of `ι`.** Its references are
  compared with reachability in the ORIGINAL skeleton `G`.

## Scope

Structural facts about the dependency graph and the productive set of a skeleton under the addition
of productions. Nothing about charges, shares or the operator is read. The condition for the
components to be unchanged is a sufficient one; whether it is necessary, and what an addition does
to the shape of a component (linear or branching), is not treated here.
-/

@[expose] public section

namespace PricedGrammars

variable {V : Type*} [Fintype V]

namespace Skeleton

/-- **Adding productions is monotone.** If the productions of every rule of `G` embed into those
of `G'` preserving multiplicities,
then productive rules stay productive, rules reachable from a start rule stay reachable, and the
components are unchanged when every added production references only rules reachable from its rule
in `G`. -/
theorem addProductions_monotone [DecidableEq V] (G G' : Skeleton V)
    (ι : ∀ R, G.Production R ↪ G'.Production R)
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (ι R p) S = G.mult R p S)
    :
    (∀ R, G.IsProductive R → G'.IsProductive R) ∧
    (∀ s R, G.Reach s R → G'.Reach s R) ∧
    ((∀ R (p' : G'.Production R), (∀ p : G.Production R, ι R p ≠ p') →
        ∀ S, G'.mult R p' S ≠ 0 → Condensation.ReachByStep G R S) →
      ∀ R, Condensation.component G' R = Condensation.component G R) :=
  ⟨fun _ h => G.isProductive_of_addProductions G' (fun R => ι R) hmult h,
    fun _ _ h => G.reach_of_addProductions G' (fun R => ι R) hmult h,
    fun hnew => Condensation.component_addProductions_eq G G' (fun R => ι R) hmult hnew⟩

end Skeleton

open PricedGrammars.Skeleton in
/-- **The lift keeps the charge-free admissibility properties.** A skeleton,
preconditioned at `s` and productive, lifts at any block set to a skeleton with the same two
properties at the same start rule. -/
theorem BlockLift.liftGraph_isPreconditioned_productive {V : Type} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V)
    (ℬ : PricedGrammars.BlockLift.BlockSet G) {s : V}
    (hpre : G.IsPreconditioned s) (hprod : G.Productive) :
    (PricedGrammars.BlockLift.liftGraph G ℬ).IsPreconditioned s ∧
    (PricedGrammars.BlockLift.liftGraph G ℬ).Productive := by
  obtain ⟨hP, hR, -⟩ := Skeleton.addProductions_monotone G (liftGraph G ℬ)
    (fun _ => Function.Embedding.inl) (fun _ _ _ => rfl)
  exact ⟨fun R => hR s R (hpre R), fun R => hP R (hprod R)⟩

end PricedGrammars
