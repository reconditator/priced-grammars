/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.CoreRuleSet
import PricedGrammars.Countable.ComponentPricedIn
import PricedGrammars.Countable.LapBlocks

/-!
# The references of a block at a component

Cut a derivation at the rules of one component. A block is then one production of the component with
its other children completed, because a child outside the component never comes back. Its references
into the component are those of its root production.

## Main results

* `CountableSkeleton.blockMult_component_node` — the references of a block, and that a child outside
  the component does not return.

## Modeling decisions

* The component is `CountableSkeleton.component R₀`; a block is a derivation of the region with the
  references into the component cut.

## Scope

* The component may be infinite or a single rule on no cycle. No law is read.

## Tags

block, component, references
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A block at a component has the references of its root production**: for a block with root
production `p`, the number of its references to a rule of the component is the number `p` has, and a
child of `p` outside the component reaches no rule of the component. -/
theorem blockMult_component_node {R₀ R S : V} (hR : R ∈ G.component R₀)
    (hS : S ∈ G.component R₀) (p : G.Production R)
    (ch : ∀ T, Fin ((G.killedRegion (G.component R₀)).mult R p T) →
      G.Block (G.component R₀) T) :
    G.blockMult (G.component R₀) (.node p ch) S = G.mult R p S ∧
      ∀ T ∉ G.component R₀, G.mult R p T ≠ 0 → ∀ U, G.Reach T U → U ∉ G.component R₀ := by
  have hno : ∀ T ∉ G.component R₀, G.mult R p T ≠ 0 → ∀ U, G.Reach T U → U ∉ G.component R₀ :=
    fun T hT hp => not_reach_mem_component_of_mult_ne_zero hR hp hT
  refine ⟨?_, hno⟩
  rw [blockMult_node_apply, if_pos hS, Finset.sum_eq_zero, add_zero]
  intro T hT
  refine Finset.sum_eq_zero fun i _ => ?_
  have hT' := Finsupp.mem_support_iff.mp hT
  have hTC : T ∉ G.component R₀ := fun h => hT' (by rw [killedRegion_mult_apply, if_pos h])
  have hm : G.mult R p T ≠ 0 := fun h => hT' (by rw [killedRegion_mult_apply, if_neg hTC, h])
  rw [blockMult_eq_zero_of_not_reach (R₀ := R₀) subset_rfl (ch T i)
    fun h => hno T hTC hm R₀ h (self_mem_component R₀)]
  rfl

end CountableSkeleton

end PricedGrammars
