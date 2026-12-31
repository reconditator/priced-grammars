/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargedDerivationClosedForm
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The acyclic shape of a reference component

A rule's component `component G R` is its strongly connected component in the dependency graph
`Refs G` of the skeleton. This module reads the acyclic shape of a component in two equivalent
forms and shows it is a property of the component.

Everything here is structural: no production law, no solved charges and no charge enter, only the
multiplicities `G.mult` of a skeleton over a finite rule type with decidable equality.

## The shapes

A component is *acyclic* when it has no internal reference — `Condensation.IsAcyclicComponent`,
characterised here as "no cycle at the rule" (`isAcyclicComponent_iff_not_reach_self`) and as "every
production of the rule is an exit" (`isAcyclicComponent_iff_not_isOnCycle`, where
`Condensation.IsOnCycle` marks a rule with a stay). The linear shape is
`Condensation.IsLinearComponent`: not acyclic, and every production of every rule of the component
has stay multiplicity `Condensation.stayMult` at most `1`.

## Main results

* `Condensation.isAcyclicComponent_iff_not_reach_self`,
  `Condensation.isAcyclicComponent_iff_not_isOnCycle` — the acyclic shape in two readings.
* `Condensation.isAcyclicComponent_congr_of_mem_component` — acyclicity depends on the component,
  not on the rule chosen in it.

## Modeling decisions

*Components are indexed by a rule.* This module uses no separate type of components: a component is
the finset `component G R` of a rule, and the predicates follow suit, as
`Condensation.IsAcyclicComponent` does. `isAcyclicComponent_congr_of_mem_component` makes acyclicity
a statement about the component: it is invariant under replacing the rule by another member of its
component.

*"Cyclic" is the negation of acyclic.* No separate predicate is introduced for it.

## Scope

No trichotomy of components is proved here. The condensation's own acyclicity is not restated; it is
the strict drop of `Condensation.closureSize` across a reference edge leaving a component
(`Condensation.closureSize_lt_of_strictlyBelow`), and this module uses none of it. Nothing here is
about derivations.

## Tags

dependency graph, strongly connected component, exit, acyclic component
-/

@[expose] public section

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The acyclic shape -/

/-- **A component is acyclic exactly when its rule lies on no cycle.** -/
theorem isAcyclicComponent_iff_not_reach_self (G : Skeleton V) (R : V) :
    IsAcyclicComponent G R ↔ ¬ ReachByStep G R R := by
  constructor
  · intro hA hreach
    obtain ⟨p, hp⟩ := isOnCycle_of_reach_self G hreach
    exact Skeleton.isExit_of_isAcyclicComponent G hA p hp
  · intro h
    by_contra hA
    exact h (reach_self_of_not_isAcyclicComponent G hA)

/-- **A component is acyclic exactly when every production of its rule is an exit.** -/
theorem isAcyclicComponent_iff_not_isOnCycle (G : Skeleton V) (R : V) :
    IsAcyclicComponent G R ↔ ¬ IsOnCycle G R := by
  constructor
  · intro hA
    rw [not_isOnCycle_iff]
    exact Skeleton.isExit_of_isAcyclicComponent G hA
  · intro h
    by_contra hA
    exact h (isOnCycle_of_reach_self G (reach_self_of_not_isAcyclicComponent G hA))

/-- **Acyclicity is a property of the component**, not of the rule read in it. -/
theorem isAcyclicComponent_congr_of_mem_component (G : Skeleton V) {R S : V} (hS : S ∈
    component G
    R) :
    IsAcyclicComponent G S ↔ IsAcyclicComponent G R := by
  rw [isAcyclicComponent_iff_not_reach_self, isAcyclicComponent_iff_not_reach_self, not_iff_not]
  rcases (mem_component_iff G R S).mp hS with rfl | ⟨hRS, hSR⟩
  · exact Iff.rfl
  · exact ⟨fun h => hRS.trans (h.trans hSR), fun h => hSR.trans (h.trans hRS)⟩

end Condensation
end PricedGrammars
