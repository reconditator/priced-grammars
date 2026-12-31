/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.Skeleton.ComponentStructure

/-!
# Acyclic components and the down-closure of a rule

This module supplies the order of the strongly connected components of the dependency graph and
the acyclic components.

The order is the condensation of the dependency graph, read off a rule's down-closure. A step out
of a component strictly shrinks the closure — a rule reached from outside its own component cannot
reach back, or the two would be one component — so the closure size (`Condensation.closureSize`)
strictly falls, which makes induction over the components from the bottom up well-founded.

An **acyclic component** (`Condensation.IsAcyclicComponent`) is a singleton component whose rule
does not reference itself; every production of such a rule is an exit of its component.

## Main definitions

* `PricedGrammars.Skeleton.ReachesSet` — some rule of a set lies in the down-closure of a start.

## Main results

* `PricedGrammars.Skeleton.isExit_of_isAcyclicComponent` — every production of an
  acyclic component is an exit.
* `PricedGrammars.Skeleton.downClosure_singleton` — the down-closure of the set of one rule is the
  down-closure of the rule.
* `PricedGrammars.Skeleton.downClosure_singleton_ssubset` — a step out of a component
  strictly shrinks the down-closure; `Condensation.closureSize_pos` — the closure size is positive.
* `Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent` — a rule is acyclic below exactly when
  every rule of its down-closure has an acyclic component.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` on a finite type of rules; a component is the
  strongly connected component `Condensation.component` of a rule, and the order on components is
  read off the size of a rule's down-closure (`Condensation.closureSize`).

## Scope

The comparison of charges at two export vectors is in
`PricedGrammars.Charge.ComponentSupplied.ExportChargeOrder`. No linear labelling of the
components is defined here. Two general lemmas, on a
production with no reference occurrence, mention nothing about components
(`offspring_elim_of_forall_mult_eq_zero`, `nodeCount_node_of_forall_mult_eq_zero`).

## Implementation notes

Everything except the `Condensation` statements is declared in the
`PricedGrammars.Skeleton` namespace.

## Tags

branching process, condensation, acyclic component
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars
namespace Skeleton

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Acyclic components -/

/-- At an acyclic component no production reaches back into the component, so the
references of every production lie outside it. -/
theorem not_mem_component_of_mult_ne_zero_of_isAcyclicComponent (G : Skeleton V) {R : V}
    (hR : Condensation.IsAcyclicComponent G R) {p : G.Production R} {S : V} (h : G.mult R p S ≠ 0) :
    S ∉ Condensation.component G R := by
  rw [hR.1, Finset.mem_singleton]
  rintro rfl
  exact hR.2 ⟨p, h⟩

/-- **Every production of an acyclic component is an exit.** An exit is a production
referencing nothing inside its rule's component, and an acyclic component is referenced
by none of its own productions. -/
theorem isExit_of_isAcyclicComponent (G : Skeleton V) {R : V}
    (hR : Condensation.IsAcyclicComponent G R) (p : G.Production R) :
    Condensation.IsExit G R p := by
  rintro ⟨S, hS, hne⟩
  exact not_mem_component_of_mult_ne_zero_of_isAcyclicComponent G hR hne hS

/-! ### The condensation order of the dependency graph -/

/-- Membership in the down-closure of a single rule. -/
theorem mem_downClosure_singleton_iff (G : Skeleton V) (R S : V) :
    S ∈ downClosure G {R} ↔ S = R ∨ Condensation.ReachByStep G R S := by
  rw [mem_downClosure_iff]
  constructor
  · rintro (hS | ⟨T, hT, hTS⟩)
    · exact Or.inl (Finset.mem_singleton.mp hS)
    · exact Or.inr (Finset.mem_singleton.mp hT ▸ hTS)
  · rintro (rfl | h)
    · exact Or.inl (Finset.mem_singleton_self S)
    · exact Or.inr ⟨R, Finset.mem_singleton_self R, h⟩

/-- **The down-closure of one rule** as a set of one rule and as a rule is the same set. -/
theorem downClosure_singleton (G : Skeleton V) (R : V) :
    downClosure G {R} = Condensation.downClosure G R := by
  ext S
  rw [mem_downClosure_singleton_iff, Condensation.mem_downClosure]

/-- **A set of rules reachable from a start**: some rule of `C` lies in the reflexive down-closure
`Condensation.downClosure G s`. At the set of a cyclic component it is
`Laps.IsReachedComponent`. -/
def ReachesSet (G : Skeleton V) (s : V) (C : Finset V) : Prop :=
  ∃ R ∈ C, R ∈ Condensation.downClosure G s

/-- A rule lies in its own down-closure. -/
theorem self_mem_downClosure_singleton (G : Skeleton V) (R : V) :
    R ∈ downClosure G {R} :=
  (mem_downClosure_singleton_iff G R R).2 (Or.inl rfl)

/-- **The down-closure is transitive**: everything below a rule of a closure is in
that closure. -/
theorem downClosure_singleton_subset (G : Skeleton V) {R S : V}
    (hS : S ∈ downClosure G {R}) : downClosure G {S} ⊆ downClosure G {R} := by
  intro T hT
  rcases (mem_downClosure_singleton_iff G S T).1 hT with rfl | hST
  · exact hS
  · rcases (mem_downClosure_singleton_iff G R S).1 hS with hSR | hRS
    · exact (mem_downClosure_singleton_iff G R T).2 (Or.inr (hSR ▸ hST))
    · exact (mem_downClosure_singleton_iff G R T).2 (Or.inr (hRS.trans hST))

/-- **A step out of a component strictly shrinks the down-closure.** A rule reached
from `R` but lying outside `R`'s component cannot reach `R` back, so `R` itself is in
the larger closure and not in the smaller. -/
theorem downClosure_singleton_ssubset (G : Skeleton V) {R T : V}
    (hT : T ∉ Condensation.component G R) (h : Condensation.ReachByStep G R T) :
    downClosure G {T} ⊂ downClosure G {R} := by
  refine ⟨downClosure_singleton_subset G ((mem_downClosure_singleton_iff G R T).2 (Or.inr h)),
    fun hcon => hT ?_⟩
  have hR : R ∈ downClosure G {T} := hcon (self_mem_downClosure_singleton G R)
  rcases (mem_downClosure_singleton_iff G T R).1 hR with hRT | hTR
  · rw [← hRT]
    exact Condensation.mem_component_self G R
  · exact (Condensation.mem_component_iff G R T).2 (Or.inr ⟨h, hTR⟩)

/-- The closure size of a rule is positive: the rule is in its own down-closure. -/
theorem _root_.PricedGrammars.Condensation.closureSize_pos (G : Skeleton V) (R : V) :
    0 < Condensation.closureSize G R :=
  Finset.card_pos.2 ⟨R, (Condensation.mem_downClosure G R R).2 (Or.inl rfl)⟩

/-! ### A production that makes no children -/

omit [DecidableEq V] in
/-- A production making no children has no reference: its references form an empty type. -/
theorem offspring_elim_of_forall_mult_eq_zero (G : Skeleton V) {R : V} {p : G.Production R}
    (hmult : ∀ S : V, G.mult R p S = 0) (c : Σ S : V, Fin (G.mult R p S)) : False :=
  absurd (Nat.lt_of_le_of_lt (Nat.zero_le c.2.1) c.2.isLt)
    (by rw [hmult c.1]; exact Nat.not_lt_zero 0)

omit [DecidableEq V] in
/-- A derivation taking a childless production expands exactly one node. -/
theorem nodeCount_node_of_forall_mult_eq_zero (G : Skeleton V) {R : V}
    (p : G.Production R) (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S)
    (hmult : ∀ S : V, G.mult R p S = 0) :
    nodeCount (Skeleton.Derivation.node p ch) = 1 := by
  rw [nodeCount_node,
    Finset.sum_eq_zero fun c _ => (offspring_elim_of_forall_mult_eq_zero G hmult c).elim, add_zero]

end Skeleton

open PricedGrammars.Condensation in
open PricedGrammars.DerivationLaw in
/-- **A rule is acyclic below exactly when every rule of its down-closure has an acyclic
component**, with the down-closure read as the one of the singleton on the rule. The two
down-closures have the same members. -/
theorem Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent {V : Type*} [Fintype V]
    [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (R : V) :
    PricedGrammars.Condensation.IsAcyclicBelow G R ↔ ∀ T ∈
    PricedGrammars.Skeleton.downClosure G {R},
    PricedGrammars.Condensation.IsAcyclicComponent G T := by
  constructor
  · intro h T hT
    exact h T ((mem_downClosure G R T).2
      ((Skeleton.mem_downClosure_singleton_iff G R T).1 hT))
  · intro h T hT
    exact h T ((Skeleton.mem_downClosure_singleton_iff G R T).2
      ((mem_downClosure G R T).1 hT))

/-- **All-exit rules are exactly the rules of acyclic components**, on every skeleton. A rule of an
acyclic component references nothing in its component; a rule of a cyclic component has a stay,
since either it references itself or the first step of a path to another member of its component
references the component. -/
theorem Condensation.isAllExit_iff_isAcyclicComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (R : V) :
    PricedGrammars.Condensation.IsAllExit G R ↔
    PricedGrammars.Condensation.IsAcyclicComponent G R := by
  refine ⟨fun h => ?_, fun h p => Skeleton.isExit_of_isAcyclicComponent G h p⟩
  by_contra hR
  by_cases hself : Refs G R R
  · obtain ⟨p, hp⟩ := hself
    exact h p ⟨R, mem_component_self G R, hp⟩
  · obtain ⟨S, hS, hSR⟩ : ∃ S ∈ component G R, S ≠ R := by
      by_contra hcon
      push Not at hcon
      exact hR ⟨Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self G R, hcon⟩, hself⟩
    obtain ⟨hRS, hSR'⟩ := ((mem_component_iff G R S).1 hS).resolve_left hSR
    obtain ⟨T, ⟨p, hp⟩, hTS⟩ := Relation.TransGen.head'_iff.1 hRS
    exact h p ⟨T, (mem_component_iff G R T).2
      (Or.inr ⟨Relation.TransGen.single ⟨p, hp⟩, Relation.TransGen.trans_right hTS hSR'⟩), hp⟩

end PricedGrammars
