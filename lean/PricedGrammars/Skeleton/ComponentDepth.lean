/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Skeleton.ComponentStructure

/-!
# The order of the cyclic components and their depth

The cyclic components of a grammar are ordered by reachability: a component lies strictly below
another when some rule of the first is strictly below some rule of the second (reachable from it and
outside its component). This file names that relation, the depth of a component (the number of
cyclic components transitively below it) and the orders that list every component after every
component below it; it proves that the relation is a strict order, that the depth strictly decreases
going down, and that such an order exists.

## Main definitions

* `Skeleton.CycBelow G D C` — the cyclic component `D` lies strictly below the cyclic
  component `C`.
* `Skeleton.IsAdmissibleOrder G l` — `l` lists every cyclic component exactly once, each after
  every component strictly below it.
* `Skeleton.cycDepth G C` — the number of cyclic components transitively below `C`.

## Main results

* `Skeleton.componentRank_lt_of_transGen_cycBelow` — going down, the component rank of
  every member strictly decreases; `Skeleton.not_transGen_cycBelow_self` — no component lies
  below itself.
* `Skeleton.cycDepth_lt_of_cycBelow` — the depth strictly decreases going down.
* `Skeleton.exists_isAdmissibleOrder` — an admissible order exists: the components sorted by
  depth.

## Modeling decisions

* The components are the index type `Skeleton.CycComponent G`, and the order is read on rules
  through `Condensation.StrictlyBelow`, so it inherits the component structure of `Condensation`.

## Scope

Only the order of the cyclic components and their depth; nothing is priced here.
-/

@[expose] public section

open scoped Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- A cyclic component `D` lies **strictly below** a cyclic component `C` when some rule of `D` is
strictly below some rule of `C` (reachable from it and outside its component). -/
def CycBelow (G : Skeleton V) (D C : G.CycComponent) : Prop :=
  ∃ R ∈ C.1, ∃ S ∈ D.1, Condensation.StrictlyBelow G S R

/-- A list `l` of cyclic components is an **admissible order** when it lists every cyclic component
exactly once and every component of the list comes after every component strictly below it. -/
def IsAdmissibleOrder (G : Skeleton V) (l : List G.CycComponent) : Prop :=
  l.Nodup ∧ (∀ C, C ∈ l) ∧ l.Pairwise fun C D => ¬ G.CycBelow D C

/-! ### Depth of a cyclic component -/

/-- Going strictly down along the transitive closure of the below-relation of cyclic components,
the component rank of every member strictly decreases. -/
theorem componentRank_lt_of_transGen_cycBelow {D C : G.CycComponent}
    (h : Relation.TransGen G.CycBelow D C) :
    ∀ R ∈ C.1, ∀ S ∈ D.1, Condensation.componentRank G S < Condensation.componentRank G R := by
  have one : ∀ {D C : G.CycComponent}, G.CycBelow D C →
      ∀ R ∈ C.1, ∀ S ∈ D.1,
        Condensation.componentRank G S < Condensation.componentRank G R := by
    intro D C hDC R hR S hS
    obtain ⟨R', hR', S', hS', hb⟩ := hDC
    have hlt := Condensation.componentRank_lt_of_strictlyBelow G hb
    have hS'' : S ∈ Condensation.component G S' := by
      rw [CensusShape.component_eq_of_mem_cycComponents D.2 hS']; exact hS
    have hR'' : R ∈ Condensation.component G R' := by
      rw [CensusShape.component_eq_of_mem_cycComponents C.2 hR']; exact hR
    rw [Condensation.componentRank_eq_of_mem_component G hS'',
      Condensation.componentRank_eq_of_mem_component G hR'']
    exact hlt
  induction h with
  | single hb => exact one hb
  | @tail E _ _ hEC ih =>
    intro R hR S hS
    obtain ⟨T, hT⟩ := PoweredComponent.nonempty_of_mem_cycComponents E.2
    exact (ih T hT S hS).trans (one hEC R hR T hT)

/-- No cyclic component lies transitively below itself. -/
theorem not_transGen_cycBelow_self (C : G.CycComponent) : ¬ Relation.TransGen G.CycBelow C C := by
  intro h
  obtain ⟨R, hR⟩ := PoweredComponent.nonempty_of_mem_cycComponents C.2
  exact lt_irrefl _ (componentRank_lt_of_transGen_cycBelow h R hR R hR)

open Classical in
/-- **The depth of a cyclic component**: the number of cyclic components transitively below it. -/
noncomputable def cycDepth (G : Skeleton V) (C : G.CycComponent) : ℕ :=
  (Finset.univ.filter fun D => Relation.TransGen G.CycBelow D C).card

/-- The depth strictly decreases going strictly below. -/
theorem cycDepth_lt_of_cycBelow {D C : G.CycComponent} (h : G.CycBelow D C) :
    G.cycDepth D < G.cycDepth C := by
  classical
  unfold cycDepth
  refine Finset.card_lt_card ⟨fun E hE => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE ⊢
    exact hE.tail h
  · have hD : D ∈ Finset.univ.filter fun E => Relation.TransGen G.CycBelow E C := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.TransGen.single h
    have := hsub hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact not_transGen_cycBelow_self D this

/-! ### An admissible order exists -/

/-- **An admissible order of the cyclic components exists**: the cyclic components sorted by
depth. -/
theorem exists_isAdmissibleOrder (G : Skeleton V) : ∃ l, G.IsAdmissibleOrder l := by
  classical
  set le : G.CycComponent → G.CycComponent → Bool := fun C D => decide (G.cycDepth C ≤ G.cycDepth D)
  set l := (Finset.univ : Finset G.CycComponent).toList.mergeSort le
  have hperm : l.Perm (Finset.univ : Finset G.CycComponent).toList := List.mergeSort_perm _ _
  have hsort : l.Pairwise fun C D => le C D = true :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by
        simp only [le, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) _
  refine ⟨l, hperm.nodup_iff.2 (Finset.nodup_toList _), fun C => hperm.mem_iff.2
    (Finset.mem_toList.2 (Finset.mem_univ C)), hsort.imp fun {C D} h hDC => ?_⟩
  simp only [le, decide_eq_true_eq] at h
  exact absurd h (not_le.2 (cycDepth_lt_of_cycBelow hDC))

end Skeleton

end PricedGrammars
