/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.StructureChange.Duplication
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.StructureChange.BisimulationMergeTransport

/-!
# Duplicating an acyclic rule is cut-preserving

Duplicate a rule `A` (not the start) of a skeleton `G` into a finite nonempty set `F` of copies,
with any copy-aware assignment of the occurrences of `A` to copies (`featOut` in the productions
of the other rules, `featSelf` in the copies' own productions). If `A` lies on no cycle of the
dependency graph of `G`, then forgetting the copies is cut-preserving: every component of the
duplicated skeleton maps into a component of `G`, and a reference of the duplicated skeleton
stays inside the component of its rule exactly when its image does. Moreover every copy lies
on no cycle of the duplicated skeleton, so two distinct copies lie in distinct components.

## Main results

* `Skeleton.duplicationMerge_isCutPreserving_of_isAcyclicComponent` — if `A`'s component is
  acyclic, the forgetful merge of the duplication is cut-preserving.
* `Skeleton.isAcyclicComponent_duplicate_inr` — if `A`'s component is acyclic, the component of
  every copy of `A` in the duplicated skeleton is acyclic.
* `Skeleton.inr_not_mem_component_duplicate_inr` — if `A`'s component is acyclic, two distinct
  copies of `A` lie in distinct components of the duplicated skeleton.
* `Skeleton.reach_duplicate_inl_of_reach` — if `A`'s component is acyclic, two mutually
  reachable rules other than `A` stay mutually reachable, uncopied, in the duplicated skeleton.

## Modeling decisions

* **Acyclic.** "`A` is acyclic" is `Condensation.IsAcyclicComponent G A`: the component of `A` is
  the singleton on `A` and `A` does not reference itself. It is equivalent to `A` lying on no
  cycle (`Condensation.isAcyclicComponent_iff_not_isOnCycle`) and to `A` not reaching itself
  (`Condensation.isAcyclicComponent_iff_not_reach_self`).
* **Any duplication.** The copy set, the occurrence assignment (a split or copy-aware) and the
  skeleton are arbitrary: no productivity, reachability or charge hypothesis is used, so the
  results hold in particular on every admissible grammar.
* **The raw duplicate.** Copies that no production references are kept; the statements cover
  them.

## Scope

The cut-preservation is claimed only for a duplicated rule whose component is acyclic; for a rule
on a cycle a split may fail to be cut-preserving
(`Skeleton.ParentSplitWitness.split_not_isCutPreserving`). Nothing here is about the pricing of
the duplicated skeleton.

## Tags

duplication, cut-preserving, acyclic, component, copies
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening SplitGrammar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Mutual reachability avoiding an acyclic rule lifts to the duplication.** If `A`'s component is
acyclic and two rules `X`, `Y` other than `A` reach each other in `G`, then the uncopied `X` reaches
the uncopied `Y` in the duplicated skeleton: every rule on a path from `X` to `Y` lies on a cycle,
hence is not `A`. -/
theorem reach_duplicate_inl_of_reach (G : Skeleton V) (A : V) (F : Type*) [Fintype F]
    [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hA : Condensation.IsAcyclicComponent G A) {X Y : V}
    (hXY : Condensation.ReachByStep G X Y) (hYX : Condensation.ReachByStep G Y X) (hX : X ≠ A)
    (hY : Y ≠ A) :
    Condensation.ReachByStep (G.duplicate A F featOut featSelf) (Sum.inl ⟨X, hX⟩)
      (Sum.inl ⟨Y, hY⟩) := by
  have hAr := (Condensation.isAcyclicComponent_iff_not_reach_self G A).mp hA
  have edge : ∀ {U W : V} (hU : U ≠ A) (hW : W ≠ A), Condensation.Refs G U W →
      Condensation.Refs (G.duplicate A F featOut featSelf) (Sum.inl ⟨U, hU⟩)
        (Sum.inl ⟨W, hW⟩) := by
    rintro U W hU hW ⟨p, hp⟩
    exact ⟨p, (duplicate_mult_inl G A featOut featSelf (Sum.inl ⟨U, hU⟩) p ⟨W, hW⟩).trans_ne hp⟩
  induction hXY using Relation.TransGen.head_induction_on with
  | single h => exact .single (edge hX hY h)
  | @head X Z hXZ hZY ih =>
    have hYZ : Condensation.ReachByStep G Y Z := hYX.tail hXZ
    have hZ : Z ≠ A := by
      rintro rfl
      exact hAr (hZY.trans hYZ)
    exact .head (edge hX hZ hXZ) (ih hYZ hZ)

/-- **Duplicating an acyclic rule is cut-preserving.** If the component of a rule `A` other than the
start is acyclic, then for every finite nonempty copy set and every occurrence assignment,
forgetting the copies maps every component of the duplicated skeleton into a component of `G`, and a
reference of the duplicated skeleton lies inside the component of its rule exactly when its image
does. -/
theorem duplicationMerge_isCutPreserving_of_isAcyclicComponent (G : Skeleton V) {s : V}
    (A : V) (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hA : Condensation.IsAcyclicComponent G A) :
    (G.duplicationMerge A F featOut featSelf hs).IsCutPreserving := by
  set c := (G.duplicationMerge A F featOut featSelf hs).toCoarsening
  have hAr := (Condensation.isAcyclicComponent_iff_not_reach_self G A).mp hA
  refine ⟨fun R' S' h => c.vmap_mem_component h,
    fun R' p S' hp => ⟨c.vmap_mem_component, fun hmem => ?_⟩⟩
  have href : Condensation.Refs G (forgetCopies A F R') (forgetCopies A F S') :=
    c.refs_vmap ⟨p, hp⟩
  have hR'S' : Condensation.ReachByStep (G.duplicate A F featOut featSelf) R' S' := .single ⟨p, hp⟩
  rcases (Condensation.mem_component_iff G _ _).mp hmem with heq | ⟨h1, h2⟩
  · have heq' : forgetCopies A F S' = forgetCopies A F R' := heq
    rw [heq'] at href
    rcases R' with ⟨R, hR⟩ | j
    · rcases S' with ⟨S, hS⟩ | k
      · have : S = R := heq'
        subst this
        exact Condensation.mem_component_self _ _
      · exact absurd heq'.symm hR
    · exact absurd (.single href) hAr
  · rcases R' with ⟨R, hR⟩ | j
    · rcases S' with ⟨S, hS⟩ | k
      · exact (Condensation.mem_component_iff _ _ _).mpr (Or.inr ⟨hR'S',
          reach_duplicate_inl_of_reach G A F featOut featSelf hA h2 h1 hS hR⟩)
      · exact absurd (h2.trans h1) hAr
    · exact absurd (h1.trans h2) hAr

/-- **Every copy of an acyclic rule is acyclic.** If the component of `A` is acyclic, then in the
duplicated skeleton the component of every copy of `A` is acyclic: a copy reaching itself would
make `A` reach itself. -/
theorem isAcyclicComponent_duplicate_inr (G : Skeleton V) (A : V) (F : Type*) [Fintype F]
    [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hA : Condensation.IsAcyclicComponent G A) (j : F) :
    Condensation.IsAcyclicComponent (G.duplicate A F featOut featSelf) (Sum.inr j) :=
  (Condensation.isAcyclicComponent_iff_not_reach_self _ _).mpr fun h =>
    (Condensation.isAcyclicComponent_iff_not_reach_self G A).mp hA
      ((G.duplicationCoarsening A F featOut featSelf).reach_vmap h)

/-- **Distinct copies of an acyclic rule lie in distinct components.** If the component of `A` is
acyclic and `j ≠ k`, the copy `k` is not in the component of the copy `j` in the duplicated
skeleton. -/
theorem inr_not_mem_component_duplicate_inr (G : Skeleton V) (A : V) (F : Type*) [Fintype F]
    [DecidableEq F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hA : Condensation.IsAcyclicComponent G A) {j k : F} (hjk : j ≠ k) :
    (Sum.inr k : SplitRule V A F) ∉
      Condensation.component (G.duplicate A F featOut featSelf) (Sum.inr j) := by
  rw [(isAcyclicComponent_duplicate_inr G A F featOut featSelf hA j).1, Finset.mem_singleton]
  exact fun h => hjk (Sum.inr.inj h).symm

end Skeleton

end PricedGrammars
