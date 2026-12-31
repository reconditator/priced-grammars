/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.TwinMergeSplitWitness
import PricedGrammars.StructureChange.BisimulationMergeTransport

/-!
# Two classes merged at once: one duplication per class does not undo the merge

On the skeleton `s → ⟨A⟩⟨A'⟩`, `A → ⟨B⟩ | a`, `A' → ⟨B'⟩ | a`, `B → ⟨A⟩ | b`, `B' → ⟨A'⟩ | b`,
merging `{A, A'}` to `U` and `{B, B'}` to `V` is a bisimulation merge, and no bisimulation merge
fuses one of the two classes without the other. Undoing such a merge by one single-rule
duplication per class, in either order and for every copy set and every assignment, does not
return the skeleton: the copies of the rule duplicated second all reference the same rules, while
the two halves of the skeleton reach disjoint rules.

## Main definitions

* `TwoClassMergeWitness.twoClassGraph` — the skeleton on five rules.
* `TwoClassMergeWitness.mergedGraph` — the merged skeleton on three rules.
* `TwoClassMergeWitness.classMerge` — the merge fusing `{A, A'}` and `{B, B'}`.

## Main results

* `TwoClassMergeWitness.two_class_merge_witness` — the merge of the two classes is a bisimulation
  merge keeping every surcharge, and every bisimulation merge of the skeleton fuses `A` and `A'`
  exactly when it fuses `B` and `B'`.
* `TwoClassMergeWitness.isEmpty_skeletonIso_duplicate_UV`,
  `TwoClassMergeWitness.isEmpty_skeletonIso_duplicate_VU` — for every bisimulation merge fusing
  exactly the two classes, duplicating one merged rule and then the other, in either order, with
  any copy sets and any assignments, gives no skeleton isomorphic to the five-rule skeleton start
  to start.

## Modeling decisions

* **Children, not productions.** The impossibility reads only which rules a rule references
  (some production with a nonzero multiplicity), which an isomorphism of skeletons carries
  (`Skeleton.SkeletonIso.exists_mult_ne_zero_iff`, in `FamilyContractInvariance`) and a
  coarsening projects; no reference bijection of the merge is read beyond that. The copies of a
  rule that references no copy have equal multiplicities (`Skeleton.duplicate_mult_inr_eq`, in
  `Duplication`).
* **The merge as a coarsening from reference counts** (`GrammarCoarsening.Coarsening.ofRefCount`):
  the concrete merge is checked by finite computation on multiplicities.

## Scope

One concrete skeleton with every surcharge zero. The impossibility covers every merge that fuses
exactly the two classes, every copy set and every assignment of both single-rule duplications;
it says nothing about the joint duplication from the merge's record, which does return the
skeleton (`Merge.jointDupIso`).

This module is a witness: a hand-built skeleton showing that undoing a merge of two classes fails
when the joint duplication from the merge's record is replaced by one single-rule duplication per
class; nothing here is a result about every admissible grammar.

## Tags

witness, bisimulation merge, duplication, order of inverses
-/

@[expose] public section

namespace PricedGrammars

namespace TwoClassMergeWitness

open Skeleton GrammarCoarsening SplitGrammar

/-- **The two-class skeleton**: rules `s = 0`, `A = 1`, `A' = 2`, `B = 3`, `B' = 4`;
`s → ⟨A⟩⟨A'⟩` (one production), `A → ⟨B⟩ | a`, `A' → ⟨B'⟩ | a`, `B → ⟨A⟩ | b`, `B' → ⟨A'⟩ | b`
(production `0` the reference, production `1` with no reference); every surcharge zero. -/
def twoClassGraph : Skeleton (Fin 5) where
  Production R := Fin (if R = 0 then 1 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if S = 1 ∨ S = 2 then 1 else 0)
    else if p.val = 0 then
      (if (R = 1 ∧ S = 3) ∨ (R = 2 ∧ S = 4) ∨ (R = 3 ∧ S = 1) ∨ (R = 4 ∧ S = 2) then 1 else 0)
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The merged skeleton**: rules `s = 0`, `U = 1`, `V = 2`; `s → ⟨U⟩⟨U⟩`, `U → ⟨V⟩ | a`,
`V → ⟨U⟩ | b`; every surcharge zero. -/
def mergedGraph : Skeleton (Fin 3) where
  Production T := Fin (if T = 0 then 1 else 2)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult T q S :=
    if T = 0 then (if S = 1 then 2 else 0)
    else if q.val = 0 then (if (T = 1 ∧ S = 2) ∨ (T = 2 ∧ S = 1) then 1 else 0)
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The rule map of the merge of the two-class skeleton: the start to the start, `A` and `A'` to
`U`, `B` and `B'` to `V`. -/
def classMap (R : Fin 5) : Fin 3 := if R = 0 then 0 else if R = 1 ∨ R = 2 then 1 else 2

/-- The production map of the merge of the two-class skeleton onto the merged skeleton: a production
goes to the production of the same index. -/
def classProductionMap (R : Fin 5) : twoClassGraph.Production R ≃ mergedGraph.Production (classMap
    R) :=
  finCongr (by fin_cases R <;> rfl)

/-- **The merge of the two classes** of the two-class skeleton onto the merged skeleton, as a
coarsening. -/
noncomputable def classCoarsening : Coarsening twoClassGraph mergedGraph :=
  Coarsening.ofRefCount classMap (fun R p => classProductionMap R p) (by decide)

/-- **The merge of the two classes** of the two-class skeleton onto the merged skeleton, as the
merge. -/
noncomputable def classMerge : Merge twoClassGraph 0 mergedGraph where
  toCoarsening := classCoarsening
  vmap_surjective := by
    change Function.Surjective classMap
    decide
  start_fiber := by
    change ∀ R, classMap R = classMap 0 → R = 0
    decide
  emap_onto A q := by
    fin_cases A
    · exact ⟨0, (classProductionMap 0).symm q,
        congrArg (Sigma.mk _) ((classProductionMap 0).apply_symm_apply q)⟩
    · exact ⟨1, (classProductionMap 1).symm q,
        congrArg (Sigma.mk _) ((classProductionMap 1).apply_symm_apply q)⟩
    · exact ⟨3, (classProductionMap 3).symm q,
        congrArg (Sigma.mk _) ((classProductionMap 3).apply_symm_apply q)⟩

/-- The rules a rule of the two-class skeleton references. -/
theorem twoClass_child (R : Fin 5) (p : twoClassGraph.Production R) (S : Fin 5)
    (h : twoClassGraph.mult R p S ≠ 0) :
    (R = 0 ∧ (S = 1 ∨ S = 2)) ∨ (R = 1 ∧ S = 3) ∨ (R = 2 ∧ S = 4) ∨ (R = 3 ∧ S = 1) ∨
      (R = 4 ∧ S = 2) := by
  revert h
  revert R S
  decide

/-- **A rule's image references only images of its references**: along a bisimulation merge of the
two-class skeleton, every rule the image of `R` references is the image of a rule `R` references. -/
theorem exists_child_of_mult_ne_zero {U : Type} [Fintype U] {H : Skeleton U}
    (μ : Merge twoClassGraph 0 H) (hbis : μ.IsBisimulation) (R : Fin 5) {T : U}
    (h : ∃ q, H.mult (μ.vmap R) q T ≠ 0) :
    ∃ S, μ.vmap S = T ∧ ∃ p, twoClassGraph.mult R p S ≠ 0 := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨p, rfl⟩ := (hbis R).2 q
  obtain ⟨S, hS, hp⟩ := μ.toCoarsening.exists_mult_ne_zero_of_mult_ne_zero p hq
  exact ⟨S, hS, p, hp⟩

/-- **Fusing `A` and `A'` forces fusing `B` and `B'`, and conversely**, for every bisimulation
merge of the two-class skeleton. -/
theorem vmap_eq_iff_of_isBisimulation {U : Type} [Fintype U]
    {H : Skeleton U} (μ : Merge twoClassGraph 0 H) (hbis : μ.IsBisimulation) :
    μ.vmap 1 = μ.vmap 2 ↔ μ.vmap 3 = μ.vmap 4 := by
  have hstep : ∀ R R' S S' : Fin 5, μ.vmap R = μ.vmap R' →
      twoClassGraph.mult R ⟨0, by split <;> decide⟩ S ≠ 0 →
      (∀ p S'', twoClassGraph.mult R' p S'' ≠ 0 → S'' = S') → μ.vmap S = μ.vmap S' := by
    intro R R' S S' hRR' hS hR'
    have h : ∃ q, H.mult (μ.vmap R) q (μ.vmap S) ≠ 0 :=
      ⟨_, μ.toCoarsening.mult_vmap_ne_zero _ hS⟩
    rw [hRR'] at h
    obtain ⟨S'', hS'', p, hp⟩ := exists_child_of_mult_ne_zero μ hbis R' h
    rw [← hS'', hR' p S'' hp]
  constructor
  · intro h12
    exact hstep 1 2 3 4 h12 (by decide) (by decide)
  · intro h34
    exact hstep 3 4 1 2 h34 (by decide) (by decide)

/-- **The two-class witness merge**: merging `{A, A'}` and `{B, B'}` is a bisimulation merge keeping
every surcharge, fusing exactly those classes; and every bisimulation merge of the two-class
skeleton fuses `A` and `A'` exactly when it fuses `B` and `B'`. -/
theorem two_class_merge_witness :
    (∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Skeleton U)
      (μ : Merge twoClassGraph 0 H),
      (∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) ∨
        ((R = 3 ∨ R = 4) ∧ (S = 3 ∨ S = 4))) ∧
      μ.IsBisimulation ∧
      ∀ (R : Fin 5) (p : twoClassGraph.Production R),
        H.cost (μ.vmap R) (μ.emap R p) = twoClassGraph.cost R p) ∧
    ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Skeleton U)
      (μ : Merge twoClassGraph 0 H),
      μ.IsBisimulation → (μ.vmap 1 = μ.vmap 2 ↔ μ.vmap 3 = μ.vmap 4) := by
  refine ⟨⟨Fin 3, inferInstance, inferInstance, mergedGraph, classMerge, fun R S => ?_,
    fun R => (classProductionMap R).bijective, fun _ _ => rfl⟩,
    fun H μ hbis => vmap_eq_iff_of_isBisimulation μ hbis⟩
  change classMap R = classMap S ↔ _
  revert R S
  decide

/-- **The rules the merged rules reference**, along a bisimulation merge of the two-class skeleton
fusing exactly the two classes: the start's image references only `U`, `U` only `V`, and `V` only
`U`. -/
theorem merged_children {U : Type} [Fintype U] {H : Skeleton U}
    (μ : Merge twoClassGraph 0 H) (hbis : μ.IsBisimulation)
    (hpat : ∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) ∨
      ((R = 3 ∨ R = 4) ∧ (S = 3 ∨ S = 4))) (T : U) :
    ((∃ q, H.mult (μ.vmap 0) q T ≠ 0) → T = μ.vmap 1) ∧
    ((∃ q, H.mult (μ.vmap 1) q T ≠ 0) → T = μ.vmap 3) ∧
    ((∃ q, H.mult (μ.vmap 3) q T ≠ 0) → T = μ.vmap 1) := by
  have h21 : μ.vmap 2 = μ.vmap 1 := (hpat 2 1).2 (Or.inr (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, rfl, p, hp⟩ := exists_child_of_mult_ne_zero μ hbis 0 h
    rcases twoClass_child 0 p S hp with ⟨-, rfl | rfl⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    · rfl
    · exact h21
    all_goals exact absurd h0 (by decide)
  · obtain ⟨S, rfl, p, hp⟩ := exists_child_of_mult_ne_zero μ hbis 1 h
    rcases twoClass_child 1 p S hp with ⟨h0, -⟩ | ⟨-, rfl⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    · exact absurd h0 (by decide)
    · rfl
    all_goals exact absurd h0 (by decide)
  · obtain ⟨S, rfl, p, hp⟩ := exists_child_of_mult_ne_zero μ hbis 3 h
    rcases twoClass_child 3 p S hp with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, rfl⟩ | ⟨h0, -⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · rfl
    · exact absurd h0 (by decide)

/-- **Duplicating `U` and then `V` does not undo the two-class merge.** For every bisimulation
merge fusing exactly the two classes, every copy set and assignment of the duplication of `U`,
and every copy set and assignment of the duplication of `V` that follows, the result is not
isomorphic to the two-class skeleton start to start: the copies of `V` all reference the same
rules, while the images of `B` and `B'` reference `A` and `A'` respectively. -/
theorem isEmpty_skeletonIso_duplicate_UV :
    ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Skeleton U)
      (μ : Merge twoClassGraph 0 H), μ.IsBisimulation →
      (∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) ∨
        ((R = 3 ∨ R = 4) ∧ (S = 3 ∨ S = 4))) →
      ∀ (hs : μ.vmap 0 ≠ μ.vmap 1) (hV : μ.vmap 3 ≠ μ.vmap 1) (F : Type) [Fintype F]
        [DecidableEq F] (featOut : ∀ (R : U) (p : H.Production R), (Σ S : U, Fin (H.mult R p S))
            → F)
        (featSelf : ∀ p : H.Production (μ.vmap 1), (Σ S : U, Fin (H.mult (μ.vmap 1) p S)) → F → F)
        (F' : Type) [Fintype F'] [DecidableEq F']
        (featOut' : ∀ (R' : SplitGrammar.SplitRule U (μ.vmap 1) F)
          (p : (H.duplicate (μ.vmap 1) F featOut featSelf).Production R'),
          (Σ S, Fin ((H.duplicate (μ.vmap 1) F featOut featSelf).mult R' p S)) → F')
        (featSelf' : ∀ p : (H.duplicate (μ.vmap 1) F featOut featSelf).Production
            (Sum.inl ⟨μ.vmap 3, hV⟩),
          (Σ S, Fin ((H.duplicate (μ.vmap 1) F featOut featSelf).mult (Sum.inl ⟨μ.vmap 3, hV⟩)
            p S)) → F' → F')
        (hs' : dupStart (μ.vmap 1) F hs ≠
          (Sum.inl ⟨μ.vmap 3, hV⟩ : SplitGrammar.SplitRule U (μ.vmap 1) F)),
        IsEmpty (((H.duplicate (μ.vmap 1) F featOut featSelf).duplicate (Sum.inl ⟨μ.vmap 3, hV⟩)
          F' featOut' featSelf').SkeletonIso twoClassGraph
          (dupStart (Sum.inl ⟨μ.vmap 3, hV⟩ : SplitGrammar.SplitRule U (μ.vmap 1) F) F' hs')
          0) := by
  intro U _ _ H μ hbis hpat hs hV F _ _ featOut featSelf F' _ _ featOut' featSelf' hs'
  refine ⟨fun e => ?_⟩
  have hH := merged_children μ hbis hpat
  -- the rules of the result over a rule of `H`, and the projection of references
  have hproj : ∀ x y, (∃ r, ((H.duplicate (μ.vmap 1) F featOut featSelf).duplicate
      (Sum.inl ⟨μ.vmap 3, hV⟩) F' featOut' featSelf').mult x r y ≠ 0) →
      ∃ q, H.mult (forgetCopies (μ.vmap 1) F (forgetCopies _ F' x)) q
        (forgetCopies (μ.vmap 1) F (forgetCopies _ F' y)) ≠ 0 := by
    rintro x y ⟨r, hr⟩
    exact ⟨r, (duplicationCoarsening H (μ.vmap 1) F featOut featSelf).mult_vmap_ne_zero r
      ((duplicationCoarsening _ _ F' featOut' featSelf').mult_vmap_ne_zero r hr)⟩
  have hcopy : ∀ x : SplitRule (SplitRule U (μ.vmap 1) F) (Sum.inl ⟨μ.vmap 3, hV⟩) F',
      forgetCopies (μ.vmap 1) F (forgetCopies _ F' x) = μ.vmap 3 → ∃ k, x = Sum.inr k := by
    intro x hx
    rcases x with ⟨y, hy⟩ | k
    · exfalso
      rcases y with ⟨w, hw⟩ | j
      · exact hy (congrArg Sum.inl (Subtype.ext hx))
      · exact hV hx.symm
    · exact ⟨k, rfl⟩
  -- the images of `B` and `B'` are copies of `V`
  have hBcopy : ∀ a b : Fin 5, twoClassGraph.mult 0 ⟨0, by decide⟩ a ≠ 0 →
      twoClassGraph.mult a ⟨0, by split <;> decide⟩ b ≠ 0 →
      ∃ k, e.ruleEquiv.symm b = Sum.inr k := by
    intro a b ha hb
    have h0a : ∃ r, ((H.duplicate (μ.vmap 1) F featOut featSelf).duplicate
        (Sum.inl ⟨μ.vmap 3, hV⟩) F' featOut' featSelf').mult
        (dupStart (Sum.inl ⟨μ.vmap 3, hV⟩ : SplitRule U (μ.vmap 1) F) F' hs') r
        (e.ruleEquiv.symm a) ≠ 0 := by
      rw [e.exists_mult_ne_zero_iff, e.ruleEquiv_start, Equiv.apply_symm_apply]
      exact ⟨_, ha⟩
    have hab : ∃ r, ((H.duplicate (μ.vmap 1) F featOut featSelf).duplicate
        (Sum.inl ⟨μ.vmap 3, hV⟩) F' featOut' featSelf').mult (e.ruleEquiv.symm a) r
        (e.ruleEquiv.symm b) ≠ 0 := by
      rw [e.exists_mult_ne_zero_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨_, hb⟩
    have ha' := (hH _).1 (hproj _ _ h0a)
    have hb' := (hH _).2.1 (ha' ▸ hproj _ _ hab)
    exact hcopy _ hb'
  obtain ⟨k₃, hk₃⟩ := hBcopy 1 3 (by decide) (by decide)
  obtain ⟨k₄, hk₄⟩ := hBcopy 2 4 (by decide) (by decide)
  -- the copies of `V` have the same references
  have hself : ∀ p : (H.duplicate (μ.vmap 1) F featOut featSelf).Production (Sum.inl ⟨μ.vmap 3,
      hV⟩),
      (H.duplicate (μ.vmap 1) F featOut featSelf).mult (Sum.inl ⟨μ.vmap 3, hV⟩) p
        (Sum.inl ⟨μ.vmap 3, hV⟩) = 0 := by
    intro p
    by_contra hp
    exact hV ((hH _).2.2
      ⟨p, (duplicationCoarsening H (μ.vmap 1) F featOut featSelf).mult_vmap_ne_zero p hp⟩)
  have h31 : ∃ r, ((H.duplicate (μ.vmap 1) F featOut featSelf).duplicate
      (Sum.inl ⟨μ.vmap 3, hV⟩) F' featOut' featSelf').mult (e.ruleEquiv.symm 3) r
      (e.ruleEquiv.symm 1) ≠ 0 := by
    rw [e.exists_mult_ne_zero_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨⟨0, by decide⟩, by decide⟩
  rw [hk₃] at h31
  obtain ⟨r, hr⟩ := h31
  have h41 : ∃ r, ((H.duplicate (μ.vmap 1) F featOut featSelf).duplicate
      (Sum.inl ⟨μ.vmap 3, hV⟩) F' featOut' featSelf').mult (Sum.inr k₄) r
      (e.ruleEquiv.symm 1) ≠ 0 :=
    ⟨r, (duplicate_mult_inr_eq _ featOut' featSelf' hself k₃ k₄ r _).symm ▸ hr⟩
  rw [← hk₄, e.exists_mult_ne_zero_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h41
  obtain ⟨p, hp⟩ := h41
  rcases twoClass_child 4 p 1 hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
  all_goals exact absurd h (by decide)

/-- **Duplicating `V` and then `U` does not undo the two-class merge.** For every bisimulation
merge fusing exactly the two classes, every copy set and assignment of the duplication of `V`,
and every copy set and assignment of the duplication of `U` that follows, the result is not
isomorphic to the two-class skeleton start to start: the copies of `U` all reference the same
rules, while the images of `A` and `A'` reference `B` and `B'` respectively. -/
theorem isEmpty_skeletonIso_duplicate_VU :
    ∀ {U : Type} [Fintype U] [DecidableEq U] (H : Skeleton U)
      (μ : Merge twoClassGraph 0 H), μ.IsBisimulation →
      (∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) ∨
        ((R = 3 ∨ R = 4) ∧ (S = 3 ∨ S = 4))) →
      ∀ (hs : μ.vmap 0 ≠ μ.vmap 3) (hU : μ.vmap 1 ≠ μ.vmap 3) (F : Type) [Fintype F]
        [DecidableEq F] (featOut : ∀ (R : U) (p : H.Production R), (Σ S : U, Fin (H.mult R p S))
            → F)
        (featSelf : ∀ p : H.Production (μ.vmap 3), (Σ S : U, Fin (H.mult (μ.vmap 3) p S)) → F → F)
        (F' : Type) [Fintype F'] [DecidableEq F']
        (featOut' : ∀ (R' : SplitGrammar.SplitRule U (μ.vmap 3) F)
          (p : (H.duplicate (μ.vmap 3) F featOut featSelf).Production R'),
          (Σ S, Fin ((H.duplicate (μ.vmap 3) F featOut featSelf).mult R' p S)) → F')
        (featSelf' : ∀ p : (H.duplicate (μ.vmap 3) F featOut featSelf).Production
            (Sum.inl ⟨μ.vmap 1, hU⟩),
          (Σ S, Fin ((H.duplicate (μ.vmap 3) F featOut featSelf).mult (Sum.inl ⟨μ.vmap 1, hU⟩)
            p S)) → F' → F')
        (hs' : dupStart (μ.vmap 3) F hs ≠
          (Sum.inl ⟨μ.vmap 1, hU⟩ : SplitGrammar.SplitRule U (μ.vmap 3) F)),
        IsEmpty (((H.duplicate (μ.vmap 3) F featOut featSelf).duplicate (Sum.inl ⟨μ.vmap 1, hU⟩)
          F' featOut' featSelf').SkeletonIso twoClassGraph
          (dupStart (Sum.inl ⟨μ.vmap 1, hU⟩ : SplitGrammar.SplitRule U (μ.vmap 3) F) F' hs')
          0) := by
  intro U _ _ H μ hbis hpat hs hU F _ _ featOut featSelf F' _ _ featOut' featSelf' hs'
  refine ⟨fun e => ?_⟩
  have hH := merged_children μ hbis hpat
  have hproj : ∀ x y, (∃ r, ((H.duplicate (μ.vmap 3) F featOut featSelf).duplicate
      (Sum.inl ⟨μ.vmap 1, hU⟩) F' featOut' featSelf').mult x r y ≠ 0) →
      ∃ q, H.mult (forgetCopies (μ.vmap 3) F (forgetCopies _ F' x)) q
        (forgetCopies (μ.vmap 3) F (forgetCopies _ F' y)) ≠ 0 := by
    rintro x y ⟨r, hr⟩
    exact ⟨r, (duplicationCoarsening H (μ.vmap 3) F featOut featSelf).mult_vmap_ne_zero r
      ((duplicationCoarsening _ _ F' featOut' featSelf').mult_vmap_ne_zero r hr)⟩
  have hcopy : ∀ x : SplitRule (SplitRule U (μ.vmap 3) F) (Sum.inl ⟨μ.vmap 1, hU⟩) F',
      forgetCopies (μ.vmap 3) F (forgetCopies _ F' x) = μ.vmap 1 → ∃ k, x = Sum.inr k := by
    intro x hx
    rcases x with ⟨y, hy⟩ | k
    · exfalso
      rcases y with ⟨w, hw⟩ | j
      · exact hy (congrArg Sum.inl (Subtype.ext hx))
      · exact hU hx.symm
    · exact ⟨k, rfl⟩
  -- the images of `A` and `A'` are copies of `U`
  have hAcopy : ∀ a : Fin 5, twoClassGraph.mult 0 ⟨0, by decide⟩ a ≠ 0 →
      ∃ k, e.ruleEquiv.symm a = Sum.inr k := by
    intro a ha
    have h0a : ∃ r, ((H.duplicate (μ.vmap 3) F featOut featSelf).duplicate
        (Sum.inl ⟨μ.vmap 1, hU⟩) F' featOut' featSelf').mult
        (dupStart (Sum.inl ⟨μ.vmap 1, hU⟩ : SplitRule U (μ.vmap 3) F) F' hs') r
        (e.ruleEquiv.symm a) ≠ 0 := by
      rw [e.exists_mult_ne_zero_iff, e.ruleEquiv_start, Equiv.apply_symm_apply]
      exact ⟨_, ha⟩
    exact hcopy _ ((hH _).1 (hproj _ _ h0a))
  obtain ⟨k₁, hk₁⟩ := hAcopy 1 (by decide)
  obtain ⟨k₂, hk₂⟩ := hAcopy 2 (by decide)
  -- the copies of `U` have the same references
  have hself : ∀ p : (H.duplicate (μ.vmap 3) F featOut featSelf).Production (Sum.inl ⟨μ.vmap 1,
      hU⟩),
      (H.duplicate (μ.vmap 3) F featOut featSelf).mult (Sum.inl ⟨μ.vmap 1, hU⟩) p
        (Sum.inl ⟨μ.vmap 1, hU⟩) = 0 := by
    intro p
    by_contra hp
    exact hU ((hH _).2.1
      ⟨p, (duplicationCoarsening H (μ.vmap 3) F featOut featSelf).mult_vmap_ne_zero p hp⟩)
  have h13 : ∃ r, ((H.duplicate (μ.vmap 3) F featOut featSelf).duplicate
      (Sum.inl ⟨μ.vmap 1, hU⟩) F' featOut' featSelf').mult (e.ruleEquiv.symm 1) r
      (e.ruleEquiv.symm 3) ≠ 0 := by
    rw [e.exists_mult_ne_zero_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ⟨⟨0, by decide⟩, by decide⟩
  rw [hk₁] at h13
  obtain ⟨r, hr⟩ := h13
  have h23 : ∃ r, ((H.duplicate (μ.vmap 3) F featOut featSelf).duplicate
      (Sum.inl ⟨μ.vmap 1, hU⟩) F' featOut' featSelf').mult (Sum.inr k₂) r
      (e.ruleEquiv.symm 3) ≠ 0 :=
    ⟨r, (duplicate_mult_inr_eq _ featOut' featSelf' hself k₁ k₂ r _).symm ▸ hr⟩
  rw [← hk₂, e.exists_mult_ne_zero_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h23
  obtain ⟨p, hp⟩ := h23
  rcases twoClass_child 2 p 3 hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  all_goals exact absurd h (by decide)

end TwoClassMergeWitness

end PricedGrammars
