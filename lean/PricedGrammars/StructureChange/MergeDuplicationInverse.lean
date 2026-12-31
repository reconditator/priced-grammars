/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.Duplication

/-!
# Merge and duplication are mutual inverses on skeletons

A bisimulation merge `μ` of a grammar `G` onto `H` whose fibres are singletons except the fiber over
one coarse rule `A'` is undone by duplicating `A'`: take one copy of `A'` per fine rule over it,
send an occurrence of `A'` in a production of a coarse rule `T ≠ A'` to the fine rule the occurrence
came from (read at the unique fine rule over `T`), and send an occurrence of `A'` in a production of
`A'` read in the copy of a fine rule `R` to the fine rule `R`'s own production references there. The
duplicated grammar is then isomorphic to `G`. Conversely, forgetting the copies of any duplication
of a rule other than the start is a bisimulation merge whose fibres off the duplicated rule are
singletons and whose fiber over it has one member per copy.

## Main definitions

* `Merge.ClassMembers` — the fine rules over a coarse rule, the copy set of the inverse
  duplication.
* `Merge.preRule` — a chosen fine rule over each coarse rule.
* `Merge.childAt` — the fine rule a coarse reference comes from, read at a fine rule over
  the coarse rule, along the bijective production map.
* `Merge.inverseFeatOut`, `Merge.inverseFeatSelf` — the occurrence assignment of
  the inverse duplication (copy-aware in the merged rule's own productions).
* `Merge.toDupRule` — a fine rule read as a rule of the duplicated alphabet.
* `Merge.inverseDuplicationIso` — the isomorphism from `G` onto the inverse duplication.

## Main results

* `Merge.inverseDuplicationIso`, `Merge.card_classMembers` — **a bisimulation
  merge of one class is inverted by a copy-aware duplication of the merged rule**, with one copy
  per member of the class.
* `Skeleton.duplicationMerge_ruleFiber_card_of_ne`,
  `Skeleton.duplicationMerge_ruleFiber_card` — the forgetting merge of a duplication has
  singleton fibres off the duplicated rule and one fine rule per copy over it.
* `Merge.merge_duplication_inverse` — the two directions together.
* `Merge.apply_inverseDuplicationIso` — a function of the merged grammar's productions, read
  at the image of a fine production under `Merge.inverseDuplicationIso` (at the forgotten
  rule), is its value at the merge's image of that production; same hypotheses as the isomorphism.

## Modeling decisions

* **Copies are the members.** The copy set is the subtype of fine rules over `A'`, so its size is
  the size of the fiber by construction, and the copy of a member is that member.
* **Occurrences through the reference bijection.** The fine rule an occurrence came from is read off
  the merge's reference bijection at the corresponding fine production; the production maps being
  bijections, every coarse production of a rule over which a fine rule lies has exactly one
  corresponding fine production.

## Scope

Skeletons only: rules, productions and multiplicities. The surcharge field is not compared (the
grammar isomorphism does not carry it); the pricing consequence is read through the isomorphism
elsewhere. The start plays no role in the first direction.

## Tags

merge, duplication, bisimulation, inverse, occurrence assignment, isomorphism
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Merge

open Skeleton GrammarCoarsening SplitGrammar

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **The members of a class**: the fine rules a merge sends to a coarse rule. -/
abbrev ClassMembers (μ : Merge G s H) (A' : U) : Type := {R : V // μ.vmap R = A'}

/-- **A chosen fine rule over a coarse rule** (the rule map of a merge is onto). -/
noncomputable def preRule (μ : Merge G s H) (T : U) : V :=
  Classical.choose (μ.vmap_surjective T)

omit [DecidableEq V] [DecidableEq U] in
/-- The chosen fine rule lies over the coarse rule. -/
theorem vmap_preRule (μ : Merge G s H) (T : U) : μ.vmap (μ.preRule T) = T :=
  Classical.choose_spec (μ.vmap_surjective T)

/-- The production bijection of a bisimulation merge at a fine rule. -/
noncomputable def productionEquiv (μ : Merge G s H) (hbis : μ.IsBisimulation) (R : V) :
    G.Production R ≃ H.Production (μ.vmap R) :=
  Equiv.ofBijective (μ.emap R) (hbis R)

/-- **The fine rule a coarse reference comes from** along a bisimulation merge, read at a fine rule
`R` over the coarse rule `T`: the reference of the coarse production is carried by the merge's
reference bijection to a reference of the fine production corresponding to it. -/
noncomputable def childAt (μ : Merge G s H) (hbis : μ.IsBisimulation) (R : V) {T : U}
    (h : μ.vmap R = T) (r : H.Production T) (z : Σ S : U, Fin (H.mult T r S)) : V :=
  match T, h, r, z with
  | _, rfl, r, z =>
    (μ.ref R ((μ.productionEquiv hbis R).symm r)
      (Equiv.cast (congrArg (fun q => Σ S : U, Fin (H.mult (μ.vmap R) q S))
        ((μ.productionEquiv hbis R).apply_symm_apply r).symm) z)).1

omit [DecidableEq V] [DecidableEq U] in
/-- At the image of a fine production under a bisimulation merge, the fine rule a reference comes
from is read off the reference bijection at that production. -/
theorem childAt_emap (μ : Merge G s H) (hbis : μ.IsBisimulation) (R : V)
    (p : G.Production R) (z : Σ S : U, Fin (H.mult (μ.vmap R) (μ.emap R p) S)) :
    μ.childAt hbis R rfl (μ.emap R p) z = (μ.ref R p z).1 := by
  have key : ∀ (p' : G.Production R) (hp : p = p'),
      (μ.ref R p' (Equiv.cast (congrArg (fun q => Σ S : U, Fin (H.mult (μ.vmap R) q S))
        (congrArg (μ.emap R) hp)) z)).1 = (μ.ref R p z).1 := by
    rintro p' rfl
    rfl
  exact key _ ((μ.productionEquiv hbis R).symm_apply_apply p).symm

omit [DecidableEq V] [DecidableEq U] in
/-- **The fine rule a reference comes from lies over the rule referenced**, along a bisimulation
merge. -/
theorem vmap_childAt (μ : Merge G s H) (hbis : μ.IsBisimulation) (R : V) {T : U}
    (h : μ.vmap R = T) (r : H.Production T) (z : Σ S : U, Fin (H.mult T r S)) :
    μ.vmap (μ.childAt hbis R h r z) = z.1 := by
  subst h
  have key : ∀ (q q' : H.Production (μ.vmap R)) (hq : q = q') (z : Σ S : U, Fin (H.mult _ q S)),
      (Equiv.cast (congrArg (fun q => Σ S : U, Fin (H.mult (μ.vmap R) q S)) hq) z).1 = z.1 := by
    rintro q q' rfl z
    rfl
  change μ.vmap (μ.ref R _ _).1 = z.1
  exact (μ.ref_fst R _ _).trans (key _ _ ((μ.productionEquiv hbis R).apply_symm_apply r).symm z)

variable (A' : U)

/-- A member of the class over the coarse rule `A'`, the default copy. -/
noncomputable def defaultMember (μ : Merge G s H) : ClassMembers μ A' :=
  ⟨μ.preRule A', μ.vmap_preRule A'⟩

/-- **The assignment of the inverse duplication outside the merged rule `A'`** of a bisimulation
merge: an occurrence of `A'` in a production of a coarse rule `T` goes to the fine rule it came
from, read at the chosen fine rule over `T`. An occurrence of another rule gets the default member.
-/
noncomputable def inverseFeatOut (μ : Merge G s H) (hbis : μ.IsBisimulation) (T : U)
    (r : H.Production T) (z : Σ S : U, Fin (H.mult T r S)) : ClassMembers μ A' :=
  if hz : z.1 = A' then
    ⟨μ.childAt hbis (μ.preRule T) (μ.vmap_preRule T) r z,
      (μ.vmap_childAt hbis _ _ r z).trans hz⟩
  else defaultMember A' μ

/-- **The assignment of the inverse duplication in the own productions of the merged rule `A'`** of
a bisimulation merge: an occurrence of `A'` in a production of `A'` read in the copy of a member `j`
goes to the fine rule `j`'s own production references there. An occurrence of another rule gets `j`
itself. -/
noncomputable def inverseFeatSelf (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (r : H.Production A') (z : Σ S : U, Fin (H.mult A' r S)) (j : ClassMembers μ A') :
    ClassMembers μ A' :=
  if hz : z.1 = A' then ⟨μ.childAt hbis j.1 j.2 r z, (μ.vmap_childAt hbis _ _ r z).trans hz⟩
  else j

/-- **A fine rule read in the duplicated alphabet**: a member of the class over the coarse rule `A'`
is its own copy, and every other fine rule is the coarse rule it is sent to. -/
noncomputable def toDupRule (μ : Merge G s H) (R : V) :
    SplitRule U A' (ClassMembers μ A') :=
  if h : μ.vmap R = A' then Sum.inr ⟨R, h⟩ else Sum.inl ⟨μ.vmap R, h⟩

omit [DecidableEq V] in
/-- Read in the duplicated alphabet, a member of the class over the coarse rule `A'` is its own
copy. -/
theorem toDupRule_of_eq (μ : Merge G s H) {R : V} (h : μ.vmap R = A') :
    μ.toDupRule A' R = Sum.inr ⟨R, h⟩ := dif_pos h

omit [DecidableEq V] in
/-- Read in the duplicated alphabet, a fine rule outside the class over the coarse rule `A'` is the
coarse rule it is sent to. -/
theorem toDupRule_of_ne (μ : Merge G s H) {R : V} (h : μ.vmap R ≠ A') :
    μ.toDupRule A' R = Sum.inl ⟨μ.vmap R, h⟩ := dif_neg h

omit [DecidableEq V] in
/-- Forgetting the copies of the rule a fine rule is read as gives its coarse rule. -/
theorem forgetCopies_toDupRule (μ : Merge G s H) (R : V) :
    forgetCopies A' (ClassMembers μ A') (μ.toDupRule A' R) = μ.vmap R := by
  by_cases h : μ.vmap R = A'
  · rw [μ.toDupRule_of_eq A' h, forgetCopies_inr, h]
  · rw [μ.toDupRule_of_ne A' h, forgetCopies_inl]

omit [DecidableEq V] in
/-- **Reading fine rules in the duplicated alphabet is injective** when the merge fuses only the
class over the coarse rule `A'`. -/
theorem toDupRule_injective (μ : Merge G s H)
    (hclass : ∀ R S : V, μ.vmap R = μ.vmap S → μ.vmap R ≠ A' → R = S) :
    Function.Injective (μ.toDupRule A') := by
  intro R S hRS
  by_cases hR : μ.vmap R = A'
  · by_cases hS : μ.vmap S = A'
    · rw [μ.toDupRule_of_eq A' hR, μ.toDupRule_of_eq A' hS] at hRS
      exact congrArg Subtype.val (Sum.inr.inj hRS)
    · rw [μ.toDupRule_of_eq A' hR, μ.toDupRule_of_ne A' hS] at hRS
      exact absurd hRS (by simp)
  · by_cases hS : μ.vmap S = A'
    · rw [μ.toDupRule_of_ne A' hR, μ.toDupRule_of_eq A' hS] at hRS
      exact absurd hRS (by simp)
    · rw [μ.toDupRule_of_ne A' hR, μ.toDupRule_of_ne A' hS] at hRS
      exact hclass R S (congrArg Subtype.val (Sum.inl.inj hRS)) hR

omit [DecidableEq V] in
/-- Every rule of the duplicated alphabet is a fine rule read there. -/
theorem toDupRule_surjective (μ : Merge G s H) :
    Function.Surjective (μ.toDupRule A') := by
  rintro (⟨T, hT⟩ | ⟨R, hR⟩)
  · refine ⟨μ.preRule T, ?_⟩
    have h : μ.vmap (μ.preRule T) ≠ A' := by rw [μ.vmap_preRule]; exact hT
    rw [μ.toDupRule_of_ne A' h]
    exact congrArg Sum.inl (Subtype.ext (μ.vmap_preRule T))
  · exact ⟨R, μ.toDupRule_of_eq A' hR⟩

/-- **The multiplicities of the inverse duplication** of a bisimulation merge that fuses only the
class over the coarse rule `A'`, at a fine rule read in the duplicated alphabet and the image of a
fine production: they are the multiplicities of `G`. -/
theorem duplicate_mult_toDupRule (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hclass : ∀ R S : V, μ.vmap R = μ.vmap S → μ.vmap R ≠ A' → R = S) (R : V)
    (x : SplitRule U A' (ClassMembers μ A')) (hx : μ.toDupRule A' R = x)
    (h : μ.vmap R = forgetCopies A' (ClassMembers μ A') x) (p : G.Production R) (S : V) :
    (H.duplicate A' (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
        (μ.inverseFeatSelf A' hbis)).mult x (Equiv.cast (congrArg H.Production h) (μ.emap R p))
      (μ.toDupRule A' S) = G.mult R p S := by
  -- the relabelling of a reference is the fine rule it came from, read in the duplicated alphabet
  have hcard : ∀ (lab : (Σ T : U, Fin (H.mult (μ.vmap R) (μ.emap R p) T)) →
        SplitRule U A' (ClassMembers μ A')),
      (∀ z, lab z = μ.toDupRule A' (μ.ref R p z).1) →
      Fintype.card {z : Σ T : U, Fin (H.mult (μ.vmap R) (μ.emap R p) T) //
        lab z = μ.toDupRule A' S} = G.mult R p S := by
    intro lab hlab
    rw [← card_refAt G p S]
    refine Fintype.card_congr (Equiv.subtypeEquiv (μ.ref R p) fun z => ?_)
    rw [hlab, (μ.toDupRule_injective A' hclass).eq_iff]
  have hchild : ∀ z : Σ T : U, Fin (H.mult (μ.vmap R) (μ.emap R p) T),
      μ.vmap (μ.ref R p z).1 = z.1 := μ.ref_fst R p
  cases x with
  | inl t =>
    obtain ⟨T, hT⟩ := t
    change μ.vmap R = T at h
    subst h
    have hpre : μ.preRule (μ.vmap R) = R :=
      hclass _ _ (μ.vmap_preRule _) (by rw [μ.vmap_preRule]; exact hT)
    have hat : ∀ (R₀ : V) (h₀ : μ.vmap R₀ = μ.vmap R), R = R₀ →
        ∀ z, μ.childAt hbis R₀ h₀ (μ.emap R p) z = (μ.ref R p z).1 := by
      rintro R₀ h₀ rfl z
      exact μ.childAt_emap hbis R p z
    refine hcard _ fun z => ?_
    unfold dupLab
    by_cases hz : z.1 = A'
    · rw [dif_pos hz, μ.toDupRule_of_eq A' ((hchild z).trans hz)]
      refine congrArg Sum.inr (Subtype.ext ?_)
      change (inverseFeatOut A' μ hbis (μ.vmap R) (μ.emap R p) z).1 = _
      unfold inverseFeatOut
      rw [dif_pos hz]
      exact hat _ _ hpre.symm z
    · rw [dif_neg hz, μ.toDupRule_of_ne A' (by rw [hchild z]; exact hz)]
      exact congrArg Sum.inl (Subtype.ext (hchild z).symm)
  | inr j =>
    obtain ⟨R₁, hR₁⟩ := j
    have hR : μ.vmap R = A' := by
      by_contra hne
      rw [μ.toDupRule_of_ne A' hne] at hx
      exact absurd hx (by simp)
    have h1 : R₁ = R := by
      rw [μ.toDupRule_of_eq A' hR] at hx
      exact (congrArg Subtype.val (Sum.inr.inj hx)).symm
    subst h1
    change μ.vmap R₁ = A' at h
    subst h
    refine hcard _ fun z => ?_
    unfold dupLab
    by_cases hz : z.1 = μ.vmap R₁
    · rw [dif_pos hz, μ.toDupRule_of_eq _ ((hchild z).trans hz)]
      refine congrArg Sum.inr (Subtype.ext ?_)
      change (inverseFeatSelf (μ.vmap R₁) μ hbis (μ.emap R₁ p) z ⟨R₁, hR₁⟩).1 = _
      unfold inverseFeatSelf
      rw [dif_pos hz]
      exact μ.childAt_emap hbis R₁ p z
    · rw [dif_neg hz, μ.toDupRule_of_ne _ (by rw [hchild z]; exact hz)]
      exact congrArg Sum.inl (Subtype.ext (hchild z).symm)

/-- **The isomorphism from a grammar onto the inverse duplication** of a bisimulation merge that
fuses only the class over the coarse rule `A'`: rules are read in the duplicated alphabet, and
productions are matched by the merge's production bijections. -/
noncomputable def inverseDuplicationIso (μ : Merge G s H) (hbis : μ.IsBisimulation)
    (hclass : ∀ R S : V, μ.vmap R = μ.vmap S → μ.vmap R ≠ A' → R = S) :
    GrammarIso.Iso G (H.duplicate A' (ClassMembers μ A') (μ.inverseFeatOut A' hbis)
      (μ.inverseFeatSelf A' hbis)) where
  vmap := Equiv.ofBijective (μ.toDupRule A')
    ⟨μ.toDupRule_injective A' hclass, μ.toDupRule_surjective A'⟩
  emap R := (μ.productionEquiv hbis R).trans
    (Equiv.cast (congrArg H.Production (μ.forgetCopies_toDupRule A' R).symm))
  mult_eq R p S :=
    μ.duplicate_mult_toDupRule A' hbis hclass R _ rfl (μ.forgetCopies_toDupRule A' R).symm p S

omit [DecidableEq V] in
/-- **The copy set has the size of the fiber**: the members of the class over the coarse rule `A'`
are the fine rules of the merge's fiber over `A'`. -/
theorem card_classMembers (μ : Merge G s H) :
    Fintype.card (ClassMembers μ A') = (μ.ruleFiber A').card :=
  (Fintype.card_subtype _).trans (by unfold GrammarCoarsening.Coarsening.ruleFiber; convert rfl)

end Merge

namespace Skeleton

open GrammarCoarsening SplitGrammar

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}
variable {F : Type} [Fintype F] [DecidableEq F] [Nonempty F]

/-- **Off the duplicated rule the forgetting merge has singleton fibres.** Here the duplicated rule
is not the start. -/
theorem duplicationMerge_ruleFiber_card_of_ne (A : V) {s : V} (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) {B : V} (hB : B ≠ A) :
    ((G.duplicationMerge A F featOut featSelf hs).ruleFiber B).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨Sum.inl ⟨B, hB⟩, Finset.ext fun x => ?_⟩
  rw [Coarsening.mem_ruleFiber, Finset.mem_singleton]
  change forgetCopies A F x = B ↔ _
  cases x with
  | inl v =>
    rw [forgetCopies_inl]
    exact ⟨fun h => congrArg Sum.inl (Subtype.ext h),
      fun h => congrArg Subtype.val (Sum.inl.inj h)⟩
  | inr j =>
    rw [forgetCopies_inr]
    exact ⟨fun h => absurd h.symm hB, fun h => absurd h (by simp)⟩

/-- **Over the duplicated rule the forgetting merge has one fine rule per copy.** Here the
duplicated rule is not the start. -/
theorem duplicationMerge_ruleFiber_card (A : V) {s : V} (hs : s ≠ A)
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F) :
    ((G.duplicationMerge A F featOut featSelf hs).ruleFiber A).card = Fintype.card F := by
  have h : (G.duplicationMerge A F featOut featSelf hs).ruleFiber A =
      (Finset.univ : Finset F).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    refine Finset.ext fun x => ?_
    rw [Coarsening.mem_ruleFiber, Finset.mem_map]
    change forgetCopies A F x = A ↔ _
    cases x with
    | inl v =>
      rw [forgetCopies_inl]
      exact ⟨fun h => absurd h v.2, fun ⟨_, _, h⟩ => absurd h (by simp)⟩
    | inr j =>
      rw [forgetCopies_inr]
      exact ⟨fun _ => ⟨j, Finset.mem_univ _, rfl⟩, fun _ => rfl⟩
  rw [h, Finset.card_map, Finset.card_univ]

end Skeleton

namespace Merge

open Skeleton

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Merge and duplication are mutual inverses on skeletons.** A bisimulation merge fusing only the
class over `A'` is inverted by a copy-aware duplication of `A'` with one copy per member; and the
forgetting arrow of any duplication of a rule other than the start is a bisimulation merge whose
only non-singleton fiber is over the duplicated rule, with one fine rule per copy. -/
theorem merge_duplication_inverse (G : Skeleton V) (s : V) (H : Skeleton U)
    (μ : Merge G s H) (hbis : μ.IsBisimulation) (A' : U)
    (hclass : ∀ R S : V, μ.vmap R = μ.vmap S → μ.vmap R ≠ A' → R = S) :
    (∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (_ : Nonempty F)
      (featOut : ∀ (R : U) (p : H.Production R), (Σ S : U, Fin (H.mult R p S)) → F)
      (featSelf : ∀ p : H.Production A', (Σ S : U, Fin (H.mult A' p S)) → F → F),
      Fintype.card F = (μ.ruleFiber A').card ∧
        Nonempty (GrammarIso.Iso G (H.duplicate A' F featOut featSelf))) ∧
    ∀ (A : V) (hs : s ≠ A) (F : Type) [Fintype F] [DecidableEq F] [Nonempty F]
      (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
      (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F),
      (G.duplicationMerge A F featOut featSelf hs).IsBisimulation ∧
      (∀ B : V, B ≠ A →
        ((G.duplicationMerge A F featOut featSelf hs).ruleFiber B).card = 1) ∧
      ((G.duplicationMerge A F featOut featSelf hs).ruleFiber A).card = Fintype.card F :=
  ⟨⟨ClassMembers μ A', inferInstance, inferInstance, ⟨defaultMember A' μ⟩,
      μ.inverseFeatOut A' hbis, μ.inverseFeatSelf A' hbis, μ.card_classMembers A',
      ⟨μ.inverseDuplicationIso A' hbis hclass⟩⟩, fun A hs F _ _ _ featOut featSelf =>
    ⟨duplicationMerge_isBisimulation G A F featOut featSelf hs,
      fun _ hB => duplicationMerge_ruleFiber_card_of_ne A hs featOut featSelf hB,
      duplicationMerge_ruleFiber_card A hs featOut featSelf⟩⟩

open PricedGrammars.GrammarCoarsening PricedGrammars.SplitGrammar in
/-- **Reading a production function of the merged grammar through the inverse duplication**: at the
image of a fine production under `inverseDuplicationIso`, any function of a coarse production read
at the forgotten rule is its value at the merge's image of that production. Here the merge is a
bisimulation merge that fuses only the class over one coarse rule. -/
theorem apply_inverseDuplicationIso {V U : Type} [Fintype V] [DecidableEq V] [Fintype U]
    [DecidableEq U] {G : PricedGrammars.Skeleton V} {s : V}
    {H : PricedGrammars.Skeleton U} (μ : PricedGrammars.Merge G s H)
    (A' : U) (hbis : μ.IsBisimulation)
    (hclass : ∀ (R S : V), μ.vmap R = μ.vmap S → μ.vmap R ≠ A' → R = S) {α : Type}
    (f : (T : U) → H.Production T → α) (R : V) (p : G.Production R) : f
    (PricedGrammars.Skeleton.forgetCopies A' (μ.ClassMembers A')
    (((PricedGrammars.Merge.inverseDuplicationIso A' μ hbis hclass).vmap :
    V → PricedGrammars.SplitGrammar.SplitRule
    U A' (μ.ClassMembers A')) R)) (((PricedGrammars.Merge.inverseDuplicationIso A' μ
    hbis hclass).emap R : G.Production R → (H.duplicate A' (μ.ClassMembers A')
    (PricedGrammars.Merge.inverseFeatOut A' μ hbis)
    (PricedGrammars.Merge.inverseFeatSelf A' μ hbis)).Production
    (((PricedGrammars.Merge.inverseDuplicationIso A' μ hbis hclass).vmap :
    V → PricedGrammars.SplitGrammar.SplitRule
    U A' (μ.ClassMembers A')) R)) p) = f (μ.vmap R) (μ.emap R p) := by
  have key : ∀ (T T' : U) (h : T = T') (q : H.Production T),
      f T' (Equiv.cast (congrArg H.Production h) q) = f T q := by
    rintro T T' rfl q
    rfl
  exact key _ _ (μ.forgetCopies_toDupRule A' R).symm (μ.emap R p)

end Merge

end PricedGrammars
