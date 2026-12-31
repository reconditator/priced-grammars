/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.StructureChange.CarriedTriple
public import PricedGrammars.StructureChange.Duplication
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.StructureChange.CutPreservingCoarsening

/-!
# Cut-preserving duplications: the Diversity base is carried, and the copies are few

Duplicate a rule `A` (not the start) of a grammar `G` into a finite nonempty set `F` of copies,
with any copy-aware assignment of the occurrences of `A` to copies, and suppose that forgetting
the copies is cut-preserving: a reference of the duplicated grammar stays inside its component
exactly when its image does. Two facts follow.

* **The Diversity base is carried.** Every rule of the duplicated grammar has the Diversity field
  of the rule it copies, every production has the Diversity charge and the Diversity base row of
  its image, and the `solvedCharge` field of the Diversity base is matched to that of `G`
  (every copy reads its image's value).
* **On a cyclic component the copies are few.** If `A` lies on a cycle and the assignment in `A`'s
  own productions does not read the copy (a split), then there are at most as many copies as there
  are occurrences of `A` in the productions of the rules of `A`'s component. Every copy lies on a
  cycle (it carries `A`'s productions, one of which stays in the component, and cut preservation
  keeps that reference in the copy's component), so some in-component occurrence is sent to it; and
  an in-component occurrence names one copy only.

## Main results

* `Skeleton.duplicate_diversityBase_of_isCutPreserving` — the carried Diversity base.
* `Skeleton.exists_inComponent_occurrence_of_isCutPreserving` — every copy of a rule on a
  cycle receives an occurrence from a production of a rule of the rule's component.
* `Skeleton.card_le_sum_mult_component_of_isCutPreserving` — for a split of a rule on a cycle, the
  number of copies is at most the number of in-component occurrences.
* `Skeleton.natCard_reached_copies_le_of_isCutPreserving` — in particular the copies in the
  reach of the start are that few.

## Modeling decisions

* **Pricing coordinates only.** The carried base is read through the Diversity field, charge,
  solved charges and rows, all pricing-coordinate objects computed by the duplicated grammar's own
  pricing.
* **The raw duplicate.** Copies that no production references are kept; they carry their image's
  productions, so the carried base holds at them too.
* **Occurrences counted in the original grammar.** The in-component occurrences are the references
  to `A` in the productions of the rules of `A`'s component in `G`; a split names one copy per such
  reference, whichever copy the reference is read in.

## Scope

The copy bound counts all copies, reached or not, and so bounds the reached ones. It uses that the
self-assignment is a split; for a copy-aware self-assignment one in-component occurrence of a
production of `A` can name a different copy in each copy it is read in, and the bound is not
claimed. Nothing here treats a duplication that is not cut-preserving.

## Tags

duplication, split, cut-preserving, Diversity base, copies, component
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening SplitGrammar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A cut-preserving duplication carries the Diversity base.** Along the forgetting arrow of the
duplication of `A ≠ s` into the copies `F`, if the arrow is cut-preserving then every rule of the
duplicated grammar has the Diversity field of its image, the Diversity charge is the pulled-back
Diversity charge, the `solvedCharge` field of the Diversity base is matched to that of `G`
(every rule reads its image's value), and every production has the Diversity base row of its
image. -/
theorem duplicate_diversityBase_of_isCutPreserving (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hcut : (G.duplicationMerge A F featOut featSelf hs).IsCutPreserving) :
    (∀ R', (G.duplicate A F featOut featSelf).diversityExportVector R' =
      G.diversityExportVector (forgetCopies A F R')) ∧
    (G.duplicate A F featOut featSelf).diversityCharge =
      (G.duplicationMerge A F featOut featSelf hs).pullProdFun G.diversityCharge ∧
    (G.duplicate A F featOut featSelf).diversityBase.solvedCharge =
      (G.duplicationMerge A F featOut featSelf hs).tiedState
          G.diversityBase.solvedCharge ∧
    ∀ R' p', (G.duplicate A F featOut featSelf).diversityBase.rows R' p' =
      G.diversityBase.rows (forgetCopies A F R') p' := by
  have hbij : ∀ R', Function.Bijective ((G.duplicationMerge A F featOut featSelf hs).emap R') :=
    duplicationMerge_isBisimulation G A F featOut featSelf hs
  set μ := G.duplicationMerge A F featOut featSelf hs
  exact ⟨fun R' => congrFun (μ.diversityExportVector_tied_of_isCutPreserving hbij hcut) R',
    μ.diversityCharge_tied_of_isCutPreserving hbij hcut,
    μ.diversityBaseSolvedCharge_tied_of_isCutPreserving hbij hcut,
    fun R' p' => μ.diversityBaseRows_tied_of_isCutPreserving hbij hcut R' p'⟩

/-- **Every copy of a rule on a cycle is fed from its component.** Under a cut-preserving
duplication of a rule `A` that is not the start and whose component is not acyclic, every copy `k`
receives an occurrence of `A` from a production of a rule of the duplicated alphabet lying over a
rule of `A`'s component. -/
theorem exists_inComponent_occurrence_of_isCutPreserving (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hcyc : ¬ Condensation.IsAcyclicComponent G A)
    (hcut : (G.duplicationMerge A F featOut featSelf hs).IsCutPreserving) (k : F) :
    ∃ (R' : SplitRule V A F) (p : G.Production (forgetCopies A F R'))
      (x : Σ S : V, Fin (G.mult (forgetCopies A F R') p S)),
      forgetCopies A F R' ∈ Condensation.component G A ∧ x.1 = A ∧
        dupFeat G A featOut featSelf R' p x = k := by
  have hc : ∀ (R' : SplitRule V A F) (p : (G.duplicate A F featOut featSelf).Production R')
      (S' : SplitRule V A F), (G.duplicate A F featOut featSelf).mult R' p S' ≠ 0 →
      (S' ∈ Condensation.component (G.duplicate A F featOut featSelf) R' ↔
        forgetCopies A F S' ∈ Condensation.component G (forgetCopies A F R')) := hcut.2
  obtain ⟨T, ⟨p, hp⟩, hTA⟩ :=
    Relation.TransGen.head'_iff.mp (Condensation.reach_self_of_not_isAcyclicComponent G hcyc)
  have hTcomp : T ∈ Condensation.component G A := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hTA with h | h
    · rw [← h]
      exact Condensation.mem_component_self G A
    · exact (Condensation.mem_component_iff G A T).mpr (Or.inr ⟨.single ⟨p, hp⟩, h⟩)
  let x0 : Σ S : V, Fin (G.mult A p S) := ⟨T, ⟨0, Nat.pos_of_ne_zero hp⟩⟩
  let p' : (G.duplicate A F featOut featSelf).Production (Sum.inr k) := p
  have hS'ne : (G.duplicate A F featOut featSelf).mult (Sum.inr k) p'
      (dupLab G A featOut featSelf (Sum.inr k) p x0) ≠ 0 :=
    (Fintype.card_pos_iff.mpr ⟨⟨x0, rfl⟩⟩).ne'
  have hS'comp : dupLab G A featOut featSelf (Sum.inr k) p x0 ∈
      Condensation.component (G.duplicate A F featOut featSelf) (Sum.inr k) := by
    refine (hc _ p' _ hS'ne).mpr ?_
    rw [forgetCopies_dupLab G A featOut featSelf (Sum.inr k) p x0]
    exact hTcomp
  have hloop :
      Condensation.ReachByStep (G.duplicate A F featOut featSelf) (Sum.inr k) (Sum.inr k) := by
    rcases (Condensation.mem_component_iff _ _ _).mp hS'comp with h | ⟨_, h2⟩
    · exact .single ⟨p', by rwa [h] at hS'ne⟩
    · exact .head ⟨p', hS'ne⟩ h2
  obtain ⟨R'', hR'', ⟨q, hq⟩⟩ := Relation.TransGen.tail'_iff.mp hloop
  have hkR : (Sum.inr k : SplitRule V A F) ∈
      Condensation.component (G.duplicate A F featOut featSelf) R'' := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hR'' with h | h
    · rw [h]
      exact Condensation.mem_component_self _ _
    · exact (Condensation.mem_component_iff _ R'' _).mpr (Or.inr ⟨.single ⟨q, hq⟩, h⟩)
  have hAR : A ∈ Condensation.component G (forgetCopies A F R'') := (hc R'' q _ hq).mp hkR
  have hRA : forgetCopies A F R'' ∈ Condensation.component G A := by
    rw [Condensation.component_eq_of_mem G hAR]
    exact Condensation.mem_component_self G _
  have hq' : 0 < Fintype.card {x : Σ S : V, Fin (G.mult (forgetCopies A F R'') q S) //
      x.1 = A ∧ dupFeat G A featOut featSelf R'' q x = k} :=
    (duplicate_mult_inr G A featOut featSelf R'' q k) ▸ Nat.pos_of_ne_zero hq
  obtain ⟨⟨x, hx1, hx2⟩⟩ := Fintype.card_pos_iff.mp hq'
  exact ⟨R'', q, x, hRA, hx1, hx2⟩

/-- **On a cyclic component a cut-preserving split has few copies**: the number of copies is at most
the number of occurrences of the duplicated rule in the productions of the rules of its
component. -/
theorem card_le_sum_mult_component_of_isCutPreserving (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hsplit : G.IsSplit A featSelf) (hcyc : ¬ Condensation.IsAcyclicComponent G A)
    (hcut : (G.duplicationMerge A F featOut featSelf hs).IsCutPreserving) :
    Fintype.card F ≤ ∑ R ∈ Condensation.component G A, ∑ p : G.Production R, G.mult R p A := by
  classical
  let j0 : F := Classical.arbitrary F
  let Canon : SplitRule V A F → Prop := fun R' =>
    (∀ j, R' = Sum.inr j → j = j0) ∧ forgetCopies A F R' ∈ Condensation.component G A
  let O := Σ R' : {R' // Canon R'}, Σ p : G.Production (forgetCopies A F R'.1),
    {x : Σ S : V, Fin (G.mult (forgetCopies A F R'.1) p S) // x.1 = A}
  let f : O → F := fun o => dupFeat G A featOut featSelf o.1.1 o.2.1 o.2.2.1
  have hsurj : Function.Surjective f := by
    intro k
    obtain ⟨R'', q, x, hR, hx1, hx2⟩ :=
      exists_inComponent_occurrence_of_isCutPreserving G A hs F featOut featSelf hcyc hcut k
    cases R'' with
    | inl v => exact ⟨⟨⟨Sum.inl v, fun j h => absurd h Sum.inl_ne_inr, hR⟩, q, x, hx1⟩, hx2⟩
    | inr j =>
      exact ⟨⟨⟨Sum.inr j0, fun j' h => (Sum.inr.inj h).symm, hR⟩, q, x, hx1⟩,
        (hsplit q x j0 j).trans hx2⟩
  have hinj : Function.Injective fun R' : {R' // Canon R'} =>
      (⟨forgetCopies A F R'.1, R'.2.2⟩ : {R // R ∈ Condensation.component G A}) := by
    rintro ⟨R1, h1⟩ ⟨R2, h2⟩ h
    have h' : forgetCopies A F R1 = forgetCopies A F R2 := congrArg Subtype.val h
    refine Subtype.ext ?_
    cases R1 with
    | inl v =>
      cases R2 with
      | inl w => exact congrArg Sum.inl (Subtype.ext h')
      | inr j => exact absurd h' v.2
    | inr j =>
      cases R2 with
      | inl w => exact absurd h'.symm w.2
      | inr j' =>
        obtain rfl := h1.1 j rfl
        obtain rfl := h2.1 j' rfl
        rfl
  have hsurj' : Function.Surjective fun R' : {R' // Canon R'} =>
      (⟨forgetCopies A F R'.1, R'.2.2⟩ : {R // R ∈ Condensation.component G A}) := by
    rintro ⟨R, hR⟩
    by_cases h : R = A
    · subst h
      exact ⟨⟨Sum.inr j0, fun j' h => (Sum.inr.inj h).symm, hR⟩, rfl⟩
    · exact ⟨⟨Sum.inl ⟨R, h⟩, fun j h' => absurd h' Sum.inl_ne_inr, hR⟩, rfl⟩
  let e := Equiv.ofBijective _ ⟨hinj, hsurj'⟩
  have hcard : Fintype.card O = ∑ R ∈ Condensation.component G A, ∑ p : G.Production R, G.mult R p A
      := by
    simp only [O, Fintype.card_sigma, card_refAt]
    rw [← Finset.sum_coe_sort (Condensation.component G A)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  exact hcard ▸ Fintype.card_le_of_surjective f hsurj

/-- **On a cyclic component a cut-preserving split reaches few copies**: the number of copies in the
reach of the start is at most the number of occurrences of the duplicated rule in the productions
of the rules of its component. -/
theorem natCard_reached_copies_le_of_isCutPreserving (G : Skeleton V) {s : V} (A : V)
    (hs : s ≠ A) (F : Type*) [Fintype F] [DecidableEq F] [Nonempty F]
    (featOut : ∀ (R : V) (p : G.Production R), (Σ S : V, Fin (G.mult R p S)) → F)
    (featSelf : ∀ p : G.Production A, (Σ S : V, Fin (G.mult A p S)) → F → F)
    (hsplit : G.IsSplit A featSelf) (hcyc : ¬ Condensation.IsAcyclicComponent G A)
    (hcut : (G.duplicationMerge A F featOut featSelf hs).IsCutPreserving) :
    Nat.card {k : F //
        (Sum.inr k : SplitRule V A F) ∈
          (G.duplicate A F featOut featSelf).reachSet (dupStart A F hs)} ≤
      ∑ R ∈ Condensation.component G A, ∑ p : G.Production R, G.mult R p A :=
  (Finite.card_subtype_le _).trans (Nat.card_eq_fintype_card.trans_le
    (card_le_sum_mult_component_of_isCutPreserving G A hs F featOut featSelf hsplit hcyc hcut))

end Skeleton

end PricedGrammars
