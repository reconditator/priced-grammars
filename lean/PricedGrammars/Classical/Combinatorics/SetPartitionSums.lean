/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sums over the set partitions of a finite set

A set partition of a finite set `s` is read through its block set, the finset of its blocks (the
`parts` of a mathlib `Finpartition s`). This file gives the bijections that reorganise a sum over
the set partitions of a set: splitting off a subcollection of blocks, singling out one block,
following the block of a distinguished point, and relabelling the points along an injective map.

## Main definitions

* `SetPartition.blockSets s` — the block sets of the set partitions of `s`.
* `SetPartition.IsBlockSet s P` — `P` has no empty block, its distinct blocks are disjoint, and
  its blocks cover `s` exactly.

## Main results

* `SetPartition.mem_blockSets` — the block sets are exactly the finsets satisfying `IsBlockSet`.
* `SetPartition.sum_finpartition_eq` — a sum over `Finpartition s` of a function of the parts is
  a sum over `blockSets s`.
* `SetPartition.sum_blockSets_powerset` — pairs (set partition of `S`, subcollection of its blocks)
  are triples (subset `F ⊆ S`, set partition of `F`, set partition of `S \ F`).
* `SetPartition.sum_blockSets_sum_mem` — pairs (set partition, one of its blocks `E`) are pairs
  (nonempty `E ⊆ S`, set partition of `S \ E`).
* `SetPartition.sum_blockSets_insert` — for `a ∉ T`, a set partition of `insert a T` is the block
  `insert a E` of `a` (`E ⊆ T`) together with a set partition of `T \ E`.
* `SetPartition.sum_blockSets_map` — sums over set partitions are invariant under an injective
  relabelling of the points.
* `SetPartition.exists_eq_pair_of_mem_blockSets_of_le_card` — on `Fin k`, a set partition with
  at least two blocks, every block of size at least `j`, and `k < 3j` has exactly two blocks,
  `A` and its complement.
* `SetPartition.two_nsmul_sum_blockSets_eq_sum_powersetCard`,
  `SetPartition.sum_blockSets_eq_sum_powersetCard_of_odd` — for a function vanishing at the set
  partitions into two blocks or more that have a block of fewer than `j` points, on `2j` and on
  `2j + 1` points: the sum over the partitions into two blocks or more is a sum over the
  splittings `{A, Aᶜ}` with `A` of `j` points (on `2j` points, twice the former).

## Modeling decisions

* **Block sets, not partitions.** The sums are over `blockSets s`, a finset of finsets of finsets,
  so that the bijections are maps between finsets with no dependent proof fields;
  `sum_finpartition_eq` converts from the `Finpartition` form used elsewhere.
* **Counting.** The splittings of `2j` points into two halves are counted through the halves that
  contain a fixed point.
* **Points of any type.** The points form any type with decidable equality; only the statements on
  block sizes and on splittings into blocks, which are on `Fin k` (such as
  `exists_eq_pair_of_mem_blockSets_of_le_card`), ask for a finite type, and none asks for an order
  on the points.

## Scope

Only combinatorial reindexing is proved, plus the block-size statement on `Fin k` above and the
two sums that follow from it, on `2j` and `2j + 1` points. Nothing here counts the set partitions
of a set.

## Tags

set partition, block, finpartition, bijection, reindexing
-/

@[expose] public section

open scoped BigOperators

namespace SetPartition

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- **The block sets of the set partitions of `s`**: the finset of the `parts` of the mathlib
finite partitions (`Finpartition`) of `s`. -/
def blockSets (s : Finset ι) : Finset (Finset (Finset ι)) :=
  (Finset.univ : Finset (Finpartition s)).image Finpartition.parts

/-- **Being the block set of a set partition of `s`**: no empty block, distinct blocks disjoint,
and the blocks cover `s` exactly. -/
def IsBlockSet (s : Finset ι) (P : Finset (Finset ι)) : Prop :=
  ∅ ∉ P ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧ P.biUnion id = s

/-- The finite partition of `s` with a given block set. -/
def IsBlockSet.toFinpartition {s : Finset ι} {P : Finset (Finset ι)} (h : IsBlockSet s P) :
    Finpartition s where
  parts := P
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B hB C hC hBC => h.2.1 B hB C hC hBC
  sup_parts := by rw [Finset.sup_eq_biUnion]; exact h.2.2
  bot_notMem := h.1

/-- The parts of a finite partition form a block set. -/
lemma isBlockSet_parts {s : Finset ι} (π : Finpartition s) : IsBlockSet s π.parts :=
  ⟨π.bot_notMem, fun _ hB _ hC hBC => π.disjoint hB hC hBC,
    by rw [← Finset.sup_eq_biUnion]; exact π.sup_parts⟩

/-- The block sets of `s` are exactly the finsets that are block sets of `s`. -/
lemma mem_blockSets {s : Finset ι} {P : Finset (Finset ι)} :
    P ∈ blockSets s ↔ IsBlockSet s P := by
  constructor
  · intro h
    obtain ⟨π, -, rfl⟩ := Finset.mem_image.mp h
    exact isBlockSet_parts π
  · intro h
    exact Finset.mem_image.mpr ⟨h.toFinpartition, Finset.mem_univ _, rfl⟩

/-- A sum over the finite partitions of `s` of a function of the block set is the sum over the
block sets. -/
lemma sum_finpartition_eq {M : Type*} [AddCommMonoid M] (s : Finset ι)
    (F : Finset (Finset ι) → M) :
    ∑ π : Finpartition s, F π.parts = ∑ P ∈ blockSets s, F P := by
  rw [blockSets, Finset.sum_image fun π _ τ _ h => Finpartition.ext h]

namespace IsBlockSet

variable {s S F : Finset ι} {P D P₁ P₂ : Finset (Finset ι)}

/-- A block is contained in the partitioned set. -/
lemma subset_of_mem (h : IsBlockSet s P) {B : Finset ι} (hB : B ∈ P) : B ⊆ s := by
  rw [← h.2.2]; exact Finset.subset_biUnion_of_mem id hB

/-- A block is nonempty. -/
lemma nonempty_of_mem (h : IsBlockSet s P) {B : Finset ι} (hB : B ∈ P) : B.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hB' => h.1 (hB' ▸ hB)

/-- A subcollection of the blocks is a block set of its union. -/
lemma sub (h : IsBlockSet s P) (hD : D ⊆ P) : IsBlockSet (D.biUnion id) D :=
  ⟨fun h' => h.1 (hD h'), fun B hB C hC => h.2.1 B (hD hB) C (hD hC), rfl⟩

/-- The remaining blocks are a block set of the rest. -/
lemma sdiff (h : IsBlockSet s P) (hD : D ⊆ P) : IsBlockSet (s \ D.biUnion id) (P \ D) := by
  refine ⟨fun h' => h.1 (Finset.mem_sdiff.mp h').1,
    fun B hB C hC => h.2.1 B (Finset.mem_sdiff.mp hB).1 C (Finset.mem_sdiff.mp hC).1, ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_sdiff, id]
  constructor
  · rintro ⟨B, ⟨hBP, hBD⟩, hx⟩
    refine ⟨h.subset_of_mem hBP hx, ?_⟩
    rintro ⟨C, hCD, hxC⟩
    have hBC : B ≠ C := fun e => hBD (e ▸ hCD)
    exact Finset.disjoint_left.mp (h.2.1 B hBP C (hD hCD) hBC) hx hxC
  · rintro ⟨hxs, hxD⟩
    rw [← h.2.2] at hxs
    obtain ⟨B, hBP, hxB⟩ := Finset.mem_biUnion.mp hxs
    exact ⟨B, ⟨hBP, fun hBD => hxD ⟨B, hBD, hxB⟩⟩, hxB⟩

/-- Block sets of complementary pieces share no block. -/
lemma disjoint_of_compl (h₁ : IsBlockSet F P₁) (h₂ : IsBlockSet (S \ F) P₂) :
    Disjoint P₁ P₂ := by
  rw [Finset.disjoint_left]
  intro B hB₁ hB₂
  obtain ⟨x, hx⟩ := h₁.nonempty_of_mem hB₁
  exact (Finset.mem_sdiff.mp (h₂.subset_of_mem hB₂ hx)).2 (h₁.subset_of_mem hB₁ hx)

/-- Block sets of complementary pieces unite to a block set of the whole. -/
lemma union (hF : F ⊆ S) (h₁ : IsBlockSet F P₁) (h₂ : IsBlockSet (S \ F) P₂) :
    IsBlockSet S (P₁ ∪ P₂) := by
  refine ⟨fun h' => (Finset.mem_union.mp h').elim h₁.1 h₂.1, ?_, ?_⟩
  · intro B hB C hC hBC
    rcases Finset.mem_union.mp hB with hB | hB <;> rcases Finset.mem_union.mp hC with hC | hC
    · exact h₁.2.1 B hB C hC hBC
    · exact Finset.disjoint_of_subset_left (h₁.subset_of_mem hB)
        (Finset.disjoint_of_subset_right (h₂.subset_of_mem hC) Finset.disjoint_sdiff)
    · exact Finset.disjoint_of_subset_left (h₂.subset_of_mem hB)
        (Finset.disjoint_of_subset_right (h₁.subset_of_mem hC) Finset.sdiff_disjoint)
    · exact h₂.2.1 B hB C hC hBC
  · rw [Finset.union_biUnion, h₁.2.2, h₂.2.2, Finset.union_sdiff_of_subset hF]

end IsBlockSet

/-- **Splitting a set partition along a subcollection of its blocks.** Summing over the set
partitions `P` of `S` and the subcollections `D ⊆ P` is summing over the subsets `F ⊆ S`, a set
partition of `F` (the chosen blocks) and a set partition of `S \ F` (the other blocks). -/
theorem sum_blockSets_powerset {M : Type*} [AddCommMonoid M] (S : Finset ι)
    (G : Finset (Finset ι) → Finset (Finset ι) → M) :
    ∑ P ∈ blockSets S, ∑ D ∈ P.powerset, G D (P \ D) =
      ∑ F ∈ S.powerset, ∑ P₁ ∈ blockSets F, ∑ P₂ ∈ blockSets (S \ F), G P₁ P₂ := by
  calc ∑ P ∈ blockSets S, ∑ D ∈ P.powerset, G D (P \ D)
      = ∑ x ∈ (blockSets S).sigma fun P => P.powerset, G x.2 (x.1 \ x.2) := by
        rw [Finset.sum_sigma]
    _ = ∑ y ∈ S.powerset.sigma fun F => blockSets F ×ˢ blockSets (S \ F), G y.2.1 y.2.2 := ?_
    _ = _ := by
        rw [Finset.sum_sigma]
        simp_rw [Finset.sum_product]
  refine Finset.sum_nbij' (fun x => ⟨x.2.biUnion id, (x.2, x.1 \ x.2)⟩)
    (fun y => ⟨y.2.1 ∪ y.2.2, y.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, D⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset, mem_blockSets] at hx
    obtain ⟨hP, hD⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, mem_blockSets]
    refine ⟨?_, hP.sub hD, hP.sdiff hD⟩
    exact Finset.biUnion_subset.mpr fun B hB => hP.subset_of_mem (hD hB)
  · rintro ⟨F, P₁, P₂⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, mem_blockSets] at hy
    obtain ⟨hF, h₁, h₂⟩ := hy
    simp only [Finset.mem_sigma, Finset.mem_powerset, mem_blockSets]
    exact ⟨IsBlockSet.union hF h₁ h₂, Finset.subset_union_left⟩
  · rintro ⟨P, D⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hx
    simp only [Finset.union_sdiff_of_subset hx.2]
  · rintro ⟨F, P₁, P₂⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product, mem_blockSets] at hy
    obtain ⟨hF, h₁, h₂⟩ := hy
    simp only [h₁.2.2, Finset.union_sdiff_cancel_left (h₁.disjoint_of_compl h₂)]
  · intro x _
    rfl

/-- The empty set has exactly one set partition, with no block. -/
@[simp]
lemma blockSets_empty : blockSets (∅ : Finset ι) = {∅} := by
  ext P
  rw [mem_blockSets, Finset.mem_singleton]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro B hB
    obtain ⟨x, hx⟩ := h.nonempty_of_mem hB
    exact Finset.notMem_empty x (h.subset_of_mem hB hx)
  · rintro rfl
    exact ⟨Finset.notMem_empty _, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩

/-- A set partition with a single block is the one-block partition of a nonempty set. -/
lemma mem_blockSets_card_one {F : Finset ι} {P : Finset (Finset ι)} :
    (P ∈ blockSets F ∧ P.card = 1) ↔ (F.Nonempty ∧ P = {F}) := by
  rw [mem_blockSets]
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp hc
    have hB : B = F := by rw [← h.2.2, Finset.singleton_biUnion, id]
    subst hB
    exact ⟨h.nonempty_of_mem (Finset.mem_singleton_self _), rfl⟩
  · rintro ⟨hF, rfl⟩
    refine ⟨⟨?_, ?_, ?_⟩, Finset.card_singleton _⟩
    · rw [Finset.mem_singleton]
      exact fun h => Finset.nonempty_iff_ne_empty.mp hF h.symm
    · intro B hB C hC hBC
      rw [Finset.mem_singleton] at hB hC
      exact absurd (hB.trans hC.symm) hBC
    · rw [Finset.singleton_biUnion, id]

/-- **Singling out one block.** Summing over the set partitions `P` of `S` and a block `E ∈ P` is
summing over the nonempty subsets `E ⊆ S` and a set partition of `S \ E` (the other blocks). -/
theorem sum_blockSets_sum_mem {M : Type*} [AddCommMonoid M] (S : Finset ι)
    (G : Finset ι → Finset (Finset ι) → M) :
    ∑ P ∈ blockSets S, ∑ E ∈ P, G E (P.erase E) =
      ∑ E ∈ S.powerset.filter (·.Nonempty), ∑ P' ∈ blockSets (S \ E), G E P' := by
  have h := sum_blockSets_powerset S
    (fun D R => if D.card = 1 then G (D.biUnion id) R else 0)
  have hL : ∀ P : Finset (Finset ι),
      ∑ D ∈ P.powerset, (if D.card = 1 then G (D.biUnion id) (P \ D) else 0)
        = ∑ E ∈ P, G E (P.erase E) := by
    intro P
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.powersetCard_one,
      Finset.sum_map]
    refine Finset.sum_congr rfl fun E _ => ?_
    simp [Finset.sdiff_singleton_eq_erase]
  have hR : ∀ F : Finset ι,
      ∑ P₁ ∈ blockSets F, ∑ P₂ ∈ blockSets (S \ F),
          (if P₁.card = 1 then G (P₁.biUnion id) P₂ else 0)
        = if F.Nonempty then ∑ P' ∈ blockSets (S \ F), G F P' else 0 := by
    intro F
    have : ∀ P₁ ∈ blockSets F, ∑ P₂ ∈ blockSets (S \ F),
        (if P₁.card = 1 then G (P₁.biUnion id) P₂ else 0)
          = if P₁.card = 1 then ∑ P' ∈ blockSets (S \ F), G F P' else 0 := by
      intro P₁ hP₁
      rw [(mem_blockSets.mp hP₁).2.2]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
    split_ifs with hF
    · have hfil : (blockSets F).filter (fun P₁ => P₁.card = 1) = {{F}} := by
        ext P
        rw [Finset.mem_filter, mem_blockSets_card_one, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨hF, h⟩⟩
      rw [hfil, Finset.sum_singleton]
    · have hfil : (blockSets F).filter (fun P₁ => P₁.card = 1) = ∅ := by
        ext P
        rw [Finset.mem_filter, mem_blockSets_card_one]
        simp [hF]
      rw [hfil, Finset.sum_empty]
  simp only [hL] at h
  rw [h, Finset.sum_congr rfl fun F _ => hR F, Finset.sum_filter]

/-- Exactly one block of a set partition contains a given point of the set. -/
lemma filter_mem_eq_singleton {S : Finset ι} {P : Finset (Finset ι)} (hP : IsBlockSet S P)
    {a : ι} (ha : a ∈ S) : ∃ E ∈ P, a ∈ E ∧ P.filter (a ∈ ·) = {E} := by
  rw [← hP.2.2] at ha
  obtain ⟨E, hE, haE⟩ := Finset.mem_biUnion.mp ha
  refine ⟨E, hE, haE, ?_⟩
  ext C
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hC, haC⟩
    by_contra hCE
    exact Finset.disjoint_left.mp (hP.2.1 C hC E hE hCE) haC haE
  · rintro rfl
    exact ⟨hE, haE⟩

/-- **The block of a distinguished point.** For `a ∉ T`, summing over the set partitions of
`insert a T` is summing over the subsets `E ⊆ T` (the block of `a` is `insert a E`) and a set
partition of `T \ E` (the other blocks). -/
theorem sum_blockSets_insert {M : Type*} [AddCommMonoid M] {a : ι} {T : Finset ι} (ha : a ∉ T)
    (F : Finset (Finset ι) → M) :
    ∑ P ∈ blockSets (insert a T), F P =
      ∑ E ∈ T.powerset, ∑ P' ∈ blockSets (T \ E), F (insert (insert a E) P') := by
  have h1 : ∀ P ∈ blockSets (insert a T),
      F P = ∑ E ∈ P, if a ∈ E then F (insert E (P.erase E)) else 0 := by
    intro P hP
    obtain ⟨E, hE, _, hfil⟩ :=
      filter_mem_eq_singleton (mem_blockSets.mp hP) (Finset.mem_insert_self a T)
    rw [← Finset.sum_filter, hfil, Finset.sum_singleton, Finset.insert_erase hE]
  have hm := sum_blockSets_sum_mem (insert a T)
    (fun E R => if a ∈ E then F (insert E R) else 0)
  rw [Finset.sum_congr rfl h1, hm]
  have h2 : ∀ E ∈ (insert a T).powerset.filter (·.Nonempty),
      ∑ P' ∈ blockSets (insert a T \ E), (if a ∈ E then F (insert E P') else 0)
        = if a ∈ E then ∑ P' ∈ blockSets (insert a T \ E), F (insert E P') else 0 := by
    intro E _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun E => E.erase a) (fun E => insert a E) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨hxa, hxE⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (hE.1.1 hxE)).resolve_left hxa
  · intro E hE
    rw [Finset.mem_powerset] at hE
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨⟨Finset.insert_subset_insert a hE, Finset.insert_nonempty a E⟩,
      Finset.mem_insert_self a E⟩
  · intro E hE
    simp only [Finset.mem_filter] at hE
    exact Finset.insert_erase hE.2
  · intro E hE
    rw [Finset.mem_powerset] at hE
    exact Finset.erase_insert fun h => ha (hE h)
  · intro E hE
    simp only [Finset.mem_filter] at hE
    have hEq : insert a T \ E = T \ E.erase a := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hx | hx, hxE⟩
        · exact absurd (hx ▸ hE.2) hxE
        · exact ⟨hx, fun h => hxE h.2⟩
      · rintro ⟨hx, hxE⟩
        refine ⟨Or.inr hx, fun h => hxE ⟨?_, h⟩⟩
        rintro rfl
        exact ha hx
    rw [hEq, Finset.insert_erase hE.2]

section Map

variable {κ : Type*} [DecidableEq κ]

/-- The union of the images of the blocks is the image of the union. -/
lemma biUnion_map_mapEmbedding (e : ι ↪ κ) (P : Finset (Finset ι)) :
    (P.map (Finset.mapEmbedding e).toEmbedding).biUnion id = (P.biUnion id).map e := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply, id_eq, exists_exists_and_eq_and]
  constructor
  · rintro ⟨B, hB, y, hy, rfl⟩
    exact ⟨y, ⟨B, hB, hy⟩, rfl⟩
  · rintro ⟨y, ⟨B, hB, hy⟩, rfl⟩
    exact ⟨B, hB, y, hy, rfl⟩

/-- Being a block set is invariant under an injective relabelling of the points. -/
lemma isBlockSet_map_iff (e : ι ↪ κ) {s : Finset ι} {P : Finset (Finset ι)} :
    IsBlockSet (s.map e) (P.map (Finset.mapEmbedding e).toEmbedding) ↔ IsBlockSet s P := by
  unfold IsBlockSet
  rw [biUnion_map_mapEmbedding, (Finset.map_injective e).eq_iff]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [← Finset.map_empty e]
    have := Finset.mem_map' (Finset.mapEmbedding e).toEmbedding (a := (∅ : Finset ι)) (s := P)
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at this
    rw [this]
  · simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Finset.disjoint_map,
      (Finset.map_injective e).ne_iff]

/-- The block sets of the image of `s` are the images of the block sets of `s`. -/
lemma blockSets_map (e : ι ↪ κ) (s : Finset ι) :
    blockSets (s.map e) =
      (blockSets s).image fun P => P.map (Finset.mapEmbedding e).toEmbedding := by
  ext P'
  rw [Finset.mem_image]
  have hback : ∀ P' ∈ blockSets (s.map e),
      (P'.image fun B => B.preimage e e.injective.injOn).map
        (Finset.mapEmbedding e).toEmbedding = P' := by
    intro P' hP'
    rw [Finset.map_eq_image, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := P')]
    refine Finset.image_congr fun B hB => ?_
    obtain ⟨u, -, rfl⟩ := Finset.subset_map_iff.mp ((mem_blockSets.mp hP').subset_of_mem hB)
    simp [Finset.preimage_map]
  constructor
  · intro hP'
    refine ⟨P'.image fun B => B.preimage e e.injective.injOn, ?_, hback P' hP'⟩
    rw [mem_blockSets, ← isBlockSet_map_iff e, hback P' hP']
    exact mem_blockSets.mp hP'
  · rintro ⟨P, hP, rfl⟩
    rw [mem_blockSets, isBlockSet_map_iff]
    exact mem_blockSets.mp hP

/-- **Relabelling a sum over set partitions** along an injective map of the points. -/
lemma sum_blockSets_map {M : Type*} [AddCommMonoid M] (e : ι ↪ κ) (s : Finset ι)
    (F : Finset (Finset κ) → M) :
    ∑ P ∈ blockSets (s.map e), F P =
      ∑ P ∈ blockSets s, F (P.map (Finset.mapEmbedding e).toEmbedding) := by
  rw [blockSets_map, Finset.sum_image fun P _ Q _ h => Finset.map_injective _ h]

end Map

open SetPartition in
/-- The block sizes of a set partition of `Fin k` add up to `k`. -/
lemma sum_card_of_mem_blockSets {k : ℕ} {P : Finset (Finset (Fin k))}
    (hP : P ∈ SetPartition.blockSets Finset.univ) : ∑ B ∈ P, B.card = k :=
    by
  have hb := mem_blockSets.mp hP
  have h := Finset.card_biUnion (s := P) (t := id) fun B hB C hC hBC => hb.2.1 B hB C hC hBC
  rw [hb.2.2, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

open SetPartition in
/-- A nonempty proper subset and its complement form a set partition into two blocks. -/
lemma pair_compl_mem_blockSets {k : ℕ} {A : Finset (Fin k)} (hA : A.Nonempty)
    (hAc : (Finset.univ \ A).Nonempty) : {A, Finset.univ \ A} ∈
    SetPartition.blockSets Finset.univ ∧ A ≠ Finset.univ \ A := by
  have hne : A ≠ Finset.univ \ A := fun h => by
    obtain ⟨a, ha⟩ := hA
    have ha' := ha
    rw [h] at ha'
    exact (Finset.mem_sdiff.mp ha').2 ha
  refine ⟨mem_blockSets.mpr ⟨?_, ?_, ?_⟩, hne⟩
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hA.ne_empty h.symm
    · exact hAc.ne_empty (Finset.mem_singleton.mp h).symm
  · intro B hB C hC hBC
    rcases Finset.mem_insert.mp hB with rfl | hB <;>
      rcases Finset.mem_insert.mp hC with rfl | hC
    · exact absurd rfl hBC
    · rw [Finset.mem_singleton.mp hC]
      exact Finset.disjoint_sdiff
    · rw [Finset.mem_singleton.mp hB]
      exact Finset.sdiff_disjoint
    · rw [Finset.mem_singleton.mp hB, Finset.mem_singleton.mp hC] at hBC
      exact absurd rfl hBC
  · simp [Finset.biUnion_insert, Finset.union_sdiff_of_subset (Finset.subset_univ A)]

open SetPartition in
/-- **Few large blocks.** A set partition of `k < 3j` points into at least two blocks, all of at
least `j` points, is a block and its complement. -/
theorem exists_eq_pair_of_mem_blockSets_of_le_card {k j : ℕ}
    {P : Finset (Finset (Fin k))}
    (hP : P ∈ SetPartition.blockSets Finset.univ) (hcard : (2 : ℕ) ≤ P.card)
    (hj : ∀ B ∈ P, j ≤ B.card) (hk : k < (3 : ℕ) * j) : ∃ A ∈ P, P = {A, Finset.univ \ A} := by
  have hb := mem_blockSets.mp hP
  have hsum := sum_card_of_mem_blockSets hP
  have hle : P.card * j ≤ k := by
    have h := Finset.card_nsmul_le_sum P Finset.card j hj
    rw [smul_eq_mul, hsum] at h
    exact h
  have h2 : P.card = 2 := by
    by_contra hne
    have h3 : 3 ≤ P.card := by omega
    have : 3 * j ≤ P.card * j := Nat.mul_le_mul_right j h3
    omega
  obtain ⟨x, z, hxz, rfl⟩ := Finset.card_eq_two.mp h2
  have hdisj : Disjoint x z := hb.2.1 x (by simp) z (by simp) hxz
  have hcover : x ∪ z = Finset.univ := by
    have := hb.2.2
    simpa [Finset.biUnion_insert] using this
  have hz : z = Finset.univ \ x := by
    rw [← hcover, Finset.union_sdiff_left, hdisj.symm.sdiff_eq_left]
  exact ⟨x, by simp, by rw [← hz]⟩

/-- A function on set partitions of `k` points, `2j ≤ k ≤ 2j + 1` and `k < 3j`, that vanishes
at every partition into two blocks or more with a block of fewer than `j` points, has the same
sum over the partitions into two blocks or more as over the splittings `{A, Aᶜ}` indexed by a
family `s` of `j`-point sets that names each such splitting once. -/
private theorem sum_blockSets_eq_sum_pair_compl {M : Type*} [AddCommMonoid M]
    {k j : ℕ} (h1 : 2 * j ≤ k) (h2 : k ≤ 2 * j + 1) (h3 : k < 3 * j)
    (f : Finset (Finset (Fin k)) → M)
    (hf : ∀ P ∈ SetPartition.blockSets (Finset.univ : Finset (Fin k)), 2 ≤ P.card →
      (∃ B ∈ P, B.card < j) → f P = 0)
    (s : Finset (Finset (Fin k))) (hs : ∀ A ∈ s, A.card = j)
    (hcover : ∀ A : Finset (Fin k), A.card = j →
      ∃ A' ∈ s, ({A', Finset.univ \ A'} : Finset (Finset (Fin k))) = {A, Finset.univ \ A})
    (hinj : Set.InjOn (fun A => ({A, Finset.univ \ A} : Finset (Finset (Fin k)))) s) :
    ∑ P ∈ (SetPartition.blockSets (Finset.univ : Finset (Fin k))).filter (fun P => 2 ≤ P.card),
      f P = ∑ A ∈ s, f {A, Finset.univ \ A} := by
  have hcompl : ∀ A : Finset (Fin k), (Finset.univ \ A).card = k - A.card := fun A => by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  have hsub : s.image (fun A => ({A, Finset.univ \ A} : Finset (Finset (Fin k)))) ⊆
      (SetPartition.blockSets (Finset.univ : Finset (Fin k))).filter (fun P => 2 ≤ P.card) := by
    intro P hP
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    have hA2 := hs A hA
    have h := SetPartition.pair_compl_mem_blockSets
      (Finset.card_pos.mp (by omega : 0 < A.card))
      (Finset.card_pos.mp (by rw [hcompl]; omega : 0 < (Finset.univ \ A).card))
    exact Finset.mem_filter.mpr ⟨h.1, by rw [Finset.card_pair h.2]⟩
  rw [← Finset.sum_subset hsub, Finset.sum_image hinj]
  intro P hP hnot
  obtain ⟨hPb, hcard⟩ := Finset.mem_filter.mp hP
  refine hf P hPb hcard ?_
  by_contra hall
  push Not at hall
  obtain ⟨A, -, rfl⟩ :=
    SetPartition.exists_eq_pair_of_mem_blockSets_of_le_card hPb hcard hall h3
  have hne : A ≠ Finset.univ \ A := by
    intro h
    rw [← h, Finset.pair_eq_singleton, Finset.card_singleton] at hcard
    omega
  have hsum := SetPartition.sum_card_of_mem_blockSets hPb
  rw [Finset.sum_pair hne] at hsum
  have hA1 := hall A (by simp)
  have hA2 := hall (Finset.univ \ A) (by simp)
  rcases (by omega : A.card = j ∨ (Finset.univ \ A).card = j) with hA | hA
  · obtain ⟨A', hA', e⟩ := hcover A hA
    exact hnot (Finset.mem_image.mpr ⟨A', hA', e⟩)
  · obtain ⟨A', hA', e⟩ := hcover _ hA
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A), Finset.pair_comm (Finset.univ \ A)] at e
    exact hnot (Finset.mem_image.mpr ⟨A', hA', e⟩)

/-- **Splittings of `2j` points into two halves.** `j ≥ 1`, and `f` vanishes at every set
partition of `2j` points into two blocks or more with a block of fewer than `j` points. Then twice
the sum of `f` over the partitions into two blocks or more is the sum of `f {A, Aᶜ}` over the
`j`-point sets `A`. -/
theorem two_nsmul_sum_blockSets_eq_sum_powersetCard {M : Type*}
    [AddCommMonoid M] {j : ℕ} (hj : 1 ≤ j) (f : Finset (Finset (Fin (2 * j))) → M)
    (hf : ∀ P ∈ SetPartition.blockSets (Finset.univ : Finset (Fin (2 * j))), 2 ≤ P.card →
      (∃ B ∈ P, B.card < j) → f P = 0) :
    2 • ∑ P ∈ (SetPartition.blockSets (Finset.univ : Finset (Fin (2 * j)))).filter
        (fun P => 2 ≤ P.card), f P =
      ∑ A ∈ Finset.powersetCard j (Finset.univ : Finset (Fin (2 * j))), f {A, Finset.univ \ A} := by
  -- each splitting is named once by the half that contains `0`
  set z : Fin (2 * j) := ⟨0, by omega⟩ with hz
  set s0 := (Finset.powersetCard j (Finset.univ : Finset (Fin (2 * j)))).filter (z ∈ ·) with hs0
  set s1 := (Finset.powersetCard j (Finset.univ : Finset (Fin (2 * j)))).filter (z ∉ ·) with hs1
  have hcompl : ∀ A : Finset (Fin (2 * j)), A.card = j → (Finset.univ \ A).card = j :=
    fun A hA => by
      rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hA]
      omega
  have hinj : Set.InjOn (fun A => ({A, Finset.univ \ A} : Finset (Finset (Fin (2 * j)))))
      (s0 : Set (Finset (Fin (2 * j)))) := by
    intro A hA A' hA' h
    have hzA := (Finset.mem_filter.mp hA).2
    have hzA' := (Finset.mem_filter.mp hA').2
    have hmem : A ∈ ({A', Finset.univ \ A'} : Finset (Finset (Fin (2 * j)))) := by
      simp only at h
      rw [← h]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h' | h'
    · exact h'
    · rw [Finset.mem_singleton.mp h'] at hzA
      exact absurd hzA' (Finset.mem_sdiff.mp hzA).2
  have h0 := SetPartition.sum_blockSets_eq_sum_pair_compl (k := 2 * j) (j := j) le_rfl (by omega)
    (by omega) f hf s0 (fun A hA => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2)
    (fun A hA => by
      by_cases hzA : z ∈ A
      · exact ⟨A, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩, hzA⟩, rfl⟩
      · refine ⟨Finset.univ \ A, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcompl A hA⟩, by simpa using hzA⟩, ?_⟩
        rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A), Finset.pair_comm]) hinj
  have heq : ∑ A ∈ s1, f {A, Finset.univ \ A} = ∑ A ∈ s0, f {A, Finset.univ \ A} := by
    refine Finset.sum_nbij' (fun A => Finset.univ \ A) (fun A => Finset.univ \ A)
      (fun A hA => ?_) (fun A hA => ?_) (fun A _ => Finset.sdiff_sdiff_eq_self
      (Finset.subset_univ A)) (fun A _ => Finset.sdiff_sdiff_eq_self (Finset.subset_univ A))
      (fun A _ => by rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A), Finset.pair_comm])
    all_goals
      have hA' := Finset.mem_filter.mp hA
      have hA2 := (Finset.mem_powersetCard.mp hA'.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hcompl A hA2⟩, by simpa using hA'.2⟩
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard j Finset.univ) (z ∈ ·), ← hs0,
    ← hs1, heq, h0, two_nsmul]

/-- **Splittings of `2j + 1` points into `j` and `j + 1`.** `j ≥ 2`, and `f` vanishes at every set
partition of `2j + 1` points into two blocks or more with a block of fewer than `j` points. Then
the sum of `f` over the partitions into two blocks or more is the sum of `f {A, Aᶜ}` over the
`j`-point sets `A`. -/
theorem sum_blockSets_eq_sum_powersetCard_of_odd {M : Type*} [AddCommMonoid M]
    {j : ℕ} (hj : 2 ≤ j) (f : Finset (Finset (Fin (2 * j + 1))) → M)
    (hf : ∀ P ∈ SetPartition.blockSets (Finset.univ : Finset (Fin (2 * j + 1))), 2 ≤ P.card →
      (∃ B ∈ P, B.card < j) → f P = 0) :
    ∑ P ∈ (SetPartition.blockSets (Finset.univ : Finset (Fin (2 * j + 1)))).filter
        (fun P => 2 ≤ P.card), f P =
      ∑ A ∈ Finset.powersetCard j (Finset.univ : Finset (Fin (2 * j + 1))),
        f {A, Finset.univ \ A} := by
  refine SetPartition.sum_blockSets_eq_sum_pair_compl (by omega) le_rfl (by omega) f hf _
    (fun A hA => (Finset.mem_powersetCard.mp hA).2)
    (fun A hA => ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hA⟩, rfl⟩) ?_
  intro A hA A' hA' h
  have hA2 := (Finset.mem_powersetCard.mp hA).2
  have hA'2 := (Finset.mem_powersetCard.mp hA').2
  have hmem : A ∈ ({A', Finset.univ \ A'} : Finset (Finset (Fin (2 * j + 1)))) := by
    simp only at h
    rw [← h]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h' | h'
  · exact h'
  · have h3 : (Finset.univ \ A').card = j + 1 := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hA'2]
      omega
    rw [← Finset.mem_singleton.mp h', hA2] at h3
    omega

end SetPartition
