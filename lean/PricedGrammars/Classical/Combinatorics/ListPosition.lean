/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.List.Pi
import Mathlib.Algebra.Group.Action.Defs

/-!
# Positions in lists

Three facts about `List.idxOf` and `List.pi`: an injective map preserves positions; the position
of an element of one block of a concatenation `l.flatMap f`, which lies in no other block, is the
total length of the earlier blocks plus its position in its block; and the length of a dependent
product of lists is the product of the lengths.

## Main results

* `List.idxOf_map_of_injective`, `List.idxOf_flatMap_of_mem`,
  `List.length_pi`.

## Modeling decisions

* Positions are `List.idxOf` with a lawful `BEq`; the earlier blocks in
  `List.idxOf_flatMap_of_mem` are those taken by `List.takeWhile` on a test that holds
  exactly away from the block's index.

## Scope

* The concatenation statement assumes the element lies in exactly one block (among the indices of
  `l`); a repeated element is not treated.

## Tags

list, index, position, flatMap, dependent product
-/

@[expose] public section

namespace List

/-- **The position in a concatenation of blocks.** If `x` lies in the block `f a` and in no other
block of `l`, its position in `l.flatMap f` is the total length of the blocks listed before `a`
(those taken by any test `q` that holds exactly away from `a`) plus its position in `f a`. -/
theorem idxOf_flatMap_of_mem {α : Type*} {β : Type*} [BEq β] [LawfulBEq β] (l : List α)
    (f : α → List β) (q : α → Bool) {a : α} {x : β} (ha : a ∈ l)
    (hq : ∀ b ∈ l, q b = Bool.true ↔ b ≠ a) (hx : x ∈ f a) (huniq : ∀ b ∈ l, x ∈ f b → b = a) :
    List.idxOf x (List.flatMap f l) = (List.map (fun b ↦ (f b).length) (List.takeWhile q l)).sum +
    List.idxOf x (f a) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.flatMap_cons]
    by_cases hb : b = a
    · subst hb
      have hqb : ¬ q b = true := fun h => (hq b List.mem_cons_self).mp h rfl
      rw [List.takeWhile_cons_of_neg hqb, List.idxOf_append_of_mem hx]
      simp
    · have hqb : q b = true := (hq b List.mem_cons_self).mpr hb
      have hxb : x ∉ f b := fun h => hb (huniq b List.mem_cons_self h)
      have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hb)
      rw [List.takeWhile_cons_of_pos hqb, List.idxOf_append_of_notMem hxb,
        ih ha' (fun c hc => hq c (List.mem_cons_of_mem _ hc))
          (fun c hc => huniq c (List.mem_cons_of_mem _ hc))]
      simp [add_assoc]

/-- **An injective map preserves positions**: the position of `F y` in `l.map F` is the position
of `y` in `l`. -/
theorem idxOf_map_of_injective {α : Type*} {β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {F : α → β} (hF : Function.Injective F) (l : List α) {y : α} {x : β} (hxy : F y = x) :
    List.idxOf x (List.map F l) = List.idxOf y l := by
  subst hxy
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : b = y
    · subst h
      simp
    · rw [beq_false_of_ne h, beq_false_of_ne (hF.ne h)]

/-- **The length of a dependent product of lists** is the product of the sizes. -/
theorem length_pi {ι : Type*} [DecidableEq ι] {α : ι → Type*} (l : List ι)
    (fs : (i : ι) → List (α i)) : (l.pi fs).length = (List.map (fun i ↦ (fs i).length) l).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.pi_cons, List.length_flatMap, List.map_cons, List.prod_cons]
    simp only [List.length_map, ih]
    rw [List.map_const', List.sum_replicate, smul_eq_mul]

end List
