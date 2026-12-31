/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Aesop
public import Mathlib.Data.Finite.Defs
public import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Lattice

/-!
# A positive lower bound for a positive function on a finite type

Finitely many positive values of a densely ordered type without a greatest element lie above one
positive value.

## Main results

* `Finite.exists_pos_lt_of_forall_pos` — a positive function on a finite type lies above some
  positive value.
* `Finite.exists_pos_le_of_forall_pos` — the same with `≤` in place of `<`.

## Modeling decisions

* The values lie in any linear order with a zero that is dense and has no greatest element, so
  that the statement holds on an empty index type too.

## Scope

* Only finite index types; the bound is not claimed to be the minimum.

## Tags

finite type, positive function, lower bound
-/

@[expose] public section

/-- A positive function on a finite type lies above some positive value. -/
theorem Finite.exists_pos_lt_of_forall_pos {ι α : Type*} [Finite ι] [LinearOrder α] [Zero α]
    [DenselyOrdered α] [NoMaxOrder α] {f : ι → α} (hf : ∀ i, 0 < f i) :
    ∃ a, 0 < a ∧ ∀ i, a < f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · obtain ⟨a, ha⟩ := exists_gt (0 : α)
    exact ⟨a, ha, fun i => (h.false i).elim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    obtain ⟨a, ha, ha'⟩ := exists_between (hf i)
    exact ⟨a, ha, fun j => ha'.trans_le (hi j)⟩

/-- A positive function on a finite type, with values in a dense linear order with no greatest
element, is bounded below by some positive value. -/
theorem Finite.exists_pos_le_of_forall_pos {ι α : Type*} [Finite ι] [LinearOrder α] [Zero α]
    [DenselyOrdered α] [NoMaxOrder α] {f : ι → α} (hf : ∀ i, 0 < f i) :
    ∃ a, 0 < a ∧ ∀ i, a ≤ f i :=
  (exists_pos_lt_of_forall_pos hf).imp fun _ h => ⟨h.1, fun i => (h.2 i).le⟩
