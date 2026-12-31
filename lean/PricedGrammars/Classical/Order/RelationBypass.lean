/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Logic.Relation

/-!
# Paths around a bypassed edge

Let `r`, `r'` be relations such that every `r`-edge is an `r'`-edge except possibly one edge
`a → b`, and every `r`-edge out of `b` is an `r'`-edge out of `a`. Then an `r`-path either is an
`r'`-path or ends at `b` right after an `r'`-path to `a`.

## Main results

* `Relation.reflTransGen_or_of_bypass` — the statement for reflexive-transitive closures.
* `Relation.transGen_or_of_bypass` — for a nonempty `r`-path the `r'`-path of the first case is
  nonempty.

## Modeling decisions

* **Paths are closures.** A path is `Relation.ReflTransGen` (possibly empty) or
  `Relation.TransGen` (nonempty), as in Mathlib.

## Scope

One bypassed edge only; no statement about several edges or about the lengths of the paths.

## Tags

relation, transitive closure, path
-/

@[expose] public section

namespace Relation

/-- **Paths around a bypassed edge.** If every `r`-edge is an `r'`-edge except possibly the edge
`a → b`, and every `r`-edge out of `b` is an `r'`-edge out of `a`, then an `r`-path is an
`r'`-path, or it ends with the edge `a → b` after an `r'`-path to `a`. -/
theorem reflTransGen_or_of_bypass {α : Type*} {r r' : α → α → Prop} {a b : α}
    (h1 : ∀ (u w : α), r u w → r' u w ∨ u = a ∧ w = b) (h2 : ∀ (w : α), r b w → r' a w) {u w : α}
    (h : Relation.ReflTransGen r u w) : Relation.ReflTransGen r' u w ∨ Relation.ReflTransGen r' u a
    ∧ w = b := by
  induction h with
  | refl => exact Or.inl ReflTransGen.refl
  | @tail v w _ hvw ih =>
    rcases ih with ih | ⟨ih, rfl⟩
    · rcases h1 v w hvw with h | ⟨rfl, rfl⟩
      · exact Or.inl (ih.tail h)
      · exact Or.inr ⟨ih, rfl⟩
    · exact Or.inl (ih.tail (h2 w hvw))

/-- **Nonempty paths around a bypassed edge** (`reflTransGen_or_of_bypass` for a nonempty
`r`-path, which then gives a nonempty `r'`-path in the first case). -/
theorem transGen_or_of_bypass {α : Type*} {r r' : α → α → Prop} {a b : α}
    (h1 : ∀ (u w : α), r u w → r' u w ∨ u = a ∧ w = b) (h2 : ∀ (w : α), r b w → r' a w) {u w : α}
    (h : Relation.TransGen r u w) : Relation.TransGen r' u w ∨ Relation.ReflTransGen r' u a ∧ w = b
        :=
    by
  obtain ⟨v, huv, hvw⟩ := TransGen.tail'_iff.1 h
  rcases reflTransGen_or_of_bypass h1 h2 huv with huv | ⟨hua, rfl⟩
  · rcases h1 v w hvw with h | ⟨rfl, rfl⟩
    · exact Or.inl (TransGen.tail' huv h)
    · exact Or.inr ⟨huv, rfl⟩
  · exact Or.inl (TransGen.tail' hua (h2 w hvw))

end Relation
