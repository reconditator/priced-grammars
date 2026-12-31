/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainRuns

/-!
# A binary tree read depth first

Read the nodes of a binary tree depth first: a node before the nodes below it, and the first subtree
before the second. A node is reached by the reading when only finitely many nodes come before it.
The reading is finite exactly when the tree is, and it never leaves an infinite first subtree.

## Main results

* `RecursiveMarkovChain.VertexTree.finite_setOf_isRead_iff` — the reading is finite exactly when the
  tree is, for a tree in which every node has its parent.
* `RecursiveMarkovChain.VertexTree.not_isRead_of_infinite_first` — nothing of a second subtree is
  read after an infinite first one.

## Modeling decisions

* A tree is `RecursiveMarkovChain.VertexTree`, a label or none at every binary address, `false` the
  first child. Depth first is the lexicographic order of the addresses, a prefix before its
  extensions.

## Scope

* No law is read. The first theorem asks that a node have its parent in the tree; the second asks
  nothing.

## Tags

binary tree, depth first, recursive Markov chain, run
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace RecursiveMarkovChain

namespace VertexTree

variable {V : Type*}

/-- **A node read depth first**: a node of the tree that finitely many nodes precede in the
lexicographic order of the addresses. -/
def IsRead (t : VertexTree V) (u : List Bool) : Prop :=
  t u ≠ none ∧ {w | t w ≠ none ∧ w < u}.Finite

/-- In an infinite tree in which every node has its parent the reading reaches a node at every
depth: at each level it follows the first child whose subtree is infinite. -/
theorem exists_isRead_length_eq (n : ℕ) : ∀ t : VertexTree V,
    (∀ u b, t (u ++ [b]) ≠ none → t u ≠ none) → {u | t u ≠ none}.Infinite →
      ∃ u : List Bool, u.length = n ∧ t.IsRead u := by
  have hroot : ∀ t : VertexTree V, (∀ u b, t (u ++ [b]) ≠ none → t u ≠ none) →
      ∀ u, t u ≠ none → t [] ≠ none := fun t ht u => by
    induction u using List.reverseRecOn with
    | nil => exact id
    | append_singleton u b ih => exact fun h => ih (ht u b h)
  induction n with
  | zero =>
    intro t ht hinf
    obtain ⟨u, hu⟩ := hinf.nonempty
    exact ⟨[], rfl, hroot t ht u hu,
      Set.finite_empty.subset fun w hw => absurd hw.2 (List.not_lt_nil w)⟩
  | succ n ih =>
    intro t ht hinf
    have hdec : {u | t u ≠ none} ⊆ {[]} ∪ (List.cons false '' {u | subtree false t u ≠ none} ∪
        List.cons true '' {u | subtree true t u ≠ none}) := by
      rintro (_ | ⟨_ | _, u⟩) hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
      · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
    by_cases hf : {u | subtree false t u ≠ none}.Finite
    · have hi : {u | subtree true t u ≠ none}.Infinite := fun h => hinf
        (((Set.finite_singleton _).union ((hf.image _).union (h.image _))).subset hdec)
      obtain ⟨u, hu, hr⟩ := ih (subtree true t) (fun u b h => ht (true :: u) b h) hi
      refine ⟨true :: u, by simp [hu], hr.1,
        ((Set.finite_singleton []).union ((hf.image (List.cons false)).union
        (hr.2.image (List.cons true)))).subset ?_⟩
      rintro (_ | ⟨_ | _, w⟩) ⟨hw, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
      · exact Or.inr (Or.inr ⟨w, ⟨hw, by simpa using hlt⟩, rfl⟩)
    · obtain ⟨u, hu, hr⟩ := ih (subtree false t) (fun u b h => ht (false :: u) b h) hf
      refine ⟨false :: u, by simp [hu], hr.1, ((Set.finite_singleton []).union
        (hr.2.image (List.cons false))).subset ?_⟩
      rintro (_ | ⟨_ | _, w⟩) ⟨hw, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, ⟨hw, by simpa using hlt⟩, rfl⟩
      · exact absurd hlt (List.not_lt.mpr (List.le_of_lt (List.cons_lt_cons_iff.mpr
          (Or.inl Bool.false_lt_true))))

/-- **The reading is finite exactly when the tree is**, for a tree in which every node has its
parent. -/
theorem finite_setOf_isRead_iff (t : VertexTree V)
    (ht : ∀ u b, t (u ++ [b]) ≠ none → t u ≠ none) :
    {u | t.IsRead u}.Finite ↔ {u | t u ≠ none}.Finite := by
  refine ⟨fun h => ?_, fun h => h.subset fun u hu => hu.1⟩
  by_contra hinf
  refine (Set.infinite_range_of_injective (α := ℕ) (f := id) fun _ _ h => h)
    ((h.image List.length).subset ?_)
  rintro _ ⟨n, rfl⟩
  obtain ⟨u, hu, hr⟩ := exists_isRead_length_eq n t ht hinf
  exact ⟨u, hr, hu⟩

/-- An address below the first child of `u` comes before every address below its second child. -/
theorem append_false_lt_append_true (u a w : List Bool) : u ++ false :: a < u ++ true :: w := by
  induction u with
  | nil => exact List.cons_lt_cons_iff.mpr (Or.inl Bool.false_lt_true)
  | cons b u ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

/-- **An infinite first subtree is never left**: if the subtree at the first child of `u` is
infinite, no node of the subtree at the second child is read. -/
theorem not_isRead_of_infinite_first (t : VertexTree V) (u : List Bool)
    (h : {w | t (u ++ false :: w) ≠ none}.Infinite) (w : List Bool) :
    ¬ t.IsRead (u ++ true :: w) := by
  intro hr
  refine h (Set.Finite.of_finite_image (f := fun w => u ++ false :: w) (hr.2.subset ?_)
    fun a _ b _ hab => by simpa using hab)
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨ha, append_false_lt_append_true u a w⟩

end VertexTree

end RecursiveMarkovChain

end PricedGrammars
