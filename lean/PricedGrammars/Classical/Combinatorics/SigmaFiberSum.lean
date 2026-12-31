/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Restricting a table on a sigma type to one first coordinate

A table indexed by dependent pairs is a real function on a sigma type `Σ a, β a`: the
first coordinate names a block, the second an element of that block. Restricted to one first
coordinate `a₀`, a sum over the table is the sum over that coordinate's fiber `β a₀`. The count of a
predicate on the first-coordinate fiber is the count on the sigma type.

## Main results

* `Finset.sum_filter_fst` — a sum over the elements of `Σ a, β a` with first coordinate
  `a₀` is the sum over the fiber `β a₀` (finite fibers, a finite decidable base).
* `Finset.card_filter_fin_eq_card_sigma` — the number of `j : Fin (n i₀)` with `P ⟨i₀, j⟩` is
  the number of elements of the sigma type with first coordinate `i₀` satisfying `P`.

## Modeling decisions

* "The elements of one block" are read as the fiber `β a₀` of a sigma type `Σ a, β a`,
  selected inside the whole sigma type by filtering on the first coordinate.
* The table is real-valued and un-normalised.

## Scope

* Only the restriction identities for sums and for counts are here. No entropy of a table, no
  subadditivity, no mutual information and no refinement gain is defined or bounded in this file.

## Tags

sigma type, fiber, finite sum, table
-/

@[expose] public section

open scoped BigOperators

namespace Finset


variable {ι κ μ : Type*}

/-! ### Restricting a table on a sigma type -/

/-- A sum over one fiber of a sigma type, read inside the whole sigma type. -/
theorem sum_filter_fst {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] (f : (Σ a : α, β a) → ℝ) (a₀ : α) :
    ∑ e ∈ Finset.univ.filter fun e : Σ a : α, β a => e.1 = a₀, f e
      = ∑ b : β a₀, f ⟨a₀, b⟩ := by
  classical
  rw [Finset.sum_filter, Fintype.sum_sigma]
  have hstep : ∀ a : α, (∑ b : β a, if (⟨a, b⟩ : Σ a : α, β a).1 = a₀ then f ⟨a, b⟩ else 0)
      = if a = a₀ then ∑ b : β a, f ⟨a, b⟩ else 0 := by
    intro a
    by_cases h : a = a₀ <;> simp [h]
  rw [Finset.sum_congr rfl fun a _ => hstep a,
    Finset.sum_ite_eq' Finset.univ a₀ fun a => ∑ b : β a, f ⟨a, b⟩]
  simp

/-- Counting the entries of a fiber of a sigma type of `Fin` types: the entries `j` over `i₀`
satisfying `P` are the elements `z` of the sigma type over `i₀` satisfying `P`. -/
theorem card_filter_fin_eq_card_sigma {ι : Type*} [DecidableEq ι] [Fintype ι] (n : ι
    → ℕ)
    (i₀ : ι) (P : (Σ i, Fin (n i)) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin (n i₀) => P ⟨i₀, j⟩).card =
      Fintype.card {z : Σ i, Fin (n i) // z.1 = i₀ ∧ P z} := by
  rw [Fintype.card_subtype]
  rw [← Finset.card_map (Function.Embedding.sigmaMk (β := fun i => Fin (n i)) i₀)]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.sigmaMk_apply]
  constructor
  · rintro ⟨j', hj', h⟩
    cases h
    exact ⟨rfl, hj'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨j, h, rfl⟩

end Finset
