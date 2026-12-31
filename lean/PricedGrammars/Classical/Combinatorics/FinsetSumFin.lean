/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Two finite-sum facts: binding a finite sum of multisets, enlarging a nested slot sum

Binding commutes with a finite sum of multisets, and a double sum `Σ_{S ∈ s} Σ_{k < n(S)} F(S, k)`
does not change when `s` grows by indices `S` with `n(S) = 0`.

## Main results

* `Multiset.finsetSum_bind` — `(Σ_{i ∈ s} m i).bind f = Σ_{i ∈ s} (m i).bind f`; no hypothesis.
* `Finset.sum_fin_eq_of_subset` — `Σ_{S ∈ s} Σ_{k : Fin (n S)} F S k = Σ_{S ∈ t} Σ_k F S k` for
  `s ⊆ t` with `n S = 0` on `t \ s`.

## Modeling decisions

* **Slots indexed by `Fin`.** The inner sum ranges over `Fin (n S)`, empty where `n S = 0`.

## Scope

Only these two identities.

## Tags

multiset, bind, finite sum, Fin
-/

@[expose] public section

/-- **Binding a finite sum of multisets** is the finite sum of the binds. -/
theorem Multiset.finsetSum_bind {α β ι : Type*} (s : Finset ι) (m : ι → Multiset α)
    (f : α → Multiset β) : (∑ i ∈ s, m i).bind f = ∑ i ∈ s, (m i).bind f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

/-- **A nested slot sum grows by empty slots**: for `s ⊆ t` with `n S = 0` on `t \ s`,
`Σ_{S ∈ s} Σ_{k : Fin (n S)} F S k = Σ_{S ∈ t} Σ_k F S k`. -/
theorem Finset.sum_fin_eq_of_subset {ι M : Type*} [AddCommMonoid M] {s t : Finset ι}
    (n : ι → ℕ) (F : ∀ S, Fin (n S) → M) (hst : s ⊆ t) (h0 : ∀ S ∈ t, S ∉ s → n S = 0) :
    ∑ S ∈ s, ∑ k, F S k = ∑ S ∈ t, ∑ k, F S k := by
  refine Finset.sum_subset hst fun S hS hSs => ?_
  have : IsEmpty (Fin (n S)) := ⟨fun k => by have := k.2; have := h0 S hS hSs; omega⟩
  exact Fintype.sum_empty _
