/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight

/-!
# Finitely supported counts from lists, and one-letter prefixes

The counts of a list, read as a finitely supported function, are the sum of its singles, and mapping
the domain maps each single; a finitely supported count of degree at most one that is nonzero at `a`
is the single at `a`, and every nonzero one has a single to take out; two one-letter extensions of a
word that are both prefixes of one list add the same letter.

## Main results

* `Multiset.toFinsupp_coe_list` — `toFinsupp ↑L = Σ_{x ∈ L} single x 1`.
* `Finsupp.mapDomain_sum_map_single` — `mapDomain f (Σ_{x ∈ L} single x 1)` is
  `Σ_{x ∈ L} single (f x) 1`.
* `Finsupp.eq_single_of_degree_le_one` — degree at most one and nonzero at `a` give
  `single a 1`.
* `Finsupp.exists_eq_single_add` — a nonzero count is `single a 1` plus a count, for some `a`.
* `List.eq_of_append_singleton_prefix` — `w ++ [b]` and `w ++ [b']` prefixes of `l` give
  `b = b'`.

## Modeling decisions

* Counts are `α →₀ ℕ`; a list is read as a multiset by the coercion.

## Scope

* Only the five statements above.

## Tags

finitely supported function, multiset, list, single, prefix
-/

@[expose] public section

/-- The counts of a list, as a finitely supported function, are the sum of its singles. -/
theorem Multiset.toFinsupp_coe_list {α : Type*} [DecidableEq α] (L : List α) :
    Multiset.toFinsupp (L : Multiset α) = (L.map fun x => Finsupp.single x 1).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton, ih, List.map_cons, List.sum_cons]

/-- Mapping the domain of a sum of singles maps each single. -/
theorem Finsupp.mapDomain_sum_map_single {α β : Type*} (f : α → β) (L : List α) :
    ((L.map fun x => Finsupp.single x 1).sum).mapDomain f =
      (L.map fun x => Finsupp.single (f x) 1).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih,
      List.map_cons, List.sum_cons]

/-- A finitely supported count of degree at most one that is nonzero at `a` is the single at `a`. -/
theorem Finsupp.eq_single_of_degree_le_one {α : Type*} {f : α →₀ ℕ}
    (hf : f.degree ≤ 1) {a : α} (ha : f a ≠ 0) : f = Finsupp.single a 1 := by
  classical
  have hle : ∀ x ∈ f.support, f x ≤ f.degree := fun x hx =>
    Finset.single_le_sum (f := fun x => f x) (fun _ _ => Nat.zero_le _) hx
  have hfa : f a = 1 := by
    have := hle a (Finsupp.mem_support_iff.mpr ha)
    omega
  ext x
  by_cases hx : x = a
  · subst hx
    rw [hfa, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne hx]
    by_contra hne
    have h2 : f a + f x ≤ f.degree := by
      rw [Finsupp.degree, ← Finset.sum_pair (Ne.symm hx)]
      exact Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr
        ⟨Finsupp.mem_support_iff.mpr ha, Finset.singleton_subset_iff.mpr
          (Finsupp.mem_support_iff.mpr hne)⟩)
    omega

/-- A nonzero finitely supported count is a single at some point plus a count. -/
theorem Finsupp.exists_eq_single_add {V : Type*} {ρ : V →₀ ℕ} (hρ : ρ ≠ 0) :
    ∃ R ρ', ρ = Finsupp.single R 1 + ρ' := by
  obtain ⟨R, hR⟩ := Finsupp.ne_iff.1 hρ
  exact ⟨R, ρ - Finsupp.single R 1, (add_tsub_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hR))).symm⟩

/-- Two one-letter extensions of `w` that are both prefixes of `l` add the same letter. -/
theorem List.eq_of_append_singleton_prefix {w l : List Bool} {b b' : Bool} (h : w ++ [b] <+: l)
    (h' : w ++ [b'] <+: l) : b = b' := by
  have := List.prefix_of_prefix_length_le h h' (by simp)
  simpa using this

end
