/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.KilledTree

/-!
# Local extinction read through the entrances into a set of types

On one sample of the marked branching process: let `B` and `C` be sets of types and `A` a part of
`B`. If the tree has finitely many nodes with a type in `C`, finitely many first nodes of a type in
`B` below the root and below each node with a type in `C`, and finitely many nodes of a type in `A`
below every node with a type in `B ∖ C`, then it has finitely many nodes with a type in `A`.

## Main results

* `MarkedGaltonWatson.EntersAt.exists_eq_append_of_diff` — an address entering `B ∖ C` is, below a
  slot in `C` (or below the root), an address entering `B`.
* `MarkedGaltonWatson.finite_entersAt_diff` — finitely many nodes with a type in `C`, finitely many
  entrances into `B` below the root and below each of them: finitely many entrances into `B ∖ C`.
* `MarkedGaltonWatson.mem_locallyExtinct_of_finite_entersAt` — the statement above.

## Modeling decisions

* The first nodes of a type in `B` strictly below a root are the nodes entering `B` at their last
  slot (`MarkedGaltonWatson.EntersAt`). Finitely many nodes with a type in `A` is local extinction
  at `A` (`MarkedGaltonWatson.mem_locallyExtinct_iff_finite`).

## Scope

* Statements sample by sample; no measure enters.

## Tags

branching process, local extinction, first entrance, killed process
-/

@[expose] public section

noncomputable section

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} {c : ∀ R, P R → V →₀ ℕ}

/-- **A visit to `C` before an entrance into `B ∖ C`**: an address entering `B ∖ C` splits at a slot
in `C`, or at the root, into an address and an address entering `B`. -/
theorem EntersAt.exists_eq_append_of_diff {B C : Set V} :
    ∀ {w : Address V}, EntersAt (B \ C) w → ∀ R : V,
      ∃ v r, w = v ++ r ∧ (v = [] ∨ typeAt R v ∈ C) ∧ EntersAt B r := by
  intro w
  induction w with
  | nil =>
    rintro ⟨v, s, h, -⟩ R
    simp at h
  | cons s w ih =>
    rintro ⟨v, s', h, hs', hv⟩ R
    rcases v with _ | ⟨t, v⟩
    · obtain ⟨rfl, rfl⟩ : s = s' ∧ w = [] := by simpa using h
      exact ⟨[], [s], rfl, Or.inl rfl, [], s, rfl, hs'.1, by simp⟩
    · obtain ⟨rfl, rfl⟩ : s = t ∧ w = v ++ [s'] := by simpa using h
      have hsB : s.1 ∉ B \ C := hv s (by simp)
      obtain ⟨v', r, hw, hv', hr⟩ := ih ⟨v, s', rfl, hs', fun x hx => hv x (by simp [hx])⟩ s.1
      by_cases hsC : s.1 ∈ C
      · refine ⟨s :: v', r, by rw [hw]; rfl, Or.inr ?_, hr⟩
        rcases hv' with rfl | hv'
        · exact hsC
        · exact hv'
      · rcases hv' with rfl | hv'
        · obtain ⟨v₁, s₁, hr₁, hs₁, hv₁⟩ := hr
          refine ⟨[], s :: r, by rw [hw]; rfl, Or.inl rfl, s :: v₁, s₁, by rw [hr₁]; rfl, hs₁, ?_⟩
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨fun hsB' => hsB ⟨hsB', hsC⟩, hv₁⟩
        · exact ⟨s :: v', r, by rw [hw]; rfl, Or.inr hv', hr⟩

/-- **Finitely many entrances into `B ∖ C`**: if the tree has finitely many nodes with a type in
`C`, and below the root and below each of these finitely many nodes entering `B`, then finitely many
nodes enter `B ∖ C`. -/
theorem finite_entersAt_diff {B C : Set V} {R : V} {ω : Sample P}
    (hC : {u | IsNode c R ω u ∧ typeAt R u ∈ C}.Finite)
    (hent : ∀ v, IsNode c R ω v → (v = [] ∨ typeAt R v ∈ C) →
      {u | EntersAt B u ∧ IsNode c (typeAt R v) (shift v ω) u}.Finite) :
    {u | EntersAt (B \ C) u ∧ IsNode c R ω u}.Finite := by
  have hfin : {v | IsNode c R ω v ∧ (v = [] ∨ typeAt R v ∈ C)}.Finite := by
    refine ((Set.finite_singleton []).union hC).subset ?_
    rintro v ⟨hv, rfl | hv'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hv, hv'⟩
  refine (hfin.biUnion fun v hv => (hent v hv.1 hv.2).image (v ++ ·)).subset ?_
  rintro u ⟨hu, hn⟩
  obtain ⟨v, r, rfl, hv, hr⟩ := hu.exists_eq_append_of_diff R
  have h := (isNode_append R ω v r).1 hn
  exact Set.mem_biUnion (x := v) ⟨h.1, hv⟩ ⟨r, ⟨hr, h.2⟩, rfl⟩

/-- **Local extinction through the entrances**: let `A ⊆ B`. If the tree has finitely many nodes
with a type in `C`, finitely many nodes entering `B` below the root and below each of these, and
local extinction at `A` below every node with a type in `B ∖ C`, it has local extinction at `A`. -/
theorem mem_locallyExtinct_of_finite_entersAt {A B C : Set V} (hAB : A ⊆ B) {R : V}
    {ω : Sample P} (hC : {u | IsNode c R ω u ∧ typeAt R u ∈ C}.Finite)
    (hent : ∀ v, IsNode c R ω v → (v = [] ∨ typeAt R v ∈ C) →
      {u | EntersAt B u ∧ IsNode c (typeAt R v) (shift v ω) u}.Finite)
    (hsub : ∀ u, IsNode c R ω u → typeAt R u ∈ B \ C →
      shift u ω ∈ LocallyExtinct c A (typeAt R u)) :
    ω ∈ LocallyExtinct c A R := by
  rw [mem_locallyExtinct_iff_finite]
  refine (((Set.finite_singleton []).union hC).union ((finite_entersAt_diff hC hent).biUnion
    fun u hu => (mem_locallyExtinct_iff_finite.1
      (hsub u hu.2 (hu.1.typeAt_mem R))).image (u ++ ·))).subset ?_
  rintro w ⟨hw, hA⟩
  rcases forall_notMem_or_exists_entersAt (B \ C) w with h | ⟨u, r, hu, rfl⟩
  · by_cases hne : w = []
    · exact Or.inl (Or.inl hne)
    · refine Or.inl (Or.inr ⟨hw, ?_⟩)
      by_contra hwC
      have h1 := h _ (List.getLast_mem hne)
      rw [← typeAt_eq_getLast R hne] at h1
      exact h1 ⟨hAB hA, hwC⟩
  · have h := (isNode_append R ω u r).1 hw
    refine Or.inr (Set.mem_biUnion (x := u) ⟨hu, h.1⟩ ⟨r, ⟨h.2, ?_⟩, rfl⟩)
    rwa [← typeAt_append]

end MarkedGaltonWatson

end
