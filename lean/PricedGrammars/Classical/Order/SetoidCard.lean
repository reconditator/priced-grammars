/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Setoid.Basic
public import Mathlib.Order.KrullDimension
public import Mathlib.SetTheory.Cardinal.Finite
import PricedGrammars.Classical.Order.FiniteHeightFixedPoint

/-!
# Strict refinement of equivalences on a finite type

On a finite type, a strictly finer equivalence relation has strictly more classes. Since a nonempty
type has at least one class, and no finite type has more classes than elements, a strict chain of
equivalence relations on a type with `N` elements has at most `N - 1` steps: the lattice of
equivalence relations has Krull dimension at most `N - 1`. Consequently partition refinement by a
monotone map — iterating it from the one-class relation — reaches its greatest fixed point within
`N - 1` rounds. Two maps with the same kernel on a finite set have images of one size.

## Main results

* `Setoid.natCard_quotient_lt_of_lt` — a strictly finer equivalence has strictly more classes;
* `Setoid.krullDim_le` — the lattice of equivalences on a finite type with `N` elements has Krull
  dimension at most `N - 1`;
* `Setoid.iterate_top_eq_gfp` — for a monotone map on the equivalences of a finite type with `N`
  elements, the `(N - 1)`-th iterate from the one-class relation is its greatest fixed point.
* `Finset.card_image_eq_card_image_of_iff` — two maps with the same kernel on a finite set have
  images of one size.

## Modeling decisions

* Equivalences are Mathlib's `Setoid α`, ordered by inclusion (`r ≤ s` when `r` is finer), so `⊤`
  is the one-class relation; classes are counted by `Nat.card (Quotient r)`.
* The number of elements is `Nat.card α` under `[Finite α]`; for the empty type `N - 1` is read
  in `ℕ` as `0`, which is correct since there is a single equivalence.

## Scope

Only finite types are treated. The bound `N - 1` on the rounds holds for every monotone map; no
map attaining it is exhibited, so no sharpness is proved, and no bound depending on the map is
given.

## References

* R. Paige, R. E. Tarjan, *Three partition refinement algorithms*, SIAM J. Comput. 16 (1987),
  973–989.
* B. A. Davey, H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ch. 8.

## Tags

equivalence relation, partition refinement, quotient, Krull dimension, greatest fixed point
-/

@[expose] public section

namespace Setoid

variable {α : Type*} [Finite α]

/-- **A strictly finer equivalence has strictly more classes.** -/
theorem natCard_quotient_lt_of_lt {r s : Setoid α} (h : r < s) :
    Nat.card (Quotient s) < Nat.card (Quotient r) := by
  classical
  let g : Quotient r → Quotient s := Quotient.map' id h.le
  have hsurj : Function.Surjective g := by
    intro y
    induction y using Quotient.ind with
    | _ a => exact ⟨Quotient.mk _ a, rfl⟩
  have hninj : ¬ Function.Injective g := by
    intro hinj
    apply h.ne
    ext a b
    refine ⟨fun hab => h.le hab, fun hab => ?_⟩
    exact Quotient.exact (hinj (a₁ := Quotient.mk _ a) (a₂ := Quotient.mk _ b) (Quotient.sound hab))
  have := Fintype.ofFinite α
  have := Fintype.ofFinite (Quotient r)
  have := Fintype.ofFinite (Quotient s)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective g hsurj hninj

/-- **Strict chains of equivalences are short.** On a finite type with `N` elements, every strict
chain of equivalence relations has at most `N - 1` steps. -/
theorem krullDim_le : Order.krullDim (Setoid α) ≤ (Nat.card α - 1 : ℕ) := by
  refine iSup_le fun p => ?_
  have hcount : ∀ i : ℕ, (hi : i < p.length + 1) →
      i + Nat.card (Quotient (p ⟨i, hi⟩)) ≤ Nat.card (Quotient (p 0)) := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      have hlt : p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩ :=
        p.strictMono (Fin.mk_lt_mk.2 i.lt_succ_self)
      have := natCard_quotient_lt_of_lt hlt
      have := ih (by omega)
      omega
  have hlast := hcount p.length p.length.lt_succ_self
  have hle : Nat.card (Quotient (p 0)) ≤ Nat.card α :=
    Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  rcases isEmpty_or_nonempty α with hα | hα
  · have : p.length = 0 := by
      by_contra hne
      have hlt : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.strictMono (Fin.mk_lt_mk.2 (by omega))
      exact hlt.ne (Setoid.ext fun a => isEmptyElim a)
    simp [this]
  · have : Nonempty (Quotient (p ⟨p.length, p.length.lt_succ_self⟩)) :=
      ⟨Quotient.mk _ hα.some⟩
    have : 0 < Nat.card (Quotient (p ⟨p.length, p.length.lt_succ_self⟩)) := Nat.card_pos
    exact_mod_cast (by omega : p.length ≤ Nat.card α - 1)

/-- **Partition refinement reaches the greatest fixed point within `N - 1` rounds.** For a monotone
map on the equivalences of a finite type with `N` elements, the `(N - 1)`-th iterate from the
one-class relation is its greatest fixed point. -/
theorem iterate_top_eq_gfp (f : Setoid α →o Setoid α) :
    f^[Nat.card α - 1] ⊤ = OrderHom.gfp f :=
  f.iterate_top_eq_gfp_of_krullDim_le krullDim_le

end Setoid

namespace Finset

open scoped BigOperators in
/-- Two maps with the same kernel on a finite set have images of the same size. -/
theorem card_image_eq_card_image_of_iff {α : Type*} {β : Type*} {γ : Type*} [DecidableEq β]
    [DecidableEq γ] (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) : (Finset.image f s).card = (Finset.image g
    s).card := by
  classical
  have hf : ((s.image fun x => (f x, g x)).image Prod.fst) = s.image f := by
    rw [Finset.image_image]; rfl
  have hg : ((s.image fun x => (f x, g x)).image Prod.snd) = s.image g := by
    rw [Finset.image_image]; rfl
  have h1 : Set.InjOn Prod.fst ((s.image fun x => (f x, g x) : Finset (β × γ)) : Set (β × γ)) := by
    rintro _ hx _ hy hxy
    obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨y, hys, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have := (h x hxs y hys).1 hxy
    simp_all
  have h2 : Set.InjOn Prod.snd ((s.image fun x => (f x, g x) : Finset (β × γ)) : Set (β × γ)) := by
    rintro _ hx _ hy hxy
    obtain ⟨x, hxs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨y, hys, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    have := (h x hxs y hys).2 hxy
    simp_all
  rw [← hf, ← hg, Finset.card_image_of_injOn h1, Finset.card_image_of_injOn h2]

end Finset
