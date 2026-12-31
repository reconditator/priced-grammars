/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums over a `Fin` type of known size

Two counting helpers for indexed sums over `Fin n` when `n` is known only through an equation
`n = 0` or `n = 1`, as happens when the size of an index type is a natural number known to
be `0` or `1` without being definitionally so. A product over a multiset of a constant on a
filter and `1` elsewhere is a power of the constant. A sum over the ordered pairs of a finite
set, of a symmetric function of their labels, is regrouped by the labels.

## Main results

* `Finset.sum_of_card_zero` — a sum over `Fin n` with `n = 0` vanishes.
* `Finset.sum_of_card_one` — a sum over `Fin n` with `n = 1` is its single term.
* `Multiset.prod_map_ite_eq_pow_card_filter` — the product over a multiset of `c` on the elements
  satisfying `p` and `1` elsewhere is `c` to the number of those elements.
* `Finset.sum_pairs_lt_eq` — for a finite set `D` in a linear order, labels `s` and a symmetric
  `g`, `Σ_{i<j in D} g (s i) (s j) = Σ_k C(n_k, 2)·g k k + Σ_{a<b} n_a n_b·g a b`, with `n_k`
  the number of elements labelled `k`.
* `Finset.sum_offDiag_add_diag_mul` — in `ℝ≥0∞`, the off-diagonal double sum plus the diagonal
  is the product of the two sums.

## Modeling decisions

* The size is passed as an equation rather than substituted, so the lemmas apply to an index type
  `Fin n` whose size `n` is known to be `0` or `1` without rewriting it.

## Scope

* Only the sizes `0` and `1` are treated for sums over `Fin n` of known size; larger sizes are
  not covered by those two lemmas.

## Tags

finite sum, Fin, multiplicity
-/

@[expose] public section

open scoped BigOperators

namespace Finset

/-- An indexed sum over an empty `Fin` type vanishes. -/
theorem sum_of_card_zero {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 0)
    (f : Fin n → α) : ∑ i, f i = 0 := by
  subst hn
  simp

/-- An indexed sum over a one-element `Fin` type is its single term. -/
theorem sum_of_card_one {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1)
    (f : Fin n → α) : ∑ i, f i = f ⟨0, by omega⟩ := by
  subst hn
  exact Fin.sum_univ_one f

open scoped ENNReal Matrix in
/-- **Re-adding the diagonal, bilinear form.** The off-diagonal double sum plus
the diagonal is the product of the two sums. -/
lemma sum_offDiag_add_diag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ENNReal) : ∑ y, ∑ y' ∈ Finset.univ.erase y, f y * g y' + ∑ y, f y * g y = (∑ y, f y)
    * ∑ y, g y := by
  rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_erase_add _ _ (Finset.mem_univ y)

open scoped ENNReal in
/-- **A sum over ordered pairs grouped by labels.** For a finite set `D` of positions, labels
`s`, and a symmetric `g`, the sum of `g (s i) (s j)` over the pairs `i < j` of `D` is
`Σ_k C(n_k, 2)·g k k + Σ_{a<b} n_a n_b·g a b`, `n_k` the number of positions labelled `k`: a pair
with equal labels is one of the `C(n_k, 2)` pairs within a label, and the pairs with labels
`{a, b}`, `a ≠ b`, are the `n_a n_b` pairs across, whichever comes first. -/
theorem sum_pairs_lt_eq {α : Type*} {ι : Type*} {R : Type*} [LinearOrder α]
    [LinearOrder ι] [CommSemiring R] (D : Finset α) (s : α → ι) (g : ι → ι → R)
    (hg : ∀ (a b : ι), g a b = g b a) : ∑ p ∈ D ×ˢ D with p.1 < p.2, g (s p.1) (s p.2) = ∑ k ∈
    Finset.image s D, (↑({i ∈ D | s i = k}.card.choose (2 : ℕ)) : R) * g k k + ∑ a ∈ Finset.image s
    D, ∑ b ∈ Finset.image s D with a < b, (↑{i ∈ D | s i = a}.card : R) * (↑{i ∈ D | s i = b}.card :
    R) * g a b := by
  set P := (D ×ˢ D).filter (fun p => p.1 < p.2) with hP
  set I := D.image s with hI
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => s p.1 = s p.2)]
  congr 1
  · -- pairs with equal labels
    rw [← Finset.sum_fiberwise_of_maps_to (s := P.filter fun p => s p.1 = s p.2) (t := I)
      (g := fun p => s p.1) fun p hp => by
        simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_image_of_mem s hp.1.1.1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hset : ((P.filter fun p => s p.1 = s p.2).filter fun p => s p.1 = k) =
        ((D.filter fun i => s i = k) ×ˢ (D.filter fun i => s i = k)).filter
          (fun p => p.1 < p.2) := by
      ext p
      simp only [hP, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, hlt⟩, heq⟩, hk⟩
        exact ⟨⟨⟨h1, hk⟩, h2, heq ▸ hk⟩, hlt⟩
      · rintro ⟨⟨⟨h1, hk⟩, h2, hk'⟩, hlt⟩
        exact ⟨⟨⟨⟨h1, h2⟩, hlt⟩, hk.trans hk'.symm⟩, hk⟩
    have hconst : ∀ p ∈ ((P.filter fun p => s p.1 = s p.2).filter fun p => s p.1 = k),
        g (s p.1) (s p.2) = g k k := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      rw [← hp.1.2, hp.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hset, Finset.card_product_filter_lt,
      nsmul_eq_mul]
  · -- pairs with different labels
    set Rs := (D ×ˢ D).filter (fun q => s q.1 < s q.2) with hRs
    have hswap : ∑ p ∈ P.filter (fun p => ¬ s p.1 = s p.2), g (s p.1) (s p.2) =
        ∑ q ∈ Rs, g (s q.1) (s q.2) := by
      refine Finset.sum_nbij' (fun p => if s p.1 < s p.2 then p else p.swap)
        (fun q => if q.1 < q.2 then q else q.swap) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
        simp only [hRs, Finset.mem_filter, Finset.mem_product]
        by_cases h : s p.1 < s p.2
        · rw [if_pos h]
          exact ⟨hp.1.1, h⟩
        · rw [if_neg h]
          exact ⟨⟨hp.1.1.2, hp.1.1.1⟩, lt_of_le_of_ne (not_lt.1 h) (Ne.symm hp.2)⟩
      · intro q hq
        simp only [hRs, Finset.mem_filter, Finset.mem_product] at hq
        simp only [hP, Finset.mem_filter, Finset.mem_product]
        have hne : q.1 ≠ q.2 := fun h => (ne_of_lt hq.2) (congrArg s h)
        by_cases h : q.1 < q.2
        · rw [if_pos h]
          exact ⟨⟨hq.1, h⟩, ne_of_lt hq.2⟩
        · rw [if_neg h]
          exact ⟨⟨⟨hq.1.2, hq.1.1⟩, lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)⟩,
            Ne.symm (ne_of_lt hq.2)⟩
      · intro p hp
        simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
        by_cases h : s p.1 < s p.2
        · simp only [if_pos h, if_pos hp.1.2]
        · simp only [if_neg h, Prod.fst_swap, Prod.snd_swap, if_neg (not_lt.2 hp.1.2.le),
            Prod.swap_swap]
      · intro q hq
        simp only [hRs, Finset.mem_filter, Finset.mem_product] at hq
        by_cases h : q.1 < q.2
        · simp only [if_pos h, if_pos hq.2]
        · simp only [if_neg h, Prod.fst_swap, Prod.snd_swap, if_neg (not_lt.2 hq.2.le),
            Prod.swap_swap]
      · intro p _
        by_cases h : s p.1 < s p.2
        · simp only [if_pos h]
        · simp only [if_neg h, Prod.fst_swap, Prod.snd_swap]
          exact hg _ _
    rw [hswap, ← Finset.sum_fiberwise_of_maps_to (s := Rs) (t := I) (g := fun q => s q.1)
      fun q hq => by
        simp only [hRs, Finset.mem_filter, Finset.mem_product] at hq
        exact Finset.mem_image_of_mem s hq.1.1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (s := Rs.filter fun q => s q.1 = a)
      (t := I.filter fun b => a < b) (g := fun q => s q.2) fun q hq => by
        simp only [hRs, Finset.mem_filter, Finset.mem_product] at hq
        exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem s hq.1.1.2, hq.2 ▸ hq.1.2⟩]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a < b := (Finset.mem_filter.1 hb).2
    have hset : ((Rs.filter fun q => s q.1 = a).filter fun q => s q.2 = b) =
        (D.filter fun i => s i = a) ×ˢ (D.filter fun i => s i = b) := by
      ext q
      simp only [hRs, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨⟨h1, h2⟩, _⟩, ha⟩, hb⟩
        exact ⟨⟨h1, ha⟩, h2, hb⟩
      · rintro ⟨⟨h1, ha⟩, h2, hb⟩
        exact ⟨⟨⟨⟨h1, h2⟩, ha ▸ hb ▸ hab⟩, ha⟩, hb⟩
    have hconst : ∀ q ∈ ((Rs.filter fun q => s q.1 = a).filter fun q => s q.2 = b),
        g (s q.1) (s q.2) = g a b := fun q hq => by
      rw [Finset.mem_filter, Finset.mem_filter] at hq
      rw [hq.1.2, hq.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hset, Finset.card_product,
      nsmul_eq_mul, Nat.cast_mul]

end Finset

namespace Multiset

/-- A product of a guarded constant over a multiset is the constant to the number of entries
passing the guard. -/
theorem prod_map_ite_eq_pow_card_filter {α : Type*} {M : Type*} [CommMonoid M] (m : Multiset α)
    (p : α → Prop) [DecidablePred p] (c : M) : (Multiset.map (fun a ↦ if p a then c else (1 : M))
    m).prod = c ^ (Multiset.filter p m).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : p a
    · rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.filter_cons_of_pos _ h,
        Multiset.card_cons, if_pos h, pow_succ, mul_comm]
    · rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.filter_cons_of_neg _ h, if_neg h,
        one_mul]

end Multiset
