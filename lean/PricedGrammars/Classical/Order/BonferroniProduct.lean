/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The second Bonferroni inequality for a product of numbers

For numbers `a_i ∈ [0, 1]` indexed by a finset of a linear order,

    `∏ i, (1 - a i) ≤ 1 - ∑ i, a i + ∑_{j < i} a j * a i`,

the second Bonferroni inequality for independent events of probabilities `a_i` (the probability
that none occurs is at most one minus the sum of the probabilities plus the sum of the pairwise
products), stated on the numbers themselves.

## Main results

* `Finset.prod_one_sub_le_one_sub_sum_add_sum_mul` — for `0 ≤ a i ≤ 1` on `s`,
  `∏ i ∈ s, (1 - a i) ≤ 1 - ∑ i ∈ s, a i + ∑ i ∈ s, ∑ j ∈ s with j < i, a j * a i`, in an ordered
  commutative ring.

## Modeling decisions

* **Pairs once.** The pairwise sum runs over `j < i` in a linear order on the index type, so each
  unordered pair is counted once; numbers listed with repetition are indexed by distinct indices.
* **Coefficient ring.** The statement is over an ordered commutative ring, so it applies to `ℝ`
  and its subrings alike; `a i ≤ 1` keeps every factor `1 - a i` nonnegative.

## Scope

* Only the upper inequality of order two is proved here. The equal-numbers case
  `(1 - q) ^ m ≤ 1 - m q + C(m, 2) q²` is `one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq`,
  the weaker form with `(∑ a)² / 2` is `Finset.prod_one_sub_le`, and the measure form of order two
  is `MeasureTheory.sum_measure_le_measure_biUnion_add_sum_measure_inter`; the lower bound
  `1 - ∑ a ≤ ∏ (1 - a)` and the inequalities of higher order are not stated here.

## References

* C. E. Bonferroni, *Teoria statistica delle classi e calcolo delle probabilità*, Pubbl. R.
  Istituto Superiore di Scienze Economiche e Commerciali di Firenze 8 (1936), 3–62.
* J. Galambos and I. Simonelli, *Bonferroni-type Inequalities with Applications*, Springer, 1996.

## Tags

Bonferroni inequality, product inequality, independent events
-/

@[expose] public section

namespace Finset

/-- **The second Bonferroni inequality for a product**: for numbers `0 ≤ a i ≤ 1` on a finset of
a linear order, `∏ (1 - a i) ≤ 1 - ∑ a i + ∑_{j < i} a j a i`. -/
theorem prod_one_sub_le_one_sub_sum_add_sum_mul {ι R : Type*} [LinearOrder ι] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] (s : Finset ι) {a : ι → R} (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) :
    ∏ i ∈ s, (1 - a i) ≤ 1 - ∑ i ∈ s, a i + ∑ i ∈ s, ∑ j ∈ s with j < i, a j * a i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x t hlt ih =>
    have hxt : x ∉ t := fun h => lt_irrefl x (hlt x h)
    have h0t : ∀ i ∈ t, 0 ≤ a i := fun i hi => h0 i (mem_insert_of_mem hi)
    have h1t : ∀ i ∈ t, a i ≤ 1 := fun i hi => h1 i (mem_insert_of_mem hi)
    have hx0 : 0 ≤ a x := h0 x (mem_insert_self x t)
    have hx1 : 0 ≤ 1 - a x := sub_nonneg.2 (h1 x (mem_insert_self x t))
    have hfa : (insert x t).filter (· < x) = t := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hj, hj'⟩
        · exact absurd hj' (lt_irrefl _)
        · exact hj
      · exact fun hj => ⟨Or.inr hj, hlt j hj⟩
    have hfi : ∀ i ∈ t, (insert x t).filter (· < i) = t.filter (· < i) := by
      intro i hi
      rw [filter_insert, if_neg (not_lt.2 (hlt i hi).le)]
    have hpairs : ∑ i ∈ insert x t, ∑ j ∈ insert x t with j < i, a j * a i
        = ∑ j ∈ t, a j * a x + ∑ i ∈ t, ∑ j ∈ t with j < i, a j * a i := by
      rw [sum_insert hxt, hfa]
      congr 1
      exact sum_congr rfl fun i hi => by rw [hfi i hi]
    have hQ : 0 ≤ ∑ i ∈ t, ∑ j ∈ t with j < i, a j * a i :=
      sum_nonneg fun i hi => sum_nonneg fun j hj =>
        mul_nonneg (h0t j (mem_filter.1 hj).1) (h0t i hi)
    rw [prod_insert hxt, sum_insert hxt, hpairs, ← sum_mul]
    calc (1 - a x) * ∏ i ∈ t, (1 - a i)
        ≤ (1 - a x) * (1 - ∑ i ∈ t, a i + ∑ i ∈ t, ∑ j ∈ t with j < i, a j * a i) :=
          mul_le_mul_of_nonneg_left (ih h0t h1t) hx1
      _ = 1 - (a x + ∑ i ∈ t, a i) + ((∑ j ∈ t, a j) * a x
            + ∑ i ∈ t, ∑ j ∈ t with j < i, a j * a i)
            - a x * ∑ i ∈ t, ∑ j ∈ t with j < i, a j * a i := by ring
      _ ≤ 1 - (a x + ∑ i ∈ t, a i) + ((∑ j ∈ t, a j) * a x
            + ∑ i ∈ t, ∑ j ∈ t with j < i, a j * a i) :=
          sub_le_self _ (mul_nonneg hx0 hQ)

end Finset
