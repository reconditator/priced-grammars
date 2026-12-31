/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Bonferroni's inequality of order two

The measure of a finite union is at least the sum of the measures of the sets less the sum of the
measures of their pairwise intersections:

    `∑ i, μ (A i) - ∑_{j < i} μ (A j ∩ A i) ≤ μ (⋃ i, A i)`.

This is the second Bonferroni inequality, the first lower truncation of inclusion–exclusion (the
first, upper, truncation is the union bound `MeasureTheory.measure_biUnion_finset_le`). Its
counterpart for `m` independent events of probability `q` is the binomial estimate
`(1 - q) ^ m ≤ 1 - m q + C(m, 2) q²`, proved here over any ordered commutative ring; the lower
estimate `1 - m q ≤ (1 - q) ^ m` is Bernoulli's inequality, `one_add_mul_le_pow`.

## Main results

* `MeasureTheory.sum_measure_le_measure_biUnion_add_sum_measure_inter` — the order-two Bonferroni
  inequality in `ℝ≥0∞`, written without subtraction:
  `∑ i ∈ s, μ (A i) ≤ μ (⋃ i ∈ s, A i) + ∑ i ∈ s, ∑ j ∈ s with j < i, μ (A j ∩ A i)`, for
  measurable sets indexed by a finset of a linear order.
* `MeasureTheory.sum_measureReal_sub_sum_measureReal_inter_le_measureReal_biUnion` — the same
  inequality for a finite measure, in real form with subtraction.
* `one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq` — `(1 - q) ^ m ≤ 1 - m q + C(m, 2) q²` for
  `0 ≤ q ≤ 1` in an ordered commutative ring.

## Modeling decisions

* **Ordered pairs once.** The pairwise sum runs over `j < i` in a linear order on the index type,
  so each unordered pair is counted once; any finite index type can be given such an order.
* **Measurable sets.** The sets are assumed measurable, the standing hypothesis of the textbook
  statement; the subtraction-free `ℝ≥0∞` form holds for every measure, finite or not.
* **The binomial companion** is stated over a general ordered commutative ring, so that it applies
  to `ℝ` and to its subrings alike; the hypothesis `q ≤ 1` keeps `1 - q` nonnegative.

## Scope

Only order two is proved. The Bonferroni inequalities of higher order (alternating truncations of
inclusion–exclusion at any depth) are not proved here; full inclusion–exclusion is in Mathlib
as `MeasureTheory.measureReal_biUnion_eq_sum_powerset`.

## References

* C. E. Bonferroni, *Teoria statistica delle classi e calcolo delle probabilità*, Pubbl. R.
  Istituto Superiore di Scienze Economiche e Commerciali di Firenze 8 (1936), 3–62.
* J. Galambos and I. Simonelli, *Bonferroni-type Inequalities with Applications*, Springer, 1996,
  chapter 1.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley, 1968, chapter IV.

## Tags

Bonferroni inequality, inclusion–exclusion, union bound, binomial estimate
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] [LinearOrder ι]

/-- **Bonferroni's inequality of order two**, without subtraction: the sum of the measures of
finitely many measurable sets is at most the measure of their union plus the sum of the measures of
their pairwise intersections. -/
theorem sum_measure_le_measure_biUnion_add_sum_measure_inter (μ : Measure α) (s : Finset ι)
    {A : ι → Set α} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∑ i ∈ s, μ (A i)
      ≤ μ (⋃ i ∈ s, A i) + ∑ i ∈ s, ∑ j ∈ s with j < i, μ (A j ∩ A i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a t hlt ih =>
    have hat : a ∉ t := fun h => lt_irrefl a (hlt a h)
    have hAt : ∀ i ∈ t, MeasurableSet (A i) := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hAa : MeasurableSet (A a) := hA a (Finset.mem_insert_self a t)
    have hU : MeasurableSet (⋃ i ∈ t, A i) := Finset.measurableSet_biUnion t hAt
    -- the pairs of `insert a t`: those through `a`, and those of `t`
    have hfa : (insert a t).filter (· < a) = t := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hlt'⟩
        · exact absurd hlt' (lt_irrefl _)
        · exact hj
      · intro hj
        exact ⟨Or.inr hj, hlt j hj⟩
    have hfi : ∀ i ∈ t, (insert a t).filter (· < i) = t.filter (· < i) := by
      intro i hi
      rw [Finset.filter_insert, if_neg (not_lt.2 (hlt i hi).le)]
    have hpairs : ∑ i ∈ insert a t, ∑ j ∈ insert a t with j < i, μ (A j ∩ A i)
        = ∑ j ∈ t, μ (A j ∩ A a) + ∑ i ∈ t, ∑ j ∈ t with j < i, μ (A j ∩ A i) := by
      rw [Finset.sum_insert hat, hfa]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hfi i hi]
    -- the overlap of `A a` with the earlier union is covered by the pairwise intersections
    have hover : μ (A a ∩ ⋃ i ∈ t, A i) ≤ ∑ j ∈ t, μ (A j ∩ A a) := by
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_finset_le t _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun j _ => by rw [Set.inter_comm]
    have hIE : μ (A a ∪ ⋃ i ∈ t, A i) + μ (A a ∩ ⋃ i ∈ t, A i)
        = μ (A a) + μ (⋃ i ∈ t, A i) := measure_union_add_inter _ hU
    have hbiU : (⋃ i ∈ insert a t, A i) = A a ∪ ⋃ i ∈ t, A i := Finset.set_biUnion_insert a t A
    rw [Finset.sum_insert hat, hpairs, hbiU]
    calc μ (A a) + ∑ i ∈ t, μ (A i)
        ≤ μ (A a) + (μ (⋃ i ∈ t, A i) + ∑ i ∈ t, ∑ j ∈ t with j < i, μ (A j ∩ A i)) := by
          gcongr
          exact ih hAt
      _ = (μ (A a ∪ ⋃ i ∈ t, A i) + μ (A a ∩ ⋃ i ∈ t, A i))
            + ∑ i ∈ t, ∑ j ∈ t with j < i, μ (A j ∩ A i) := by
          rw [hIE, add_assoc]
      _ ≤ μ (A a ∪ ⋃ i ∈ t, A i)
            + (∑ j ∈ t, μ (A j ∩ A a) + ∑ i ∈ t, ∑ j ∈ t with j < i, μ (A j ∩ A i)) := by
          rw [add_assoc]
          gcongr

/-- **Bonferroni's inequality of order two**, real form: for a finite measure,
`∑ i ∈ s, μ (A i) - ∑ i ∈ s, ∑ j ∈ s with j < i, μ (A j ∩ A i) ≤ μ (⋃ i ∈ s, A i)`. -/
theorem sum_measureReal_sub_sum_measureReal_inter_le_measureReal_biUnion (μ : Measure α)
    [IsFiniteMeasure μ] (s : Finset ι) {A : ι → Set α} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∑ i ∈ s, μ.real (A i) - ∑ i ∈ s, ∑ j ∈ s with j < i, μ.real (A j ∩ A i)
      ≤ μ.real (⋃ i ∈ s, A i) := by
  have h := sum_measure_le_measure_biUnion_add_sum_measure_inter μ s hA
  have hne : μ (⋃ i ∈ s, A i) + ∑ i ∈ s, ∑ j ∈ s with j < i, μ (A j ∩ A i) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.sum_ne_top.2 fun j _ => measure_ne_top μ _⟩
  have hR := ENNReal.toReal_mono hne h
  rw [ENNReal.toReal_add (measure_ne_top μ _) (ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.sum_ne_top.2 fun j _ => measure_ne_top μ _),
    ENNReal.toReal_sum fun i _ => measure_ne_top μ _,
    ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.2 fun j _ => measure_ne_top μ _] at hR
  simp_rw [ENNReal.toReal_sum fun j _ => measure_ne_top μ _] at hR
  simp only [measureReal_def]
  linarith

end MeasureTheory

/-- **The binomial companion of Bonferroni's inequality.** For `0 ≤ q ≤ 1` in an ordered
commutative ring, `(1 - q) ^ m ≤ 1 - m q + C(m, 2) q²`: the probability that `m` independent events
of probability `q` all fail is at most its inclusion–exclusion truncation at order two. -/
theorem one_sub_pow_le_one_sub_mul_add_choose_two_mul_sq {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {q : R} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    (1 - q) ^ m ≤ 1 - m * q + (m.choose 2 : R) * q ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq1
    have hc : (0 : R) ≤ (m.choose 2 : R) * q ^ 3 := by positivity
    have hchoose : (((m + 1).choose 2 : ℕ) : R) = (m.choose 2 : R) + m := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_add, add_comm]
    calc (1 - q) ^ (m + 1) = (1 - q) ^ m * (1 - q) := pow_succ _ _
      _ ≤ (1 - m * q + (m.choose 2 : R) * q ^ 2) * (1 - q) :=
          mul_le_mul_of_nonneg_right ih h1q
      _ = 1 - ((m + 1 : ℕ) : R) * q + ((m.choose 2 : R) + m) * q ^ 2
            - (m.choose 2 : R) * q ^ 3 := by push_cast; ring
      _ ≤ 1 - ((m + 1 : ℕ) : R) * q + (((m + 1).choose 2 : ℕ) : R) * q ^ 2 := by
          rw [hchoose]
          exact sub_le_self _ hc
