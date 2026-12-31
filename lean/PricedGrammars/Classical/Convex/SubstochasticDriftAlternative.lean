/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith.Frontend
import PricedGrammars.Classical.Convex.Farkas

/-!
# A drift inequality on a finite set, or an invariant measure against it

For a finite matrix `A` and a vector `d` over a linearly ordered field, either some vector `f` has
`d + A f ≤ f`, or some nonnegative row vector `z` has `z A = z` and `z · d > 0`; and either some `f`
has `d + A f < f` at every index, or some nonzero nonnegative `z` has `z A = z` and `z · d ≥ 0`. In
each pair exactly one holds. When `A` is nonnegative with row sums at most one, a `z` of the second
kind yields a nonempty set of indices that `A` does not leave, where its rows sum to one, and a
vector `f` with `f ≤ d + A f` there.

Read on a Markov chain with an additive functional of mean increment `d`, `f` is a correction that
makes the functional a supermartingale (or a submartingale on a closed set), and `z` is an invariant
measure of nonnegative mean increment.

## Main results

* `DriftAlternative.exists_le_or_exists_invariant`,
  `DriftAlternative.not_exists_invariant_of_le` — the alternative for `d + A f ≤ f`; any `A`, `d`.
* `DriftAlternative.exists_lt_or_exists_invariant`,
  `DriftAlternative.not_exists_invariant_of_lt` — the alternative for `d + A f < f`; any `A`, `d`.
* `DriftAlternative.exists_closed_subsolution` — `A ≥ 0` with row sums at most one, `z ≥ 0`
  nonzero with `z A = z` and `z · d ≥ 0`: a nonempty closed set with row sums one and an `f` with
  `f ≤ d + A f` on it.

## Modeling decisions

* The matrix is a function `ι → ι → 𝕜` and products are written as finite sums; the field is any
  linearly ordered field, so that a rational system has a rational solution or a rational `z`.
* The closed set is the support of an invariant `z` with as few indices as possible.

## Scope

* Finitely many indices only.
* No uniqueness of `f` or `z`, and no bound on their size, is stated.

## Tags

theorem of the alternative, invariant measure, drift, Poisson equation, substochastic matrix
-/

@[expose] public section

namespace DriftAlternative

variable {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι]

/-- **The alternative for `d + A f ≤ f`**: some `f` satisfies it, or some nonnegative `z` has
`z A = z` and `z · d > 0`. -/
theorem exists_le_or_exists_invariant (A : ι → ι → 𝕜) (d : ι → 𝕜) :
    (∃ f : ι → 𝕜, ∀ i, d i + ∑ j, A i j * f j ≤ f i) ∨
      ∃ z : ι → 𝕜, (∀ i, 0 ≤ z i) ∧ (∀ j, ∑ i, z i * A i j = z j) ∧ 0 < ∑ i, z i * d i := by
  classical
  refine or_iff_not_imp_left.2 fun hno => ?_
  push Not at hno
  let b : ι → ((ι → 𝕜) × 𝕜) →ₗ[𝕜] 𝕜 := fun i =>
    LinearMap.proj i ∘ₗ LinearMap.fst 𝕜 _ _ -
      (∑ j, A i j • (LinearMap.proj j ∘ₗ LinearMap.fst 𝕜 (ι → 𝕜) 𝕜)) -
      d i • LinearMap.snd 𝕜 _ _
  have hb : ∀ i x, b i x = x.1 i - ∑ j, A i j * x.1 j - d i * x.2 := fun i x => by
    simp [b, LinearMap.sum_apply]
  obtain ⟨z, hz, hzb⟩ := LinearMap.exists_nonneg_eq_sum_of_forall_nonneg b
    (-LinearMap.snd 𝕜 (ι → 𝕜) 𝕜) fun x hx => by
      by_contra hneg
      have ht : 0 < x.2 := by simpa using hneg
      obtain ⟨i, hi⟩ := hno fun j => x.1 j / x.2
      have h1 := hx i
      rw [hb] at h1
      have h2 : ∑ j, A i j * (x.1 j / x.2) = (∑ j, A i j * x.1 j) / x.2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2, ← sub_neg] at hi
      have h3 : x.1 i / x.2 - (d i + (∑ j, A i j * x.1 j) / x.2) =
          (x.1 i - ∑ j, A i j * x.1 j - d i * x.2) / x.2 := by
        field_simp; ring
      rw [h3] at hi
      exact absurd (div_nonneg h1 ht.le) (not_le.2 hi)
  refine ⟨z, hz, fun j => ?_, ?_⟩
  · have h := hzb (Pi.single j 1, 0)
    simp only [hb, mul_zero, sub_zero, LinearMap.neg_apply, LinearMap.snd_apply, neg_zero,
      mul_sub, Finset.sum_sub_distrib] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    linarith
  · have h := hzb (0, 1)
    simp only [hb, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub, mul_one,
      LinearMap.neg_apply, LinearMap.snd_apply, mul_neg, Finset.sum_neg_distrib, neg_inj] at h
    rw [← h]
    exact one_pos

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Pairing `d + A f` with an invariant row vector: `z · (d + A f) = z · d + z · f`. -/
theorem sum_mul_add_of_invariant {A : ι → ι → 𝕜} {d f z : ι → 𝕜}
    (hz : ∀ j, ∑ i, z i * A i j = z j) :
    ∑ i, z i * (d i + ∑ j, A i j * f j) = ∑ i, z i * d i + ∑ i, z i * f i := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hz j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The two sides of the weak alternative exclude each other**: with `d + A f ≤ f`, every
nonnegative `z` with `z A = z` has `z · d ≤ 0`. -/
theorem not_exists_invariant_of_le {A : ι → ι → 𝕜} {d f : ι → 𝕜}
    (hf : ∀ i, d i + ∑ j, A i j * f j ≤ f i) :
    ¬ ∃ z : ι → 𝕜, (∀ i, 0 ≤ z i) ∧ (∀ j, ∑ i, z i * A i j = z j) ∧ 0 < ∑ i, z i * d i := by
  rintro ⟨z, hz, hzA, hzd⟩
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hf i) (hz i)
  rw [sum_mul_add_of_invariant hzA] at h
  linarith

/-- **The alternative for `d + A f < f`**: some `f` satisfies it at every index, or some nonzero
nonnegative `z` has `z A = z` and `z · d ≥ 0`. -/
theorem exists_lt_or_exists_invariant (A : ι → ι → 𝕜) (d : ι → 𝕜) :
    (∃ f : ι → 𝕜, ∀ i, d i + ∑ j, A i j * f j < f i) ∨
      ∃ z : ι → 𝕜, (∀ i, 0 ≤ z i) ∧ z ≠ 0 ∧ (∀ j, ∑ i, z i * A i j = z j) ∧
        0 ≤ ∑ i, z i * d i := by
  classical
  refine or_iff_not_imp_left.2 fun hno => ?_
  push Not at hno
  let b : Option ι → ((ι → 𝕜) × 𝕜 × 𝕜) →ₗ[𝕜] 𝕜 := fun o => o.elim
    (LinearMap.fst 𝕜 𝕜 𝕜 ∘ₗ LinearMap.snd 𝕜 _ _) fun i => LinearMap.proj i ∘ₗ LinearMap.fst 𝕜 _ _ -
      (∑ j, A i j • (LinearMap.proj j ∘ₗ LinearMap.fst 𝕜 (ι → 𝕜) (𝕜 × 𝕜))) -
      d i • (LinearMap.fst 𝕜 𝕜 𝕜 ∘ₗ LinearMap.snd 𝕜 _ _) -
      LinearMap.snd 𝕜 𝕜 𝕜 ∘ₗ LinearMap.snd 𝕜 _ _
  have hb : ∀ i x, b (some i) x = x.1 i - ∑ j, A i j * x.1 j - d i * x.2.1 - x.2.2 :=
    fun i x => by simp [b, LinearMap.sum_apply]
  have hb0 : ∀ x, b none x = x.2.1 := fun x => by simp [b]
  obtain ⟨z, hz, hzb⟩ := LinearMap.exists_nonneg_eq_sum_of_forall_nonneg b
    (-(LinearMap.snd 𝕜 𝕜 𝕜 ∘ₗ LinearMap.snd 𝕜 (ι → 𝕜) (𝕜 × 𝕜))) fun x hx => by
      by_contra hneg
      have hs : 0 < x.2.2 := by simpa using hneg
      have ht : 0 ≤ x.2.1 := by simpa [hb0] using hx none
      set S : 𝕜 := 1 + ∑ i, |d i| with hS
      have hS1 : 0 < S := by
        have : 0 ≤ ∑ i, |d i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        linarith
      have hSd : ∀ i, d i < S := fun i => by
        have := Finset.single_le_sum (f := fun i => |d i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)
        have h2 := le_abs_self (d i)
        linarith
      set r := x.2.1 + x.2.2 / S with hr
      have hr0 : 0 < r := by
        have := div_pos hs hS1
        linarith
      obtain ⟨i, hi⟩ := hno fun j => x.1 j / r
      have h1 := hx (some i)
      rw [hb] at h1
      have h2 : ∑ j, A i j * (x.1 j / r) = (∑ j, A i j * x.1 j) / r := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h2, div_le_iff₀ hr0, add_mul, div_mul_cancel₀ _ hr0.ne'] at hi
      have h4 : d i * (x.2.2 / S) < x.2.2 := by
        rw [mul_div_assoc', div_lt_iff₀ hS1, mul_comm]
        exact mul_lt_mul_of_pos_left (hSd i) hs
      have h5 : d i * r = d i * x.2.1 + d i * (x.2.2 / S) := by rw [hr]; ring
      linarith
  have hzs : ∑ i, z (some i) = 1 := by
    have h := hzb (0, 0, 1)
    rw [Fintype.sum_option] at h
    simp only [hb, hb0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub,
      LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.snd_apply, mul_neg, mul_one,
      Finset.sum_neg_distrib, zero_add, neg_inj] at h
    exact h.symm
  refine ⟨fun i => z (some i), fun i => hz _, fun h0 => ?_, fun j => ?_, ?_⟩
  · have : ∑ i, z (some i) = 0 := Finset.sum_eq_zero fun i _ => congrFun h0 i
    rw [hzs] at this
    exact one_ne_zero this
  · have h := hzb (Pi.single j 1, 0, 0)
    rw [Fintype.sum_option] at h
    simp only [hb, hb0, mul_zero, sub_zero, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.snd_apply, neg_zero, mul_sub, Finset.sum_sub_distrib, zero_add] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    linarith
  · have h := hzb (0, 1, 0)
    rw [Fintype.sum_option] at h
    simp only [hb, hb0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub,
      mul_one, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.snd_apply, neg_zero, mul_neg,
      Finset.sum_neg_distrib] at h
    have := hz none
    linarith

/-- **The two sides of the strict alternative exclude each other**: with `d + A f < f` at every
index, no nonzero nonnegative `z` with `z A = z` has `z · d ≥ 0`. -/
theorem not_exists_invariant_of_lt {A : ι → ι → 𝕜} {d f : ι → 𝕜}
    (hf : ∀ i, d i + ∑ j, A i j * f j < f i) :
    ¬ ∃ z : ι → 𝕜, (∀ i, 0 ≤ z i) ∧ z ≠ 0 ∧ (∀ j, ∑ i, z i * A i j = z j) ∧
        0 ≤ ∑ i, z i * d i := by
  rintro ⟨z, hz, hz0, hzA, hzd⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
  have h : ∑ i, z i * (d i + ∑ j, A i j * f j) < ∑ i, z i * f i :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i).le (hz i))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hf i) (lt_of_le_of_ne (hz i) (Ne.symm hi))⟩
  rw [sum_mul_add_of_invariant hzA] at h
  linarith

/-- **A closed set where the correction is a subsolution**: for `A ≥ 0` with row sums at most one
and a nonzero `z ≥ 0` with `z A = z` and `z · d ≥ 0`, some nonempty set of indices is not left by
`A`, has row sums one, and carries an `f` with `f ≤ d + A f`. -/
theorem exists_closed_subsolution {A : ι → ι → 𝕜} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ 1) {d z : ι → 𝕜} (hz : ∀ i, 0 ≤ z i) (hz0 : z ≠ 0)
    (hzA : ∀ j, ∑ i, z i * A i j = z j) (hzd : 0 ≤ ∑ i, z i * d i) :
    ∃ C : Set ι, C.Nonempty ∧ (∀ i ∈ C, ∀ j ∉ C, A i j = 0) ∧ (∀ i ∈ C, ∑ j, A i j = 1) ∧
      ∃ f : ι → 𝕜, ∀ i ∈ C, f i ≤ d i + ∑ j, A i j * f j := by
  classical
  induction hn : (Finset.univ.filter fun i => z i ≠ 0).card using Nat.strong_induction_on
    generalizing z with
  | _ n ih =>
  subst hn
  set C : Set ι := {i | z i ≠ 0} with hC
  have hclosed : ∀ i ∈ C, ∀ j ∉ C, A i j = 0 := fun i hi j hj => by
    have hj0 : z j = 0 := by simpa [hC] using hj
    have h := hzA j
    rw [hj0, Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hz i) (hA i j)] at h
    exact (mul_eq_zero.1 (h i (Finset.mem_univ i))).resolve_left hi
  have hone : ∀ i ∈ C, ∑ j, A i j = 1 := fun i hi => by
    have h : ∑ i, z i * (1 - ∑ j, A i j) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => hzA j, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hz i) (sub_nonneg.2 (hrow i))] at h
    have := (mul_eq_zero.1 (h i (Finset.mem_univ i))).resolve_left hi
    linarith
  rcases exists_le_or_exists_invariant (fun i j => if i ∈ C then A i j else 0)
    (fun i => if i ∈ C then -d i else 0) with ⟨g, hg⟩ | ⟨w, hw, hwA, hwd⟩
  · refine ⟨C, Function.ne_iff.1 hz0, hclosed, hone, fun i => -g i, fun i hi => ?_⟩
    have h := hg i
    simp only [if_pos hi] at h
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  -- otherwise `z` is not of least support
  have hwC : ∀ j ∉ C, w j = 0 := fun j hj => by
    rw [← hwA j]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · rw [hclosed i hi j hj, mul_zero]
    · exact mul_zero _
  have hwA' : ∀ j, ∑ i, w i * A i j = w j := fun j => by
    rw [← hwA j]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · rw [hwC i hi, zero_mul, zero_mul]
  have hwd' : ∑ i, w i * d i < 0 := by
    have : ∑ i, w i * (if i ∈ C then -d i else 0) = -∑ i, w i * d i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hi
      · ring
      · rw [hwC i hi]; ring
    rw [this] at hwd
    linarith
  have hS : (Finset.univ.filter fun i => 0 < w i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h0 : ∀ i, w i = 0 := fun i => le_antisymm (not_lt.1 (h (Finset.mem_univ i))) (hw i)
    simp [h0] at hwd'
  obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image _ (fun i => z i / w i) hS
  have hwk : 0 < w k := (Finset.mem_filter.1 hk).2
  have hkC : k ∈ C := by
    by_contra h
    exact hwk.ne' (hwC k h)
  have hzk : 0 < z k := lt_of_le_of_ne (hz k) (Ne.symm hkC)
  set t := z k / w k with ht
  have ht0 : 0 < t := div_pos hzk hwk
  have hz' : ∀ i, 0 ≤ z i - t * w i := fun i => by
    rcases (hw i).eq_or_lt with h | h
    · rw [← h, mul_zero, sub_zero]; exact hz i
    · have := hkmin i (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      rw [le_div_iff₀ h] at this
      linarith
  have hd' : 0 < ∑ i, (z i - t * w i) * d i := by
    have : ∑ i, (z i - t * w i) * d i = ∑ i, z i * d i - t * ∑ i, w i * d i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos ht0) hwd']
  refine ih _ ?_ (z := fun i => z i - t * w i) hz' (fun h0 => ?_) (fun j => ?_) hd'.le rfl
  · refine Finset.card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, fun h => hi.2 ?_⟩
      rw [h, hwC i (by simpa [hC] using h), mul_zero, sub_zero]
    · have := (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ k, hkC⟩))).2
      apply this
      rw [ht, div_mul_cancel₀ _ hwk.ne', sub_self]
  · have h1 : ∀ i, z i - t * w i = 0 := fun i => congrFun h0 i
    simp [h1] at hd'
  · simp only [sub_mul, Finset.sum_sub_distrib, hzA j, mul_assoc, ← Finset.mul_sum, hwA' j]

end DriftAlternative

end
