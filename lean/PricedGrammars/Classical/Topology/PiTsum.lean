/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Factorizing a tsum over a finite dependent product

For a finite index type `ι` and arbitrary (possibly countably infinite) fibres
`β i`, an unordered sum over the dependent product `∀ i, β i` of a product of
per-coordinate weights factors into the product of the per-coordinate sums:

`∑' (f : ∀ i, β i), ∏ i, g i (f i) = ∏ i, ∑' b, g i b`

This is the "independent coordinates" identity, in `ℝ≥0∞`.

## Main results

* `ENNReal.prod_iSup_finset` — a finite product of tsums is the supremum of the finite
  products of finite partial sums.
* `ENNReal.tsum_pi_prod_le` — the easy direction.
* `ENNReal.tsum_pi_prod` — the identity, for a `Fintype` index.
* `ENNReal.tsum_pi_prod_graded` — the same identity graded by a per-coordinate size: the
  sum over families of total size `m` as a sum over size profiles totalling `m`.
* `ENNReal.tsum_pi_prod_mul_sum` — when every coordinate weight `a i` has total sum one, the sum
  over tuples of `(∏ i, a i (f i)) · Σ i, b i (f i)` is `Σ i, ∑' x, a i x · b i x`.
* `ENNReal.tsum_pi_prod_mul_sum_mul_counts` — a mean given two counts passes from the factors to the
  product: if in each factor the sums of `a j` under the masses `w j` are `g` times those of a count
  `v j`, against every function of the counts `e j` and `v j`, the same holds of the sums over the
  factors.
* `ENNReal.tsum_pi_ite_sum_eq` — summing a product over the families whose statistic adds up to
  `j` is summing, over the splittings `z` of `j`, the product of the per-factor sums at `z i`.

## Modeling decisions

* Everything is stated in `ℝ≥0∞`, where every family is summable (`ENNReal.summable`), so
  no summability hypothesis appears and the identities hold with `⊤` allowed on either side.
* The fibres `β i` are arbitrary types; only the index type `ι` is finite.
* "Weight" here is a generic nonnegative function `g i`; no probabilistic meaning is
  assumed.

## Scope

* The index type must be finite (`Fintype ι`); infinite products are not treated.
* Only `ℝ≥0∞`-valued functions are covered; real-valued or signed versions, which would
  need summability hypotheses, are not stated here.

## Tags

tsum, dependent product, independent coordinates, extended nonnegative reals
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

/-- A finite product of tsums is the supremum, over choices of a finite subset
in each coordinate, of the corresponding finite products. The supremum is over a
directed family, which is what lets it pass through the product. -/
theorem prod_iSup_finset {ι : Type*} {β : ι → Type*}
    (g : ∀ i, β i → ℝ≥0∞) (s : Finset ι) :
    ∏ i ∈ s, (∑' b, g i b)
      = ⨆ t : (∀ i, Finset (β i)), ∏ i ∈ s, ∑ b ∈ t i, g i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, ENNReal.tsum_eq_iSup_sum, ENNReal.iSup_mul]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun ta => ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun t => ?_
        refine le_iSup_of_le (Function.update t a ta) ?_
        rw [Finset.prod_insert ha, Function.update_self]
        refine le_of_eq (congrArg _ ?_)
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
      · refine iSup_le fun t => ?_
        rw [Finset.prod_insert ha]
        refine le_iSup_of_le (t a) ?_
        rw [ENNReal.mul_iSup]
        exact le_iSup_of_le t le_rfl

/-- The easy direction: every finite partial sum on the left is dominated by the
product of the coordinate tsums. -/
theorem tsum_pi_prod_le {ι : Type*} [Fintype ι] {β : ι → Type*}
    (g : ∀ i, β i → ℝ≥0∞) :
    ∑' f : (∀ i, β i), ∏ i, g i (f i) ≤ ∏ i, ∑' b, g i b := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hsub : s ⊆ Fintype.piFinset fun i => s.image (fun f => f i) := by
    intro f hf
    simp only [Fintype.mem_piFinset, Finset.mem_image]
    exact fun i => ⟨f, hf, rfl⟩
  calc ∑ f ∈ s, ∏ i, g i (f i)
      ≤ ∑ f ∈ Fintype.piFinset fun i => s.image (fun f => f i), ∏ i, g i (f i) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∏ i, ∑ b ∈ s.image (fun f => f i), g i b := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, ∑' b, g i b := Finset.prod_le_prod' fun i _ => ENNReal.sum_le_tsum _

/-- **Independent coordinates.** A tsum over a finite dependent product of a
product of per-coordinate weights factors as the product of the per-coordinate
tsums. -/
theorem tsum_pi_prod {ι : Type*} [Fintype ι] {β : ι → Type*}
    (g : ∀ i, β i → ℝ≥0∞) :
    ∑' f : (∀ i, β i), ∏ i, g i (f i) = ∏ i, ∑' b, g i b := by
  classical
  refine le_antisymm (tsum_pi_prod_le g) ?_
  rw [prod_iSup_finset g Finset.univ]
  refine iSup_le fun t => ?_
  rw [Finset.prod_univ_sum]
  exact ENNReal.sum_le_tsum _

/-- **The graded factorisation of a `Π`-indexed sum in `[0, ∞]`.** Each coordinate `i` carries a
size `sz i` and a weight `g i`. Summing the product of the weights over the families whose sizes
add up to `m` is the same as summing, over the size profiles `f` totalling `m`, the product over
`i` of the sum of `g i` over the elements of size `f i`. Totalled over `m` this is
`ENNReal.tsum_pi_prod`. -/
theorem tsum_pi_prod_graded {ι : Type*} [Fintype ι] {α : ι → Type*}
    (sz : ∀ i, α i → ℕ) (g : ∀ i, α i → ℝ≥0∞) (m : ℕ) :
    (∑' c : ∀ i, α i, if ∑ i, sz i (c i) = m then ∏ i, g i (c i) else 0)
      = ∑' f : {f : ι → ℕ // ∑ i, f i = m},
          ∏ i, ∑' b : α i, if sz i b = f.val i then g i b else 0 := by
  classical
  have hfac : ∀ f : {f : ι → ℕ // ∑ i, f i = m},
      (∏ i, ∑' b : α i, if sz i b = f.val i then g i b else 0)
        = ∑' c : ∀ i, α i, ∏ i, if sz i (c i) = f.val i then g i (c i) else 0 :=
    fun f => (ENNReal.tsum_pi_prod fun i b => if sz i b = f.val i then g i b else 0).symm
  rw [tsum_congr hfac, ENNReal.tsum_comm]
  refine tsum_congr fun c => ?_
  have hterm : ∀ f : {f : ι → ℕ // ∑ i, f i = m},
      (∏ i, if sz i (c i) = f.val i then g i (c i) else 0)
        = if f.val = fun i => sz i (c i) then ∏ i, g i (c i) else 0 := by
    intro f
    by_cases hf : f.val = fun i => sz i (c i)
    · rw [if_pos hf]
      exact Finset.prod_congr rfl fun i _ => if_pos (by rw [hf])
    · rw [if_neg hf]
      obtain ⟨i, hi⟩ : ∃ i, f.val i ≠ sz i (c i) := by
        by_contra hcon
        exact hf (funext fun i => not_not.mp fun h => hcon ⟨i, h⟩)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h => hi h.symm)
  rw [tsum_congr hterm]
  by_cases hm : ∑ i, sz i (c i) = m
  · rw [if_pos hm,
      tsum_eq_single ⟨fun i => sz i (c i), hm⟩ fun f hf => if_neg fun h => hf (Subtype.ext h),
      if_pos rfl]
  · rw [if_neg hm]
    refine (ENNReal.tsum_eq_zero.mpr fun f => if_neg fun h => hm ?_).symm
    have hsum : ∑ i, sz i (c i) = ∑ i, f.val i := by rw [h]
    exact hsum.trans f.2

open Filter Topology in
open scoped BigOperators in
/-- **One distinguished coordinate of a product of unit masses.** If every coordinate weight `a i`
has total mass one, the weighted sum over tuples of a sum of coordinate statistics is the sum of
the single-coordinate expectations. -/
theorem tsum_pi_prod_mul_sum {ι : Type*} [Fintype ι] {β : ι → Type*}
    (a b : (i : ι) → β i → ENNReal) (ha : ∀ (i : ι), ∑' (x : β i), a i x = (1 : ENNReal)) :
    ∑' (f : (i : ι) → β i), (∏ i, a i (f i)) * ∑ i, b i (f i) =
      ∑ i, ∑' (x : β i), a i x * b i x := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrw : ∀ f : ∀ j, β j, (∏ j, a j (f j)) * b i (f i) =
      ∏ j, (if j = i then a j (f j) * b j (f j) else a j (f j)) := by
    intro f
    rw [← Finset.mul_prod_erase _ (fun j => a j (f j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => if j = i then a j (f j) * b j (f j) else a j (f j))
        (Finset.mem_univ i), if_pos rfl,
      Finset.prod_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
    ring
  simp only [hrw]
  rw [ENNReal.tsum_pi_prod (fun j x => if j = i then a j x * b j x else a j x),
    Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp only [if_neg hj]
    exact ha j
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- **A mean given two counts, over independent factors**: when in each factor the sums of `a` under
the masses `w` are `g` times those of the count `v`, against every function of the counts `e` and
`v`, the same holds of the sums over the factors under the product of the masses. -/
theorem tsum_pi_prod_mul_sum_mul_counts {J : Type*} [Fintype J] {X : J → Type*}
    (w a : ∀ j, X j → ℝ≥0∞)
    (e v : ∀ j, X j → ℕ) (g : ℝ≥0∞)
    (h : ∀ j (φ : ℕ → ℕ → ℝ≥0∞), ∑' x, w j x * (a j x * φ (e j x) (v j x)) =
      g * ∑' x, w j x * (v j x * φ (e j x) (v j x))) (φ : ℕ → ℕ → ℝ≥0∞) :
    ∑' c : (∀ j, X j), (∏ j, w j (c j)) *
        ((∑ j, a j (c j)) * φ (∑ j, e j (c j)) (∑ j, v j (c j))) =
      g * ∑' c : (∀ j, X j), (∏ j, w j (c j)) *
        (((∑ j, v j (c j) : ℕ) : ℝ≥0∞) * φ (∑ j, e j (c j)) (∑ j, v j (c j))) := by
  classical
  have hsplit : ∀ b : ∀ j, X j → ℝ≥0∞, ∑' c : (∀ j, X j), (∏ j, w j (c j)) *
      ((∑ j, b j (c j)) * φ (∑ j, e j (c j)) (∑ j, v j (c j))) =
        ∑ j, ∑' d : (∀ i : {i // i ≠ j}, X i), (∏ i : {i // i ≠ j}, w i (d i)) *
          ∑' x, w j x * (b j x * φ (e j x + ∑ i : {i // i ≠ j}, e i (d i))
            (v j x + ∑ i : {i // i ≠ j}, v i (d i))) := fun b => by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (Equiv.piSplitAt j X).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun d => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    have hj : (Equiv.piSplitAt j X).symm (x, d) j = x := by simp [Equiv.piSplitAt]
    have hi : ∀ i : {i // i ≠ j}, (Equiv.piSplitAt j X).symm (x, d) i = d i := fun i => by
      simp [Equiv.piSplitAt, i.2]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, Fintype.sum_eq_add_sum_subtype_ne _ j,
      Fintype.sum_eq_add_sum_subtype_ne (fun i => v i _) j]
    simp only [hj, hi]
    ring
  rw [hsplit a]
  simp only [Nat.cast_sum]
  rw [hsplit fun j x => (v j x : ℝ≥0∞), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [h j fun m n => φ (m + ∑ i : {i // i ≠ j}, e i (d i)) (n + ∑ i : {i // i ≠ j}, v i (d i))]
  ring

/-- **Splitting an additive constraint over a product of sums**, in `[0, ∞]`: summing a product
over the families `f` whose statistic adds up to `j` is summing, over the splittings `z` of `j`,
the product of the sums over each factor's values with statistic `z i`. -/
theorem tsum_pi_ite_sum_eq {ι : Type*} [Fintype ι] {β : ι → Type*}
    (s : ∀ i, β i → ℕ) (g : ∀ i, β i → ℝ≥0∞) (j : ℕ) :
    ∑' f : ∀ i, β i, (if ∑ i, s i (f i) = j then ∏ i, g i (f i) else 0) =
      ∑' z : ι → ℕ, if ∑ i, z i = j then
        ∏ i, ∑' b : β i, (if s i b = z i then g i b else 0) else 0 := by
  have hz : ∀ z : ι → ℕ, (if ∑ i, z i = j then
      ∏ i, ∑' b : β i, (if s i b = z i then g i b else 0) else 0) =
      ∑' f : ∀ i, β i, if ∑ i, z i = j then
        ∏ i, (if s i (f i) = z i then g i (f i) else 0) else 0 := by
    intro z
    split_ifs
    · exact (ENNReal.tsum_pi_prod fun i b ↦ if s i b = z i then g i b else 0).symm
    · simp
  simp_rw [hz]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun f ↦ ?_
  rw [tsum_eq_single (fun i ↦ s i (f i))]
  · simp
  · intro z hz'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz'
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (Ne.symm hi))
    · rfl

end ENNReal
