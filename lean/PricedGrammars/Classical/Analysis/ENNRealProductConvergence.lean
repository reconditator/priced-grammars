/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Analysis.ENNRealProductDivergence

/-!
# Convergent sums keep products of complements positive, in `[0, ∞]`

The Weierstrass product inequality `1 − Σ_{i∈s} a i ≤ Π_{i∈s} (1 − a i)` holds for every finite
family in `[0, ∞]` with truncated subtraction, with no hypothesis. Consequently, when every
`a i < 1` and `Σ_i a i < ∞`, the partial products `Π_{i<n}(1 − a i)` stay above a positive
constant: their infimum is positive. Together with the divergent case
(`ENNReal.tendsto_prod_one_sub_of_tsum_eq_top`) this decides when the infinite product of the
complements vanishes.

## Main results

* `ENNReal.one_sub_sum_le_prod_one_sub` — `1 − Σ_{i∈s} a i ≤ Π_{i∈s} (1 − a i)`; no hypothesis.
* `ENNReal.iInf_prod_one_sub_pos` — every `a i < 1` and `Σ_i a i ≠ ∞` give
  `0 < ⨅_n Π_{i<n}(1 − a i)`.
* `ENNReal.iInf_prod_one_sub_eq_zero_iff` — for `a i < 1`: `⨅_n Π_{i<n}(1 − a i) = 0` iff
  `Σ_i a i = ∞`.

## Modeling decisions

* Values in `[0, ∞]` with truncated subtraction; the infinite product is read as the infimum of
  the partial products, which decrease when every factor is at most one. The real form with
  `b i = 1 − a i` is `Finset.one_sub_sum_le_prod`.

## Scope

* The strict bound `a i < 1` is needed in the positivity statement (one factor `0` kills the
  product whatever the sum). No rate and no value of the product is given.

## Tags

infinite product, convergent series, Weierstrass product inequality, complement, ENNReal
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal

namespace ENNReal

/-- `1 − a·b ≤ (1 − a) + (1 − b)` in `[0, ∞]`, with no hypothesis. -/
theorem one_sub_mul_le_add (a b : ℝ≥0∞) : 1 - a * b ≤ (1 - a) + (1 - b) := by
  rcases le_total a 1 with ha | ha
  · rcases le_total b 1 with hb | hb
    · rw [tsub_le_iff_right]
      calc (1 : ℝ≥0∞) = (1 - a) + a * ((1 - b) + b) := by
            rw [tsub_add_cancel_of_le hb, mul_one, tsub_add_cancel_of_le ha]
        _ = (1 - a) + a * (1 - b) + a * b := by ring
        _ ≤ (1 - a) + (1 - b) + a * b := by
            gcongr
            exact mul_le_of_le_one_left' ha
    · calc 1 - a * b ≤ 1 - a := tsub_le_tsub_left (le_mul_of_one_le_right' hb) 1
        _ ≤ (1 - a) + (1 - b) := le_self_add
  · calc 1 - a * b ≤ 1 - b := tsub_le_tsub_left (le_mul_of_one_le_left' ha) 1
      _ ≤ (1 - a) + (1 - b) := le_add_self

/-- **The Weierstrass product inequality** in `[0, ∞]`: `1 − Σ_{i∈s} a i ≤ Π_{i∈s} (1 − a i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  have h := Finset.apply_prod_le_sum_apply s (f := fun i => 1 - a i) (fun x : ℝ≥0∞ => 1 - x)
    (by simp) one_sub_mul_le_add
  have h' : 1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i :=
    h.trans (Finset.sum_le_sum fun i _ => tsub_tsub_le_tsub_add.trans (by simp))
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) ≤ (1 - ∏ i ∈ s, (1 - a i)) + ∏ i ∈ s, (1 - a i) := le_tsub_add
    _ ≤ ∑ i ∈ s, a i + ∏ i ∈ s, (1 - a i) := add_le_add h' le_rfl
    _ = ∏ i ∈ s, (1 - a i) + ∑ i ∈ s, a i := add_comm _ _

/-- **A convergent sum keeps the product of the complements positive**: if every `a i < 1` and
`Σ_i a i ≠ ∞`, then `0 < ⨅_n Π_{i<n}(1 − a i)`. -/
theorem iInf_prod_one_sub_pos {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i < 1) (hs : ∑' i, a i ≠ ⊤) :
    0 < ⨅ n, ∏ i ∈ range n, (1 - a i) := by
  obtain ⟨N, hN⟩ : ∃ N, ∑' i, a (i + N) < 1 :=
    ((ENNReal.tendsto_sum_nat_add a hs).eventually (gt_mem_nhds one_pos)).exists
  set c := ∏ i ∈ range N, (1 - a i)
  have hc : 0 < c :=
    pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => (tsub_pos_of_lt (ha i)).ne')
  have hle1 : ∀ i, 1 - a i ≤ 1 := fun _ => tsub_le_self
  have hbound : ∀ n, c * (1 - ∑' i, a (i + N)) ≤ ∏ i ∈ range n, (1 - a i) := by
    intro n
    rcases le_total n N with hn | hn
    · calc c * (1 - ∑' i, a (i + N)) ≤ c := mul_le_of_le_one_right' tsub_le_self
        _ = (∏ i ∈ range n, (1 - a i)) * ∏ i ∈ Ico n N, (1 - a i) :=
            (prod_range_mul_prod_Ico _ hn).symm
        _ ≤ ∏ i ∈ range n, (1 - a i) :=
            mul_le_of_le_one_right' (prod_le_one' fun i _ => hle1 i)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [prod_range_add]
      refine mul_le_mul_right ?_ _
      calc 1 - ∑' i, a (i + N) ≤ 1 - ∑ i ∈ range j, a (N + i) := by
            refine tsub_le_tsub_left ?_ 1
            simp_rw [add_comm N]
            exact ENNReal.sum_le_tsum _
        _ ≤ ∏ i ∈ range j, (1 - a (N + i)) := one_sub_sum_le_prod_one_sub _ _
  exact (ENNReal.mul_pos hc.ne' (tsub_pos_of_lt hN).ne').trans_le (le_iInf hbound)

/-- **When the product of the complements vanishes**: for `a i < 1`,
`⨅_n Π_{i<n}(1 − a i) = 0` iff `Σ_i a i = ∞`. -/
theorem iInf_prod_one_sub_eq_zero_iff {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i < 1) :
    ⨅ n, ∏ i ∈ range n, (1 - a i) = 0 ↔ ∑' i, a i = ⊤ := by
  refine ⟨fun h => by_contra fun hs => (iInf_prod_one_sub_pos ha hs).ne' h, fun hs => ?_⟩
  refine le_antisymm ?_ zero_le
  exact ge_of_tendsto' (tendsto_prod_one_sub_of_tsum_eq_top (fun i => (ha i).le) hs)
    fun n => iInf_le _ n

end ENNReal
