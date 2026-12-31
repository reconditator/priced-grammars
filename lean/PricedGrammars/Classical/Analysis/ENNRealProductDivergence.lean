/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Divergent sums force vanishing products of complements, in `[0, ∞]`

For numbers `a i ≤ 1` in `[0, ∞]`, the partial products of the complements and the partial sums
satisfy `Π_{i<n}(1 − a i)·(1 + Σ_{i<n} a i) ≤ 1`. Hence, when `Σ_i a i = ∞`, the products
`Π_{i<n}(1 − a i)` tend to zero. The harmonic-type series `Σ_i 1/(a + b·i)` with `a, b` finite
diverges, which gives the case of linearly growing denominators.

## Main results

* `ENNReal.prod_one_sub_mul_one_add_sum_le_one` — `Π_{i<n}(1 − a i)·(1 + Σ_{i<n} a i) ≤ 1` when
  every `a i ≤ 1`.
* `ENNReal.tendsto_prod_one_sub_of_tsum_eq_top` — `a i ≤ 1` and `Σ_i a i = ∞` give
  `Π_{i<n}(1 − a i) → 0`.
* `ENNReal.tsum_inv_add_mul_eq_top` — `Σ_i (a + b·i)⁻¹ = ∞` for finite `a, b`.

## Modeling decisions

* Values in `[0, ∞]` with truncated subtraction; `1 − a` with `a ≤ 1` is the exact complement.
  The bound by `(1 + Σ a)⁻¹` replaces the usual `exp(−Σ a)` and needs no logarithm.

## Scope

* Only the sufficient direction is proved: products of complements may tend to zero with a
  convergent sum when some `a i = 1`, and that case is not discussed.

## Tags

infinite product, divergent series, complement, ENNReal, harmonic series
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal

namespace ENNReal

/-- **One complement factor against one more summand**: for `a ≤ 1`,
`(1 − a)·(t + a) ≤ t` whenever `1 ≤ t`. -/
theorem one_sub_mul_add_le {a t : ℝ≥0∞} (ha : a ≤ 1) (ht : 1 ≤ t) : (1 - a) * (t + a) ≤ t := by
  calc (1 - a) * (t + a) = (1 - a) * t + (1 - a) * a := mul_add _ _ _
    _ ≤ (1 - a) * t + a * t := by
        refine add_le_add le_rfl ?_
        calc (1 - a) * a ≤ 1 * a := mul_le_mul_left tsub_le_self a
          _ = a * 1 := by rw [one_mul, mul_one]
          _ ≤ a * t := mul_le_mul_right ht a
    _ = t := by rw [← add_mul, tsub_add_cancel_of_le ha, one_mul]

/-- **Products of complements against partial sums**: if `a i ≤ 1` for every `i`, then
`Π_{i<n}(1 − a i)·(1 + Σ_{i<n} a i) ≤ 1` for every `n`. -/
theorem prod_one_sub_mul_one_add_sum_le_one {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i ≤ 1) (n : ℕ) :
    (∏ i ∈ range n, (1 - a i)) * (1 + ∑ i ∈ range n, a i) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ, ← add_assoc, mul_assoc]
    calc (∏ i ∈ range n, (1 - a i)) * ((1 - a n) * (1 + ∑ i ∈ range n, a i + a n))
        ≤ (∏ i ∈ range n, (1 - a i)) * (1 + ∑ i ∈ range n, a i) := by
          gcongr
          exact one_sub_mul_add_le (ha n) le_self_add
      _ ≤ 1 := ih

/-- **A divergent sum forces the products of complements to zero**: if `a i ≤ 1` for every `i`
and `Σ_i a i = ∞`, then `Π_{i<n}(1 − a i) → 0`. -/
theorem tendsto_prod_one_sub_of_tsum_eq_top {a : ℕ → ℝ≥0∞} (ha : ∀ i, a i ≤ 1)
    (hs : ∑' i, a i = ⊤) :
    Tendsto (fun n => ∏ i ∈ range n, (1 - a i)) atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => 1 + ∑ i ∈ range n, a i) atTop (𝓝 ⊤) := by
    have h := (ENNReal.tendsto_nat_tsum a).const_add 1
    rwa [hs, add_top] at h
  have hinv : Tendsto (fun n => (1 + ∑ i ∈ range n, a i)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_iff.mpr hsum
    rwa [inv_top] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ => zero_le)
    fun n => ?_
  exact ENNReal.le_inv_iff_mul_le.mpr (prod_one_sub_mul_one_add_sum_le_one ha n)

/-- **The harmonic series diverges in `[0, ∞]`**: `Σ_i (i + 1)⁻¹ = ∞`. -/
theorem tsum_inv_nat_add_one_eq_top : ∑' i : ℕ, ((i : ℝ≥0∞) + 1)⁻¹ = ⊤ := by
  by_contra hne
  have hlim := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop (∑' i : ℕ, ((i : ℝ≥0∞) + 1)⁻¹).toReal).exists
  have hle : ENNReal.ofReal (∑ i ∈ range n, 1 / ((i : ℝ) + 1)) ≤
      ∑' i : ℕ, ((i : ℝ≥0∞) + 1)⁻¹ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine (sum_le_sum fun i _ => le_of_eq ?_).trans (ENNReal.sum_le_tsum (range n))
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  exact absurd ((ENNReal.ofReal_le_iff_le_toReal hne).mp hle) (not_le.mpr hn)

/-- **Linearly growing denominators give a divergent series**: `Σ_i (a + b·i)⁻¹ = ∞` for finite
`a` and `b`. -/
theorem tsum_inv_add_mul_eq_top {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ∑' i : ℕ, (a + b * i)⁻¹ = ⊤ := by
  set c := a + b + 1
  have hc0 : c ≠ 0 := by simp [c]
  have hct : c ≠ ⊤ := by simp [c, ha, hb]
  have hle : ∀ i : ℕ, c⁻¹ * ((i : ℝ≥0∞) + 1)⁻¹ ≤ (a + b * i)⁻¹ := by
    intro i
    rw [← ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
    refine ENNReal.inv_le_inv.mpr ?_
    calc a + b * i ≤ c * i + c * 1 := by
          rw [add_comm (c * i)]
          gcongr
          · rw [mul_one]; exact le_add_right (le_add_right le_rfl)
          · exact le_add_right (le_add_left le_rfl)
      _ = c * (i + 1) := by rw [mul_add]
  refine top_unique ((le_of_eq ?_).trans (ENNReal.tsum_le_tsum hle))
  rw [ENNReal.tsum_mul_left, tsum_inv_nat_add_one_eq_top,
    ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hct)]

end ENNReal
