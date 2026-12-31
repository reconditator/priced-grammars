/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ENNReal.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Backward linear recurrences in `[0, ∞]`

A sequence `u` in `[0, ∞]` that satisfies `u n ≤ α + β·u (n+1)` at every `n` and grows at most
geometrically, `u n ≤ C·μ^n` with `β·μ < 1`, is bounded by the fixed point of the recurrence:
`u n ≤ α·(1 − β)⁻¹` at every `n`. Unrolling `k` steps gives `u n ≤ α·Σ_{i<k} β^i + β^k·u(n+k)`,
and the remainder is at most `C·μ^n·(β·μ)^k`, which tends to zero.

## Main results

* `ENNReal.le_geom_add_pow_mul_of_le_add_mul` — the unrolled bound
  `u n ≤ α·Σ_{i<k} β^i + β^k·u(n+k)`; no hypothesis beyond the recurrence.
* `ENNReal.le_mul_inv_one_sub_of_le_add_mul` — with `u n ≤ C·μ^n`, `C, μ` finite and `β·μ < 1`:
  `u n ≤ α·(1 − β)⁻¹`.

## Modeling decisions

* Values in `[0, ∞]`; `(1 − β)⁻¹` is `⊤` when `β ≥ 1`, where the bound is the geometric series
  `Σ_i β^i` in `[0, ∞]`.

## Scope

* Only the upper bound; no limit of the sequence is asserted.

## Tags

recurrence, backward iteration, geometric series, ENNReal
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal

namespace ENNReal

/-- **Unrolling a backward recurrence**: if `u n ≤ α + β·u (n+1)` at every `n`, then
`u n ≤ α·Σ_{i<k} β^i + β^k·u (n+k)` for every `k` and `n`. -/
theorem le_geom_add_pow_mul_of_le_add_mul {u : ℕ → ℝ≥0∞} {α β : ℝ≥0∞}
    (hrec : ∀ n, u n ≤ α + β * u (n + 1)) (k n : ℕ) :
    u n ≤ α * ∑ i ∈ range k, β ^ i + β ^ k * u (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    calc u n ≤ α + β * u (n + 1) := hrec n
      _ ≤ α + β * (α * ∑ i ∈ range k, β ^ i + β ^ k * u (n + 1 + k)) := by
          gcongr
          exact ih (n + 1)
      _ = α * ∑ i ∈ range (k + 1), β ^ i + β ^ (k + 1) * u (n + (k + 1)) := by
          rw [sum_range_succ', pow_zero, show n + 1 + k = n + (k + 1) by ring, mul_add,
            mul_add, ← mul_assoc, ← mul_assoc, pow_succ']
          simp only [pow_succ', mul_sum]
          have h : ∀ i, β * α * β ^ i = α * (β * β ^ i) := fun i => by ring
          simp only [h, mul_one]
          ring

/-- **A backward recurrence with geometric growth is bounded by its fixed point**: if
`u n ≤ α + β·u (n+1)` and `u n ≤ C·μ^n` at every `n`, with `C` and `μ` finite and `β·μ < 1`,
then `u n ≤ α·(1 − β)⁻¹` at every `n`. -/
theorem le_mul_inv_one_sub_of_le_add_mul {u : ℕ → ℝ≥0∞} {α β C μ : ℝ≥0∞}
    (hrec : ∀ n, u n ≤ α + β * u (n + 1)) (hbd : ∀ n, u n ≤ C * μ ^ n) (hC : C ≠ ⊤)
    (hμ : μ ≠ ⊤) (hβμ : β * μ < 1) (n : ℕ) : u n ≤ α * (1 - β)⁻¹ := by
  have hlim : Tendsto (fun k : ℕ => α * (1 - β)⁻¹ + C * μ ^ n * (β * μ) ^ k) atTop
      (𝓝 (α * (1 - β)⁻¹)) := by
    have h := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hβμ)
      (Or.inr (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top hμ)) : (0 : ℝ≥0∞) ≠ 0 ∨ C * μ ^ n ≠ ⊤)
    rw [mul_zero] at h
    simpa using h.const_add (α * (1 - β)⁻¹)
  refine ge_of_tendsto' hlim fun k => ?_
  calc u n ≤ α * ∑ i ∈ range k, β ^ i + β ^ k * u (n + k) :=
        le_geom_add_pow_mul_of_le_add_mul hrec k n
    _ ≤ α * (1 - β)⁻¹ + β ^ k * (C * μ ^ (n + k)) := by
        gcongr
        · rw [← ENNReal.tsum_geometric]
          exact ENNReal.sum_le_tsum _
        · exact hbd (n + k)
    _ = α * (1 - β)⁻¹ + C * μ ^ n * (β * μ) ^ k := by
        rw [pow_add, mul_pow]
        ring

end ENNReal
