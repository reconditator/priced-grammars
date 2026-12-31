/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A decreasing summable sequence decays faster than the reciprocal of the index

For a decreasing sequence `x` in `[0, ∞]` with finite sum, `(A + 2kU) x_{2k}` comes as close to zero
as wanted, since `k x_{2k}` is at most the sum of `x` from index `k` on.

## Main results

* `ENNReal.iInf_mul_eq_zero_of_antitone` — `inf_k (A + 2kU) x_{2k} = 0`, `A` and `U` natural.

## Modeling decisions

* The conclusion is an infimum over the even indices, the form a computable upper bound uses.

## Scope

* No rate of convergence is stated, and nothing for a sequence that is not decreasing.

## Tags

summable sequence, antitone, decay
-/

@[expose] public section

open scoped ENNReal

open Filter Topology

namespace ENNReal

/-- **A decreasing summable sequence is `o(1/k)`, in infimum form**: for an antitone `x` with finite
sum and natural numbers `A`, `U`, `inf_k (A + 2kU) x_{2k} = 0`. -/
theorem iInf_mul_eq_zero_of_antitone {x : ℕ → ℝ≥0∞} (hx : Antitone x) (hs : ∑' k, x k ≠ ⊤)
    (A U : ℕ) : ⨅ k, ((A + 2 * k * U : ℕ) : ℝ≥0∞) * x (2 * k) = 0 := by
  have h1 : Tendsto (fun k ↦ x (2 * k)) atTop (𝓝 0) :=
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs).comp
      (tendsto_atTop_mono (fun k ↦ by simp only [id]; omega) tendsto_id)
  have h2 := ENNReal.tendsto_sum_nat_add x hs
  have h3 : Tendsto (fun k ↦ (A : ℝ≥0∞) * x (2 * k) + (2 * U : ℕ) * ∑' i, x (i + k)) atTop
      (𝓝 0) := by
    have ha := ENNReal.Tendsto.const_mul (a := (A : ℝ≥0∞)) h1 (Or.inr (ENNReal.natCast_ne_top _))
    have hb := ENNReal.Tendsto.const_mul (a := ((2 * U : ℕ) : ℝ≥0∞)) h2
      (Or.inr (ENNReal.natCast_ne_top _))
    simpa using ha.add hb
  refine le_antisymm (ge_of_tendsto' h3 fun k ↦ (iInf_le _ k).trans ?_) zero_le
  have h4 : (k : ℝ≥0∞) * x (2 * k) ≤ ∑' i, x (i + k) := by
    calc (k : ℝ≥0∞) * x (2 * k) = ∑ _i ∈ Finset.range k, x (2 * k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range k, x (i + k) := Finset.sum_le_sum fun i hi ↦
          hx (by have := Finset.mem_range.1 hi; omega)
      _ ≤ _ := ENNReal.sum_le_tsum _
  calc ((A + 2 * k * U : ℕ) : ℝ≥0∞) * x (2 * k)
      = A * x (2 * k) + (2 * U : ℕ) * (k * x (2 * k)) := by push_cast; ring
    _ ≤ _ := by gcongr

end ENNReal

end
