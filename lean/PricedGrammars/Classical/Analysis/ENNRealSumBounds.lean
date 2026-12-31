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
# Two elementary bounds on sums in `[0, ∞]`

A series against factors bounded below by `a ∈ (0, ∞)` bounds the plain series:
`Σ_i f i ≤ a⁻¹ Σ_i v i f i`. And `ENNReal.ofReal` of a finite sum of reals (of any sign) lies below
the sum of their images.

## Main results

* `ENNReal.tsum_le_inv_mul_tsum_mul` — `a ≤ v i` at every `i`, `0 < a < ∞`:
  `Σ_i f i ≤ a⁻¹ Σ_i v i f i`.
* `ENNReal.ofReal_sum_le` — `ofReal (Σ_{i ∈ s} f i) ≤ Σ_{i ∈ s} ofReal (f i)`, every finite set.

## Modeling decisions

* Series in `[0, ∞]` need no summability hypothesis; the second bound reads real terms of any
  sign through `ENNReal.ofReal`, which sends negative reals to `0`.

## Scope

* Inequalities only.

## Tags

ENNReal, series, inequality
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- **A series against factors bounded below**: if `a ≤ v i` for every `i` and `0 < a < ∞`,
then `Σ_i f i ≤ a⁻¹ Σ_i v i f i`. -/
theorem tsum_le_inv_mul_tsum_mul {ι : Type*} {f v : ι → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ 0)
    (ha' : a ≠ ⊤) (hv : ∀ i, a ≤ v i) : ∑' i, f i ≤ a⁻¹ * ∑' i, v i * f i := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  calc f i = a⁻¹ * a * f i := by rw [ENNReal.inv_mul_cancel ha ha', one_mul]
    _ ≤ a⁻¹ * (v i * f i) := by
      rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' (hv i) le_rfl)

/-- `ENNReal.ofReal` of a finite sum lies below the sum of the images (terms of any sign). -/
theorem ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)


end ENNReal

end
