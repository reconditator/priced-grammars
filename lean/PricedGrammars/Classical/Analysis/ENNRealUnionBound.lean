/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import PricedGrammars.Classical.Order.MonomialBounds

/-!
# The union bound for products of numbers in `[0, 1]`, in `[0, ∞]`

For numbers `g i ≤ 1` the complement of a product is at most the sum of the complements:
`1 ≤ Π_i g i + Σ_i (1 − g i)`, written without subtraction on the left. This module states it for
a power and for a finitely supported multiplicity `b : ι →₀ ℕ`, where it reads
`1 ≤ Π_i t i ^ b i + Σ_i b i · (1 − t i)` with the sum taken over all of `ι`. The form for a finite
product is `ENNReal.one_le_prod_add_sum`.

## Main results

* `ENNReal.one_le_pow_add_mul_tsub` — `1 ≤ a ^ k + k · (1 − a)` for `a ≤ 1`.
* `Finsupp.one_le_prod_pow_add_tsum` — `1 ≤ Π_i t i ^ b i + Σ' i, b i · (1 − t i)` for `t ≤ 1`.

## Modeling decisions

* The bound is stated as `1 ≤ product + sum` so that no truncated subtraction appears on the side
  of the product; `1 − a` with `a ≤ 1` is the exact complement.

## Scope

* Only the inequality is proved; no equality case and no bound in the other direction (the
  Bonferroni lower bounds) is given.

## Tags

union bound, product, complement, ENNReal
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- `1 ≤ a ^ k + k · (1 − a)` for `a ≤ 1`: the union bound for a power. -/
theorem one_le_pow_add_mul_tsub {a : ℝ≥0∞} (ha : a ≤ 1) (k : ℕ) : 1 ≤ a ^ k + k * (1 - a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (1 : ℝ≥0∞) ≤ a ^ k + k * (1 - a) := ih
      _ = a ^ k * (a + (1 - a)) + k * (1 - a) := by rw [add_tsub_cancel_of_le ha, mul_one]
      _ ≤ a ^ (k + 1) + (1 - a) + k * (1 - a) := by
          rw [mul_add, pow_succ]
          gcongr
          exact mul_le_of_le_one_left' (pow_le_one₀ bot_le ha)
      _ = a ^ (k + 1) + ((k + 1 : ℕ) : ℝ≥0∞) * (1 - a) := by push_cast; ring

end ENNReal

namespace Finsupp

/-- **The union bound for a product with multiplicities**: for `t ≤ 1` and a finitely supported
`b : ι →₀ ℕ`, `1 ≤ Π_i t i ^ b i + Σ' i, b i · (1 − t i)`. -/
theorem one_le_prod_pow_add_tsum {ι : Type*} (b : ι →₀ ℕ) {t : ι → ℝ≥0∞} (ht : t ≤ 1) :
    1 ≤ (b.prod fun i k => t i ^ k) + ∑' i, (b i : ℝ≥0∞) * (1 - t i) := by
  rw [Finsupp.prod, tsum_eq_sum (s := b.support) fun i hi => by
    rw [Finsupp.notMem_support_iff.mp hi, Nat.cast_zero, zero_mul]]
  exact ENNReal.one_le_prod_add_sum _ _ _ (fun i => pow_le_one₀ bot_le (ht i))
    (fun i => ENNReal.one_le_pow_add_mul_tsub (ht i) (b i))

end Finsupp
