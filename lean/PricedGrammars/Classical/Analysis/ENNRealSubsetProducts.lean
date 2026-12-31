/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Products over the subsets kept by independent thinning, in `[0, ∞]`

Keep every point `i` of a finite type independently with probability `t`. The mean of a product
`Π_{i ∈ A} u(i)` over the kept set `A` is `Π_i ((1 − t) + t u(i))`; with `u ≤ 1` and `t ≤ 1` it lies
above `Π_i u(i)`, the product when every point is kept.

## Main results

* `ENNReal.sum_pow_mul_pow_mul_prod_eq_prod` — `Σ_A t^{|A|}(1 − t)^{N − |A|} Π_{i ∈ A} u(i) =
  Π_i ((1 − t) + t u(i))`; no hypothesis.
* `ENNReal.prod_le_prod_tsub_add_mul` — for `t ≤ 1` and `u ≤ 1`,
  `Π_i u(i) ≤ Π_i ((1 − t) + t u(i))`.

## Modeling decisions

* `1 − t` is the subtraction of `ℝ≥0∞`; the identity holds at every `t` as an identity of the
  commutative semiring, and the comparison carries `t ≤ 1`.

## Scope

Only these finite identities.

## Tags

ENNReal, independent thinning, binomial, product, subsets
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

/-- **The mean of a product over the kept set**:
`Σ_A t^{|A|}(1 − t)^{N − |A|} Π_{i ∈ A} u(i) = Π_i ((1 − t) + t u(i))`. -/
theorem sum_pow_mul_pow_mul_prod_eq_prod {ι : Type*} [Fintype ι] (t : ℝ≥0∞) (u : ι → ℝ≥0∞) :
    ∑ A : Finset ι, t ^ A.card * (1 - t) ^ (Fintype.card ι - A.card) * ∏ i ∈ A, u i =
      ∏ i, ((1 - t) + t * u i) := by
  classical
  simp_rw [add_comm (1 - t)]
  rw [Finset.prod_add, ← Finset.powerset_univ]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ_sdiff]
  ring

/-- **Keeping fewer points raises a product of factors at most one**: for `t ≤ 1` and `u ≤ 1`,
`Π_i u(i) ≤ Π_i ((1 − t) + t u(i))`. -/
theorem prod_le_prod_tsub_add_mul {ι : Type*} [Fintype ι] {t : ℝ≥0∞} (ht : t ≤ 1)
    {u : ι → ℝ≥0∞} (hu : ∀ i, u i ≤ 1) : ∏ i, u i ≤ ∏ i, ((1 - t) + t * u i) := by
  refine Finset.prod_le_prod' fun i _ => ?_
  calc u i = (t + (1 - t)) * u i := by rw [add_tsub_cancel_of_le ht, one_mul]
    _ = t * u i + (1 - t) * u i := add_mul _ _ _
    _ ≤ t * u i + (1 - t) * 1 := by gcongr; exact hu i
    _ = (1 - t) + t * u i := by rw [mul_one, add_comm]

end ENNReal
