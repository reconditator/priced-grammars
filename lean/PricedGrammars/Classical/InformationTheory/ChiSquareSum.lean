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
# The second moment of a density as one plus a chi-squared divergence

For two families `a` and `b` with sum one, `b` positive, the sum `Σ a²/b` is the second moment of
the density `a/b` under `b`, and it equals `1 + Σ (a − b)²/b`: one plus the chi-squared divergence
of `a` from `b`.

## Main results

* `InformationTheory.sum_sq_div_eq_one_add` — the identity for real families of sum one on a
  finite type, `b` positive; `a` may have any sign.
* `InformationTheory.tsum_ofReal_sq_div_eq_one_add` — the identity for nonnegative families of
  sum one on any type, `b` positive, in `[0, ∞]`; both sides may be infinite.

## Modeling decisions

* The divergence is written out as a sum; no definition is made of it here.
* The families of the series form are real and enter `[0, ∞]` through `ENNReal.ofReal`.

## Scope

* The second family is positive everywhere; a family `b` that vanishes somewhere is not treated.

## Tags

chi-squared divergence, second moment, density
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace InformationTheory

/-- For two families summing to one, the second positive, `Σ a²/b = 1 + Σ (a − b)²/b`. -/
theorem sum_sq_div_eq_one_add {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hb : ∀ i, 0 < b i)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1) :
    ∑ i, a i ^ 2 / b i = 1 + ∑ i, (a i - b i) ^ 2 / b i := by
  have h : ∀ i, (a i - b i) ^ 2 / b i = a i ^ 2 / b i - 2 * a i + b i := fun i => by
    have := (hb i).ne'
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ha1, hb1]
  ring

/-- For two nonnegative families with sum one in `[0, ∞]`, the second positive,
`Σ a²/b = 1 + Σ (a − b)²/b`. -/
theorem tsum_ofReal_sq_div_eq_one_add {ι : Type*} {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (ha1 : ∑' i, ENNReal.ofReal (a i) = 1) (hb1 : ∑' i, ENNReal.ofReal (b i) = 1) :
    ∑' i, ENNReal.ofReal (a i ^ 2 / b i) = 1 + ∑' i, ENNReal.ofReal ((a i - b i) ^ 2 / b i) := by
  have h : ∀ i, ENNReal.ofReal (a i ^ 2 / b i) + ENNReal.ofReal (b i) =
      ENNReal.ofReal ((a i - b i) ^ 2 / b i) + (ENNReal.ofReal (a i) + ENNReal.ofReal (a i)) := by
    intro i
    have h1 := (hb i).ne'
    rw [← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (hb i).le) (hb i).le,
      ← ENNReal.ofReal_add (ha i) (ha i), ← ENNReal.ofReal_add
        (div_nonneg (sq_nonneg _) (hb i).le) (add_nonneg (ha i) (ha i))]
    congr 1
    field_simp
    ring
  have h2 : ∑' i, _ = ∑' i, _ := tsum_congr h
  simp only [ENNReal.tsum_add, ha1, hb1] at h2
  rw [← add_assoc] at h2
  rw [(ENNReal.add_left_inj ENNReal.one_ne_top).1 h2, add_comm]

end InformationTheory
