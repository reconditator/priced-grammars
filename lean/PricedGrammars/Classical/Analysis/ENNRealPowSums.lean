/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Powers over finite sums in `[0, ∞]`: real powers of a sum, and independent keeping of points

Two identities in `ℝ≥0∞` about powers and finite sums:
* a real power of a finite sum of nonnegative exponents is the product of the powers,
  `x ^ (Σ_{i ∈ s} f i) = Π_{i ∈ s} x ^ f i`, with no hypothesis on `x ∈ [0, ∞]`;
* keeping every point of a finite type independently with probability `t ≤ 1`: the weights
  `t^{|A|}(1 − t)^{N − |A|}` of the subsets `A` total one, and those of the subsets containing a
  given point total `t`.

## Main results

* `ENNReal.rpow_sum_of_nonneg` — `x ^ (Σ_{i ∈ s} f i) = Π_{i ∈ s} x ^ f i` for `f ≥ 0`.
* `ENNReal.sum_pow_mul_pow_eq_one` — for `t ≤ 1`, `Σ_A t^{|A|}(1 − t)^{N − |A|} = 1`.
* `ENNReal.sum_ite_mem_pow_mul_pow` — for `t ≤ 1`, `Σ_A [i ∈ A] t^{|A|}(1 − t)^{N − |A|} = t`.

## Modeling decisions

* **Truncated subtraction.** `1 − t` is the subtraction of `ℝ≥0∞`; the identities carry `t ≤ 1`,
  where `t + (1 − t) = 1`.
* **Nonnegative exponents.** `ENNReal.rpow_add_of_nonneg` needs no hypothesis on the base, so the
  real-power identity holds at `x = 0` and at `x = ∞`.

## Scope

Only these finite identities; nothing about infinite products or sums of powers.

## Tags

ENNReal, real power, binomial, independent thinning, subsets
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

/-- **A real power of a finite sum of nonnegative exponents is the product of the powers.** -/
theorem rpow_sum_of_nonneg {ι : Type*} (x : ℝ≥0∞) (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      ENNReal.rpow_add_of_nonneg _ _ (hf a) (Finset.sum_nonneg fun i _ => hf i), ih]

/-- **The subset weights total one**: for `t ≤ 1`, keeping every point of a finite type
independently with probability `t` gives the subsets total weight one. -/
theorem sum_pow_mul_pow_eq_one {ι : Type*} [Fintype ι] {t : ℝ≥0∞} (ht : t ≤ 1) :
    ∑ A : Finset ι, t ^ A.card * (1 - t) ^ (Fintype.card ι - A.card) = 1 := by
  classical
  rw [← Finset.card_univ, ← Finset.powerset_univ, Finset.sum_pow_mul_eq_add_pow,
    add_tsub_cancel_of_le ht, one_pow]

/-- **A point is kept with probability `t`**: for `t ≤ 1`, the weights of the subsets containing
a given point total `t`. -/
theorem sum_ite_mem_pow_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) {t : ℝ≥0∞}
    (ht : t ≤ 1) :
    ∑ A : Finset ι, (if i ∈ A then t ^ A.card * (1 - t) ^ (Fintype.card ι - A.card) else 0) =
      t := by
  have hi : i ∉ Finset.univ.erase i := Finset.notMem_erase i _
  have hN : Fintype.card ι = (Finset.univ.erase i).card + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i⟩)]
  have key := Finset.sum_pow_mul_eq_add_pow t (1 - t) (Finset.univ.erase i)
  rw [add_tsub_cancel_of_le ht, one_pow] at key
  rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert hi]
  rw [Finset.sum_eq_zero fun B hB => if_neg fun h => hi (Finset.mem_powerset.1 hB h), zero_add]
  calc _ = t * ∑ B ∈ (Finset.univ.erase i).powerset,
        t ^ B.card * (1 - t) ^ ((Finset.univ.erase i).card - B.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hB' : i ∉ B := fun h => hi (Finset.mem_powerset.1 hB h)
        rw [if_pos (Finset.mem_insert_self i B), Finset.card_insert_of_notMem hB', hN,
          Nat.add_sub_add_right, pow_succ]
        ring
    _ = t := by rw [key, mul_one]

end ENNReal
