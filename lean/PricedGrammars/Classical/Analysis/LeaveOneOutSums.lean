/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite sums with one term left out

The value of an expression in finite sums of real numbers, with one term left out and summed over
the term left out, is compared with its value at the full sums. The expressions are the product of
two sums over a third, a ratio of two sums, a sum of squares over the square of one plus a sum, and
the logarithm of one plus a sum.

## Main results

* `Finset.sum_leaveOneOut_ratio_le` — the product of two sums over a third.
* `Finset.le_sum_leaveOneOut_div` — a ratio of two sums, from below, with the terms that the ratio
  gains.
* `Finset.sum_leaveOneOut_mul_sq_le` — the squares of the terms against the sum with the term of
  another index left out.
* `Finset.sum_leaveOneOut_log_le` — the logarithm of one plus a sum, with the first two terms of
  its loss.

## Modeling decisions

* A sum with the term `i` left out is written `∑ j ∈ s, c j - c i`. In the docstrings `A`, `B` and
  `C` are the sums of `a`, `b` and `c` over `s`.
* The quotients are those of the real numbers, `0` where the denominator is `0`.

## Scope

* Finite sums of nonnegative real numbers only; nothing here is random.

## Tags

finite sum, leave one out, ratio of sums, logarithm
-/

@[expose] public section

namespace Finset

variable {ι : Type*} (s : Finset ι) (a b c : ι → ℝ)

/-- The product of two sums over a third, one term left out: for `0 ≤ a i ≤ c i`, `0 ≤ b i` and
`C > 0`, `Σ_i (A - a i)(B - b i)/(C - c i)` is at most `(#s - 1)·A·B/C` plus the sum over `i` of
`a i · b i · (C - c i)/C²` and `(A - a i)(B - b i)·(c i)²/(C²·(C - c i))`, where `A`, `B`, `C` are
the sums of `a`, `b`, `c` over `s`. -/
theorem sum_leaveOneOut_ratio_le (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hac : ∀ i ∈ s, a i ≤ c i) (hV : 0 < ∑ i ∈ s, c i) :
    ∑ i ∈ s, (∑ j ∈ s, a j - a i) * (∑ j ∈ s, b j - b i) / (∑ j ∈ s, c j - c i) ≤
      ((#s : ℝ) - 1) * ((∑ j ∈ s, a j) * (∑ j ∈ s, b j) / ∑ j ∈ s, c j) +
        ∑ i ∈ s, (a i * b i * (∑ j ∈ s, c j - c i) / (∑ j ∈ s, c j) ^ 2 +
          (∑ j ∈ s, a j - a i) * (∑ j ∈ s, b j - b i) * c i ^ 2 /
            ((∑ j ∈ s, c j) ^ 2 * (∑ j ∈ s, c j - c i))) := by
  have hx : ∀ i ∈ s, a i ≤ ∑ j ∈ s, a j := fun i hi => Finset.single_le_sum ha hi
  have hy : ∀ i ∈ s, b i ≤ ∑ j ∈ s, b j := fun i hi => Finset.single_le_sum hb hi
  have hxw : ∀ i ∈ s, ∑ j ∈ s, a j - a i ≤ ∑ j ∈ s, c j - c i := fun i hi => by
    classical
    rw [← Finset.sum_erase_eq_sub hi, ← Finset.sum_erase_eq_sub hi]
    exact Finset.sum_le_sum fun j hj => hac j (Finset.mem_of_mem_erase hj)
  set A := ∑ j ∈ s, a j with hA
  set B := ∑ j ∈ s, b j with hB
  set W := ∑ j ∈ s, c j with hW
  have key : ∀ i ∈ s, (A - a i) * (B - b i) / (W - c i) ≤
      (A * B * W + A * B * c i - (a i * B + A * b i) * W) / W ^ 2 +
        (a i * b i * (W - c i) / W ^ 2 +
          (A - a i) * (B - b i) * c i ^ 2 / (W ^ 2 * (W - c i))) := by
    intro i hi
    have h1 := sub_nonneg.2 (hx i hi)
    have h2 := sub_nonneg.2 (hy i hi)
    have h3 := h1.trans (hxw i hi)
    have h4 := ha i hi
    have h5 := hb i hi
    have h6 := h4.trans (hac i hi)
    have h7 : 0 ≤ a i * c i * (B - b i) + b i * c i * (A - a i) := by positivity
    have h8 : (A - a i) * (B - b i) * (W + c i) / W ^ 2 ≤
        (A * B * W + A * B * c i - (a i * B + A * b i) * W) / W ^ 2 +
          a i * b i * (W - c i) / W ^ 2 := by
      rw [← add_div]
      gcongr
      linarith
    rw [← add_assoc]
    refine le_trans ?_ (add_le_add h8 le_rfl)
    rcases h3.eq_or_lt with h | h
    · rw [← h]
      simp only [div_zero, mul_zero, add_zero]
      positivity
    · refine le_of_eq ?_
      have h9 : W = (W - c i) + c i := by ring
      field_simp
      ring
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul,
    ← Finset.mul_sum, ← Finset.sum_mul, ← hA, ← hB, ← hW, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

/-- A ratio of two sums, one term left out: for nonnegative `a` and `c`, `a i = 0` where `c i = 0`,
and `C > 0`, `(#s - 1)·A/C + Σ_i a i · (C - c i)/C²` is at most `Σ_i (A - a i)/(C - c i)`, where `A`
and `C` are the sums of `a` and `c` over `s`. -/
theorem le_sum_leaveOneOut_div (ha : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hac : ∀ i ∈ s, c i = 0 → a i = 0) (hV : 0 < ∑ i ∈ s, c i) :
    ((#s : ℝ) - 1) * ((∑ j ∈ s, a j) / ∑ j ∈ s, c j) +
        ∑ i ∈ s, a i * (∑ j ∈ s, c j - c i) / (∑ j ∈ s, c j) ^ 2 ≤
      ∑ i ∈ s, (∑ j ∈ s, a j - a i) / (∑ j ∈ s, c j - c i) := by
  classical
  have hx : ∀ i ∈ s, a i ≤ ∑ j ∈ s, a j := fun i hi => Finset.single_le_sum ha hi
  have hw : ∀ i ∈ s, c i ≤ ∑ j ∈ s, c j := fun i hi => Finset.single_le_sum hc hi
  have h0 : ∀ i ∈ s, ∑ j ∈ s, c j - c i = 0 → ∑ j ∈ s, a j - a i = 0 := fun i hi h => by
    rw [← Finset.sum_erase_eq_sub hi] at h ⊢
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j hj => hc j (Finset.mem_of_mem_erase hj)] at h
    exact Finset.sum_eq_zero fun j hj => hac j (Finset.mem_of_mem_erase hj) (h j hj)
  set A := ∑ j ∈ s, a j with hA
  set W := ∑ j ∈ s, c j with hW
  have key : ∀ i ∈ s, (A - a i) * (W + c i) / W ^ 2 ≤ (A - a i) / (W - c i) := by
    intro i hi
    have h1 := sub_nonneg.2 (hx i hi)
    have h3 := sub_nonneg.2 (hw i hi)
    rcases h3.eq_or_lt with h | h
    · rw [h0 i hi h.symm]
      simp
    · rw [div_le_div_iff₀ (by positivity) h]
      have : 0 ≤ (A - a i) * c i ^ 2 := by positivity
      nlinarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum key)
  rw [← Finset.sum_div, ← Finset.sum_div]
  have h1 : ∑ i ∈ s, (A - a i) * (W + c i) =
      (#s : ℝ) * (A * W) + A * W - A * W - ∑ i ∈ s, a i * c i := by
    simp only [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← hA, ← hW, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : ∑ i ∈ s, a i * (W - c i) = A * W - ∑ i ∈ s, a i * c i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hA]
  rw [h1, h2]
  field_simp
  ring

/-- For nonnegative `a` and `c`, `c i ≥ 1` where `a i ≠ 0`, `Σ_i (A - a i)·(c i)²/C²` is at most the
sum over `i` of `a i` times the squares of the other terms of `c` over `(1 + C - c i)²`, where `A`
and `C` are the sums of `a` and `c` over `s`. -/
theorem sum_leaveOneOut_mul_sq_le (ha : ∀ i ∈ s, 0 ≤ a i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (h1 : ∀ i ∈ s, a i ≠ 0 → 1 ≤ c i) :
    ∑ i ∈ s, (∑ j ∈ s, a j - a i) * c i ^ 2 / (∑ j ∈ s, c j) ^ 2 ≤
      ∑ i ∈ s, a i * ((∑ j ∈ s, c j ^ 2 - c i ^ 2) / (1 + (∑ j ∈ s, c j - c i)) ^ 2) := by
  have hswap : ∑ i ∈ s, (∑ j ∈ s, a j - a i) * c i ^ 2 / (∑ j ∈ s, c j) ^ 2 =
      ∑ i ∈ s, a i * ((∑ j ∈ s, c j ^ 2 - c i ^ 2) / (∑ j ∈ s, c j) ^ 2) := by
    simp only [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases h : a i = 0
  · simp [h]
  have h2 := h1 i hi h
  have h3 : c i ≤ ∑ j ∈ s, c j := Finset.single_le_sum hc hi
  have h4 : c i ^ 2 ≤ ∑ j ∈ s, c j ^ 2 :=
    Finset.single_le_sum (f := fun j => c j ^ 2) (fun j _ => sq_nonneg _) hi
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) (by
    have : 0 < 1 + (∑ j ∈ s, c j - c i) := by linarith
    positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)) (ha i hi)

/-- The logarithm of one plus a sum, one term left out: for nonnegative `c`, `Σ_i log (1 + C - c i)`
plus `C/(1 + C)` plus half the sum of the squares of `c` over `(1 + C)²` is at most
`#s · log (1 + C)`, where `C` is the sum of `c` over `s`. -/
theorem sum_leaveOneOut_log_le (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∑ i ∈ s, Real.log (1 + (∑ j ∈ s, c j - c i)) + (∑ j ∈ s, c j) / (1 + ∑ j ∈ s, c j) +
        (∑ j ∈ s, c j ^ 2) / (1 + ∑ j ∈ s, c j) ^ 2 / 2 ≤
      (#s : ℝ) * Real.log (1 + ∑ j ∈ s, c j) := by
  have hw : ∀ i ∈ s, c i ≤ ∑ j ∈ s, c j := fun i hi => Finset.single_le_sum hc hi
  have hW0 : 0 ≤ ∑ j ∈ s, c j := Finset.sum_nonneg hc
  set W := ∑ j ∈ s, c j with hW
  have hlog : ∀ x : ℝ, 0 ≤ x → x < 1 → x + x ^ 2 / 2 ≤ -Real.log (1 - x) := fun x h0 h1 => by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
    refine le_trans (le_of_eq ?_) (sum_le_hasSum (range 2) (fun n _ => by positivity) h)
    norm_num [Finset.sum_range_succ]
  have key : ∀ i ∈ s, Real.log (1 + (W - c i)) + c i / (1 + W) + c i ^ 2 / (1 + W) ^ 2 / 2 ≤
      Real.log (1 + W) := by
    intro i hi
    have h1 := hc i hi
    have h2 := hw i hi
    have h3 := hlog (c i / (1 + W)) (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
    have h4 : 1 - c i / (1 + W) = (1 + (W - c i)) / (1 + W) := by field_simp; ring
    rw [h4, Real.log_div (by linarith) (by linarith), div_pow] at h3
    linarith
  have h := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, ← hW] at h
  exact h

end Finset
