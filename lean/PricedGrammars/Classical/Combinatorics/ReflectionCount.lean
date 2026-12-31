/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.SuccPred
import Mathlib.Tactic.Ring

/-!
# The reflection count of nonnegative ±1 paths

For `n` steps of `±1` from height `i`, write `k` for the number of up steps, so that the final
height is `i + 2k − n`. The window sum `W(n, i)` — the binomial coefficients `binom(n, k)` over the
`k` with `−i ≤ 2k − n ≤ i + 1` — satisfies the one-step recursion of the number of paths from
height `i` that stay nonnegative: one step up from `i`, or (when `i ≥ 1`) one step down. This is
the reflection principle in recursive form. At `i = 0` the window holds the single middle
coefficient `binom(n, ⌊n/2⌋)`.

## Main results

* `Finset.sum_range_succ_mul_choose` — Pascal's identity summed against a sequence:
  `Σ_{k ≤ n+1} g(k)·binom(n+1, k) = Σ_{k ≤ n} (g(k) + g(k+1))·binom(n, k)`.
* `Nat.sum_window_choose_succ` — the window sums `W(n, i)` satisfy
  `W(n+1, i) = W(n, i+1) + [i ≥ 1]·W(n, i−1)`.
* `Nat.sum_window_choose_zero` — `W(n, 0) = binom(n, ⌊n/2⌋)`.

## Modeling decisions

* The window sum is written as a sum over `(range (n+1)).filter`, with the window condition
  `n ≤ 2k + i ∧ 2k ≤ n + i + 1` in natural numbers; values are real numbers.
* No path space is formed: the recursion is the statement, and its reading as the count of
  nonnegative paths is an interpretation.

## Scope

Simple ±1 steps only; no other step law and no asymptotics (for those see
`Nat.tendsto_choose_half_div_two_pow_mul_sqrt`).

## Tags

reflection principle, ballot, binomial coefficients, Pascal's identity
-/

@[expose] public section

open Finset

/-- **Pascal's identity against a sequence**:
`Σ_{k ≤ n+1} g(k)·binom(n+1, k) = Σ_{k ≤ n} (g(k) + g(k+1))·binom(n, k)`. -/
theorem Finset.sum_range_succ_mul_choose (g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 2), g k * ((n + 1).choose k : ℝ) =
      ∑ k ∈ range (n + 1), (g k + g (k + 1)) * (n.choose k : ℝ) := by
  rw [sum_range_succ' _ (n + 1)]
  simp_rw [Nat.choose_succ_succ', Nat.cast_add, mul_add, add_mul, sum_add_distrib]
  have h : ∑ k ∈ range (n + 1), g (k + 1) * (n.choose (k + 1) : ℝ) +
      g 0 * ((n + 1).choose 0 : ℝ) = ∑ k ∈ range (n + 1), g k * (n.choose k : ℝ) := by
    rw [sum_range_succ' (fun k => g k * (n.choose k : ℝ)), sum_range_succ,
      Nat.choose_succ_self, Nat.choose_zero_right, Nat.choose_zero_right]
    simp
  rw [← h]
  ring

namespace Nat

/-- **The reflection recursion** of the window sums
`W(n, i) = Σ_{−i ≤ 2k − n ≤ i + 1} binom(n, k)`: `W(n+1, i) = W(n, i+1) + [i ≥ 1]·W(n, i−1)`. -/
theorem sum_window_choose_succ (n i : ℕ) :
    ∑ k ∈ (range (n + 2)).filter (fun k => n + 1 ≤ 2 * k + i ∧ 2 * k ≤ n + 1 + i + 1),
        ((n + 1).choose k : ℝ) =
      ∑ k ∈ (range (n + 1)).filter (fun k => n ≤ 2 * k + (i + 1) ∧ 2 * k ≤ n + (i + 1) + 1),
          (n.choose k : ℝ) +
        if i = 0 then 0 else
          ∑ k ∈ (range (n + 1)).filter (fun k => n ≤ 2 * k + (i - 1) ∧ 2 * k ≤ n + (i - 1) + 1),
            (n.choose k : ℝ) := by
  classical
  simp only [sum_filter]
  have e := sum_range_succ_mul_choose
    (fun k => if n + 1 ≤ 2 * k + i ∧ 2 * k ≤ n + 1 + i + 1 then 1 else 0) n
  simp only [ite_mul, one_mul, zero_mul] at e
  rw [e]
  split_ifs with hi
  · rw [add_zero]
    refine sum_congr rfl fun k _ => ?_
    subst hi
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> first | (exfalso; omega) | ring

/-- **The window at height zero** holds the middle coefficient: `W(n, 0) = binom(n, ⌊n/2⌋)`. -/
theorem sum_window_choose_zero (n : ℕ) :
    ∑ k ∈ (range (n + 1)).filter (fun k => n ≤ 2 * k + 0 ∧ 2 * k ≤ n + 0 + 1),
      (n.choose k : ℝ) = (n.choose (n / 2) : ℝ) := by
  rw [sum_eq_single_of_mem ((n + 1) / 2) (by simp; omega) (fun k hk hne => by
    simp at hk; omega)]
  exact_mod_cast choose_symm_of_eq_add (by omega)

end Nat
