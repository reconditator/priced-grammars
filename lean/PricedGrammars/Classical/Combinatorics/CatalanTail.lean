/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The Catalan series at one quarter: partial sums and tails

The Catalan numbers weighted by `4^{-k}` sum to `2`, and the partial sums telescope exactly:
`Σ_{k<m} C_k/4^k = 2 − 2·binom(2m, m)/4^m`. The remainder `binom(2m, m)/4^m` satisfies the
elementary bound `(2m + 1)·(binom(2m, m)/4^m)² ≤ 1`, so it is at most `1/√(2m + 1)` and tends to
zero.

## Main results

* `sum_range_catalan_div_four_pow` — `Σ_{k<m} C_k/4^k = 2 − 2·binom(2m, m)/4^m`, every `m`.
* `Nat.two_mul_add_one_mul_centralBinom_div_four_pow_sq_le` —
  `(2m + 1)·(binom(2m, m)/4^m)² ≤ 1`, every `m`.
* `Nat.centralBinom_div_four_pow_le` — `binom(2m, m)/4^m ≤ 1/√(2m + 1)`.
* `Nat.tendsto_centralBinom_div_four_pow` — `binom(2m, m)/4^m → 0`.

## Modeling decisions

* All quantities are read in `ℝ`; `Nat.centralBinom m` is Mathlib's `binom(2m, m)` and `catalan k`
  Mathlib's Catalan number.

## Scope

Only the series at the point `1/4` (its radius of convergence) is treated. The bound `1/√(2m + 1)`
is not sharp: the remainder is asymptotic to `1/√(πm)`, which is proved in another module
(`Nat.tendsto_centralBinom_div_four_pow_mul_sqrt`).

## Tags

Catalan numbers, central binomial coefficient, tail bound
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

/-- **The Catalan partial sums at one quarter**: `Σ_{k<m} C_k/4^k = 2 − 2·binom(2m, m)/4^m`. -/
theorem sum_range_catalan_div_four_pow (m : ℕ) :
    ∑ k ∈ range m, (catalan k : ℝ) / 4 ^ k = 2 - 2 * (m.centralBinom : ℝ) / 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have h1 : ((m : ℝ) + 1) * catalan m = m.centralBinom := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom m
    have h2 : ((m : ℝ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hm : (0 : ℝ) < m + 1 := by positivity
    have h3 : ((m + 1).centralBinom : ℝ) = 4 * m.centralBinom - 2 * catalan m := by
      refine mul_left_cancel₀ hm.ne' ?_
      linear_combination h2 + 2 * h1
    rw [h3, pow_succ]
    field_simp
    ring

namespace Nat

/-- **The central binomial remainder squared**: `(2m + 1)·(binom(2m, m)/4^m)² ≤ 1`. -/
theorem two_mul_add_one_mul_centralBinom_div_four_pow_sq_le (m : ℕ) :
    (2 * (m : ℝ) + 1) * ((m.centralBinom : ℝ) / 4 ^ m) ^ 2 ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : ((m : ℝ) + 1) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
      exact_mod_cast succ_mul_centralBinom_succ m
    have hm : (0 : ℝ) < m + 1 := by positivity
    set u := (m.centralBinom : ℝ) / 4 ^ m with hu_def
    set v := ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) with hv_def
    have hv : v * (2 * ((m : ℝ) + 1)) = u * (2 * m + 1) := by
      rw [hu_def, hv_def, pow_succ]
      field_simp
      linear_combination 2 * h2
    have hu1 : 0 ≤ (2 * (m : ℝ) + 1) * u ^ 2 := by positivity
    have key : (2 * ((m + 1 : ℕ) : ℝ) + 1) * v ^ 2 * (2 * ((m : ℝ) + 1)) ^ 2 ≤
        1 * (2 * ((m : ℝ) + 1)) ^ 2 := by
      have e : (2 * ((m + 1 : ℕ) : ℝ) + 1) * v ^ 2 * (2 * ((m : ℝ) + 1)) ^ 2 =
          (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * u ^ 2) := by
        rw [mul_assoc, ← mul_pow, hv]
        push_cast
        ring
      rw [e]
      nlinarith
    exact le_of_mul_le_mul_right key (by positivity)

/-- **The central binomial remainder**: `binom(2m, m)/4^m ≤ 1/√(2m + 1)`. -/
theorem centralBinom_div_four_pow_le (m : ℕ) :
    (m.centralBinom : ℝ) / 4 ^ m ≤ 1 / √(2 * m + 1) := by
  have hpos : (0 : ℝ) < 2 * m + 1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
  have hu : 0 ≤ (m.centralBinom : ℝ) / 4 ^ m := by positivity
  have h := two_mul_add_one_mul_centralBinom_div_four_pow_sq_le m
  calc (m.centralBinom : ℝ) / 4 ^ m * √(2 * m + 1)
      = √(((m.centralBinom : ℝ) / 4 ^ m) ^ 2 * (2 * m + 1)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu]
    _ ≤ √1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one

/-- **The central binomial remainder tends to zero**: `binom(2m, m)/4^m → 0`. -/
theorem tendsto_centralBinom_div_four_pow :
    Tendsto (fun m : ℕ => (m.centralBinom : ℝ) / 4 ^ m) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => 1 / √(2 * (m : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => √(2 * (m : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
    have h2 := h1.inv_tendsto_atTop
    simp only [one_div]
    exact h2
  exact squeeze_zero (fun m => by positivity) centralBinom_div_four_pow_le h

end Nat
