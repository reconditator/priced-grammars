/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A product of `n` steps that approaches `e^{t−1}`

For `t > 1` take `q > 1` with `q^n = t`. The product `Π_{j<n} (1 + (q − 1)q^j·c)` multiplies `n`
steps whose sizes `(q − 1)q^j` add up to `t − 1`. As `n` grows the steps become small, and with
`c = n/(n + 1)` the product passes every value below `e^{t−1}`.

## Main results

* `Real.exists_lt_prod_one_add_geometric_step` — for `t > 1` and `b < e^{t−1}` some `n ≥ 1` and
  `q > 1` with `q^n = t` have `b < Π_{j<n} (1 + (q − 1)q^j·(n/(n + 1)))`.
* `Real.one_le_one_sub_pow_mul` — for `r > 0` and `N δ ≤ 1 − r⁻¹`: `1 ≤ (1 − δ)^N r`, so a small
  uniform loss per factor is paid by a ratio above one.

## Modeling decisions

* The factor `n/(n + 1)` is part of the statement: it is the room the applications need, and the
  limit is the same as without it.

## Scope

* Only a lower bound of the product is stated; that it stays below `e^{t−1}` is the inequality
  `1 + x ≤ e^x` applied to each factor and is not stated here.

## Tags

exponential, geometric sum, product
-/

@[expose] public section

open Filter Topology

namespace Real

/-- `e^{a/(1+M)} ≤ 1 + a` for `0 ≤ a ≤ M`. -/
theorem exp_div_one_add_le {a M : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) : exp (a / (1 + M)) ≤ 1 + a := by
  have h1 : 0 < 1 + a := by linarith
  rw [← le_log_iff_exp_le h1]
  have h2 := one_sub_inv_le_log_of_pos h1
  refine le_trans ?_ h2
  have h3 : 1 - (1 + a)⁻¹ = a / (1 + a) := by field_simp; ring
  rw [h3]
  exact div_le_div_of_nonneg_left ha h1 (by linarith)

/-- The product `Π_{j<n} (1 + (q − 1)q^j·c)` of the steps is at least
`exp(c(t − 1)/(1 + (q − 1)t))`, for `q > 1` with `q^n = t` and `0 ≤ c ≤ 1`. -/
theorem exp_le_prod_one_add_geometric_step {q t c : ℝ} (hq : 1 < q) (n : ℕ) (hqn : q ^ n = t)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    exp (c * (t - 1) / (1 + (q - 1) * t)) ≤
      ∏ j ∈ Finset.range n, (1 + (q - 1) * q ^ j * c) := by
  have hq0 : 0 < q - 1 := by linarith
  have hsum : ∑ j ∈ Finset.range n, (q - 1) * q ^ j * c = c * (t - 1) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_geom_sum, hqn, mul_comm]
  rw [← hsum, Finset.sum_div, exp_sum]
  refine Finset.prod_le_prod (fun _ _ => (exp_pos _).le) fun j hj => ?_
  refine exp_div_one_add_le (by positivity) ?_
  have hqj : q ^ j ≤ t := by
    rw [← hqn]; exact pow_le_pow_right₀ hq.le (Finset.mem_range.mp hj).le
  calc (q - 1) * q ^ j * c ≤ (q - 1) * q ^ j * 1 := by gcongr
    _ ≤ (q - 1) * t := by rw [mul_one]; gcongr

/-- **`n` geometric steps pass every value below `e^{t−1}`**: for `t > 1` and `b < e^{t−1}` some
`n ≥ 1` and `q > 1` with `q^n = t` have `b < Π_{j<n} (1 + (q − 1)q^j·(n/(n + 1)))`. -/
theorem exists_lt_prod_one_add_geometric_step {t b : ℝ} (ht : 1 < t) (hb : b < exp (t - 1)) :
    ∃ (n : ℕ) (q : ℝ), 1 ≤ n ∧ 1 < q ∧ q ^ n = t ∧
      b < ∏ j ∈ Finset.range n, (1 + (q - 1) * q ^ j * ((n : ℝ) / (n + 1))) := by
  have ht0 : 0 < t := by linarith
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have h2 : Tendsto (fun n : ℕ => t ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := t)).rpow (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Or.inl ht0.ne')
    simpa using this
  have h3 : Tendsto (fun n : ℕ => exp ((n : ℝ) / (n + 1) * (t - 1) /
      (1 + (t ^ (1 / (n : ℝ)) - 1) * t))) atTop (𝓝 (exp (t - 1))) := by
    have hd : Tendsto (fun n : ℕ => 1 + (t ^ (1 / (n : ℝ)) - 1) * t) atTop (𝓝 1) := by
      simpa using ((h2.sub_const 1).mul_const t).const_add 1
    have := ((h1.mul_const (t - 1)).div hd one_ne_zero)
    rw [one_mul, div_one] at this
    exact (continuous_exp.tendsto _).comp this
  obtain ⟨n, hn, hn1⟩ := ((h3.eventually (lt_mem_nhds hb)).and (eventually_ge_atTop 1)).exists
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hqn : (t ^ (1 / (n : ℝ))) ^ n = t := by
    rw [← rpow_natCast, ← rpow_mul ht0.le, one_div, inv_mul_cancel₀ hn0, rpow_one]
  have hq : 1 < t ^ (1 / (n : ℝ)) := one_lt_rpow ht (by positivity)
  refine ⟨n, _, hn1, hq, hqn, hn.trans_le ?_⟩
  exact exp_le_prod_one_add_geometric_step hq n hqn (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))

/-- **A small uniform loss is paid by a ratio above one.** For reals `r > 0` and `δ` and a natural
number `N` with `N δ ≤ 1 - r⁻¹`: `1 ≤ (1 - δ)^N r`. -/
theorem one_le_one_sub_pow_mul {r δ : ℝ} (hr : 0 < r) {N : ℕ}
    (hN : (N : ℝ) * δ ≤ 1 - r⁻¹) : 1 ≤ (1 - δ) ^ N * r := by
  have h1 : r⁻¹ ≤ (1 - δ) ^ N := by
    rcases N.eq_zero_or_pos with rfl | hN1
    · rw [Nat.cast_zero, zero_mul] at hN
      rw [pow_zero]; linarith
    have hδ : δ ≤ 2 := by
      rcases le_total δ 0 with h | h
      · linarith
      have h2 := le_mul_of_one_le_left h (Nat.one_le_cast (α := ℝ).2 hN1)
      linarith [inv_pos.2 hr]
    have hb := one_add_mul_le_pow (a := -δ) (neg_le_neg hδ) N
    rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at hb
    linarith
  calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
    _ ≤ (1 - δ) ^ N * r := mul_le_mul_of_nonneg_right h1 hr.le

end Real
