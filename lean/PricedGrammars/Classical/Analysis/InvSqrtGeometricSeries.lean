/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The series `Σ_{n ≥ 1} s^{−n} n^{−1/2}` near `s = 1`

For `s > 1` the series `Σ_{n ≥ 1} s^{−n}/√n` (the polylogarithm `Li_{1/2}(1/s)`) converges, and on
`1 < s ≤ 2` it is of order `(s − 1)^{−1/2}`: it lies between `(1/8)(s − 1)^{−1/2}` and
`4(s − 1)^{−1/2}`. The proof cuts the series at `N = ⌈1/(s − 1)⌉`: the first `N` terms are at most
`Σ_{n ≤ N} n^{−1/2} ≤ 2√N` and at least `N·s^{−N}/√N`, with `s^N ≤ e^{(s−1)N} ≤ e²`; the tail is
at most `N^{−1/2}·s^{−N}/(s − 1)`.

## Main results

* `Real.sum_range_inv_sqrt_succ_le` — `Σ_{k<N} 1/√(k+1) ≤ 2√N`, every `N`.
* `Real.summable_inv_pow_mul_inv_sqrt` — `s > 1`: the series converges.
* `Real.tsum_inv_pow_mul_inv_sqrt_le` — `1 < s ≤ 2`: the series is at most `4/√(s − 1)`.
* `Real.inv_eight_div_sqrt_le_tsum_inv_pow_mul_inv_sqrt` — `1 < s ≤ 2`: the series is at least
  `(1/8)/√(s − 1)`.

## Modeling decisions

* The series is indexed from `k = 0` with the term `(s^{k+1})⁻¹·(√(k+1))⁻¹`, so that it reads the
  sum over `n = k + 1 ≥ 1`.

## Scope

Only the two-sided order on `(1, 2]` with the explicit constants `1/8` and `4` is proved; the
sharp constant `√π` of the asymptotic `Li_{1/2}(1/s) ~ √(π/(s − 1))` is not.

## Tags

series, square root, geometric weights, polylogarithm, asymptotic order
-/

@[expose] public section

noncomputable section

open Finset

namespace Real

/-- **The partial sums of `1/√(k+1)`**: `Σ_{k<N} 1/√(k+1) ≤ 2√N`. -/
theorem sum_range_inv_sqrt_succ_le (N : ℕ) :
    ∑ k ∈ range N, (√((k : ℝ) + 1))⁻¹ ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have ha := Real.sqrt_nonneg (N : ℝ)
    have hb : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have ha2 := Real.sq_sqrt hN
    have hb2 := Real.sq_sqrt (show (0 : ℝ) ≤ N + 1 by linarith)
    have hkey : (√((N : ℝ) + 1))⁻¹ ≤ 2 * √((N : ℝ) + 1) - 2 * √(N : ℝ) := by
      rw [inv_le_iff_one_le_mul₀' hb]
      nlinarith [sq_nonneg (√(N : ℝ) - √((N : ℝ) + 1))]
    push_cast
    linarith

/-- **The series converges** for `s > 1`. -/
theorem summable_inv_pow_mul_inv_sqrt {s : ℝ} (hs : 1 < s) :
    Summable fun k : ℕ => (s ^ (k + 1))⁻¹ * (√((k : ℝ) + 1))⁻¹ := by
  have hr0 : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith)
  have hr1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left s⁻¹)
  have h1 : (√((k : ℝ) + 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  calc (s ^ (k + 1))⁻¹ * (√((k : ℝ) + 1))⁻¹ ≤ (s ^ (k + 1))⁻¹ * 1 := by gcongr
    _ = s⁻¹ * s⁻¹ ^ k := by rw [mul_one, inv_pow, pow_succ', mul_inv]

/-- The cut `N = ⌈1/(s − 1)⌉` at `1 < s ≤ 2`: `1 ≤ N·(s − 1) ≤ 2`. -/
theorem one_le_ceil_inv_mul_le_two {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    1 ≤ (⌈(s - 1)⁻¹⌉₊ : ℝ) * (s - 1) ∧ (⌈(s - 1)⁻¹⌉₊ : ℝ) * (s - 1) ≤ 2 := by
  set ε := s - 1 with hε
  have hε0 : 0 < ε := by linarith
  have hN1 : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
  have hN2 : (⌈ε⁻¹⌉₊ : ℝ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.mpr hε0.le)
  constructor
  · have := mul_le_mul_of_nonneg_right hN1 hε0.le
    rwa [inv_mul_cancel₀ hε0.ne'] at this
  · have := mul_lt_mul_of_pos_right hN2 hε0
    rw [add_mul, inv_mul_cancel₀ hε0.ne', one_mul] at this
    linarith

/-- The cut `N = ⌈1/(s − 1)⌉` at `1 < s ≤ 2`: with `t = √(s − 1)`, `1 ≤ √N·t ≤ 3/2`. -/
theorem one_le_sqrt_ceil_mul_sqrt_le {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    1 ≤ √(⌈(s - 1)⁻¹⌉₊ : ℝ) * √(s - 1) ∧ √(⌈(s - 1)⁻¹⌉₊ : ℝ) * √(s - 1) ≤ 3 / 2 := by
  obtain ⟨h1, h2⟩ := one_le_ceil_inv_mul_le_two hs hs2
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine ⟨Real.one_le_sqrt.mpr h1, ?_⟩
  rw [Real.sqrt_le_left (by norm_num)]
  linarith

/-- **The upper bound**: at `1 < s ≤ 2`, `Σ_{n≥1} s^{−n}/√n ≤ 4/√(s − 1)`. -/
theorem tsum_inv_pow_mul_inv_sqrt_le {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    ∑' k : ℕ, (s ^ (k + 1))⁻¹ * (√((k : ℝ) + 1))⁻¹ ≤ 4 / √(s - 1) := by
  obtain ⟨hlo, hhi⟩ := one_le_sqrt_ceil_mul_sqrt_le hs hs2
  set N := ⌈(s - 1)⁻¹⌉₊
  set t := √(s - 1)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = s - 1 := Real.sq_sqrt (by linarith)
  have hsN : 0 < √(N : ℝ) := by
    by_contra h
    push Not at h
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hf := summable_inv_pow_mul_inv_sqrt hs
  have hs0 : 0 < s := by linarith
  rw [← hf.sum_add_tsum_nat_add N]
  have hhead : ∑ k ∈ range N, (s ^ (k + 1))⁻¹ * (√((k : ℝ) + 1))⁻¹ ≤ 3 / t := by
    calc ∑ k ∈ range N, (s ^ (k + 1))⁻¹ * (√((k : ℝ) + 1))⁻¹
        ≤ ∑ k ∈ range N, (√((k : ℝ) + 1))⁻¹ := by
          refine sum_le_sum fun k _ => ?_
          have h1 : (s ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs.le)
          have h2 : 0 ≤ (√((k : ℝ) + 1))⁻¹ := by positivity
          nlinarith
      _ ≤ 2 * √(N : ℝ) := sum_range_inv_sqrt_succ_le N
      _ ≤ 3 / t := by rw [le_div_iff₀ ht]; linarith
  have hgeo : ∑' k : ℕ, (s ^ (k + 1))⁻¹ = (s - 1)⁻¹ := by
    have hr0 : 0 ≤ s⁻¹ := by positivity
    have hr1 : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
    simp_rw [pow_succ', mul_inv, ← inv_pow]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    field_simp
  have htail : ∑' k : ℕ, (s ^ (k + N + 1))⁻¹ * (√(((k + N : ℕ) : ℝ) + 1))⁻¹ ≤ 1 / t := by
    have hle : ∀ k : ℕ, (s ^ (k + N + 1))⁻¹ * (√(((k + N : ℕ) : ℝ) + 1))⁻¹ ≤
        (s ^ (k + 1))⁻¹ * (√(N : ℝ))⁻¹ := fun k => by
      have h1 : (s ^ (k + N + 1))⁻¹ ≤ (s ^ (k + 1))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hs.le (by omega))
      have h2 : (√(((k + N : ℕ) : ℝ) + 1))⁻¹ ≤ (√(N : ℝ))⁻¹ :=
        inv_anti₀ hsN (Real.sqrt_le_sqrt (by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]))
      have h3 : 0 ≤ (√(((k + N : ℕ) : ℝ) + 1))⁻¹ := by positivity
      have h4 : 0 ≤ (s ^ (k + 1))⁻¹ := by positivity
      calc _ ≤ (s ^ (k + 1))⁻¹ * (√(((k + N : ℕ) : ℝ) + 1))⁻¹ := by gcongr
        _ ≤ _ := by gcongr
    have hsum2 : Summable fun k : ℕ => (s ^ (k + 1))⁻¹ * (√(N : ℝ))⁻¹ := by
      have := (summable_geometric_of_lt_one (inv_nonneg.mpr hs0.le) (inv_lt_one_of_one_lt₀ hs))
      refine (this.mul_left (s⁻¹ * (√(N : ℝ))⁻¹)).congr fun k => ?_
      rw [pow_succ', mul_inv, inv_pow]
      ring
    calc _ ≤ ∑' k : ℕ, (s ^ (k + 1))⁻¹ * (√(N : ℝ))⁻¹ :=
          Summable.tsum_le_tsum hle ((summable_nat_add_iff N).mpr hf) hsum2
      _ = (s - 1)⁻¹ * (√(N : ℝ))⁻¹ := by rw [tsum_mul_right, hgeo]
      _ ≤ 1 / t := by
          rw [← ht2, div_eq_mul_inv, one_mul, ← mul_inv, inv_le_inv₀ (by positivity) ht]
          nlinarith
  calc _ ≤ 3 / t + 1 / t := add_le_add hhead htail
    _ = 4 / t := by ring

/-- **The lower bound**: at `1 < s ≤ 2`, `(1/8)/√(s − 1) ≤ Σ_{n≥1} s^{−n}/√n`. -/
theorem inv_eight_div_sqrt_le_tsum_inv_pow_mul_inv_sqrt {s : ℝ} (hs : 1 < s) (hs2 : s ≤ 2) :
    1 / 8 / √(s - 1) ≤ ∑' k : ℕ, (s ^ (k + 1))⁻¹ * (√((k : ℝ) + 1))⁻¹ := by
  obtain ⟨hlo, hhi⟩ := one_le_sqrt_ceil_mul_sqrt_le hs hs2
  set N := ⌈(s - 1)⁻¹⌉₊
  set t := √(s - 1)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = s - 1 := Real.sq_sqrt (by linarith)
  have hsN : 0 < √(N : ℝ) := by
    by_contra h
    push Not at h
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hN2 : (√(N : ℝ)) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hf := summable_inv_pow_mul_inv_sqrt hs
  have hs0 : 0 < s := by linarith
  have hsN8 : s ^ N ≤ 8 := by
    have hNe : (N : ℝ) * (s - 1) ≤ 2 := (one_le_ceil_inv_mul_le_two hs hs2).2
    calc s ^ N ≤ Real.exp (s - 1) ^ N := by
          gcongr
          linarith [Real.add_one_le_exp (s - 1)]
      _ = Real.exp (N * (s - 1)) := (Real.exp_nat_mul _ N).symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hNe
      _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hhead : (N : ℝ) * ((s ^ N)⁻¹ * (√(N : ℝ))⁻¹) ≤
      ∑ k ∈ range N, (s ^ (k + 1))⁻¹ * (√((k : ℝ) + 1))⁻¹ := by
    have hc : ∑ _k ∈ range N, (s ^ N)⁻¹ * (√(N : ℝ))⁻¹ = (N : ℝ) * ((s ^ N)⁻¹ * (√(N : ℝ))⁻¹) := by
      simp
    rw [← hc]
    refine sum_le_sum fun k hk => ?_
    have hk' : k + 1 ≤ N := mem_range.mp hk
    have h1 : (s ^ N)⁻¹ ≤ (s ^ (k + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hs.le hk')
    have h2 : (√(N : ℝ))⁻¹ ≤ (√((k : ℝ) + 1))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by exact_mod_cast hk'))
    gcongr
  calc 1 / 8 / t ≤ (N : ℝ) * ((s ^ N)⁻¹ * (√(N : ℝ))⁻¹) := by
        have hsNpos : 0 < s ^ N := by positivity
        have he : (N : ℝ) * ((s ^ N)⁻¹ * (√(N : ℝ))⁻¹) = √(N : ℝ) / s ^ N := by
          set a := √(N : ℝ)
          rw [← hN2]
          field_simp
        rw [he, div_le_div_iff₀ ht hsNpos]
        linarith
    _ ≤ _ := hhead.trans (hf.sum_le_tsum (range N) (fun k _ => by positivity))

end Real

end
