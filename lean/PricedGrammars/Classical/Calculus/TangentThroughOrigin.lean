/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp

/-!
# The tangent through the origin of a polynomial with nonnegative coefficients

Let `Φ` be a real polynomial with nonnegative coefficients and let `τ > 0` solve the characteristic
equation `Φ(τ) = τ Φ'(τ)`. The tangent to the graph of `Φ` at `τ` then passes through the origin,
with slope `Φ(τ)/τ`. Each term of `Φ` lies above its own tangent at `τ` by Bernoulli's inequality,
so the graph lies above the tangent on the closed half-line.

## Main results

* `Polynomial.eval_div_mul_le_eval` — `(Φ(τ)/τ) z ≤ Φ(z)` for every `z ≥ 0`.

## Modeling decisions

* **The characteristic equation** is written `Φ(τ) = τ * Φ'(τ)`, as in
  `Polynomial.exists_eval_eq_mul_eval_derivative` (existence of a root) and
  `Polynomial.eq_of_eval_eq_mul_eval_derivative` (its uniqueness).
* **Coefficients, not convexity.** The hypothesis is on the coefficients of a `Polynomial ℝ`.

## Scope

One inequality, for real polynomials with nonnegative coefficients, on the closed half-line. Power
series with infinitely many terms are not treated.

## Tags

polynomial, nonnegative coefficients, tangent, characteristic equation, Bernoulli's inequality
-/

@[expose] public section

namespace Polynomial

/-- **The tangent through the origin lies below the graph**: for a polynomial with nonnegative
coefficients and `τ > 0` with `Φ(τ) = τ Φ'(τ)`, `(Φ(τ)/τ) z ≤ Φ(z)` for every `z ≥ 0`. -/
theorem eval_div_mul_le_eval {Φ : ℝ[X]} (hΦ : ∀ n, 0 ≤ Φ.coeff n) {τ : ℝ} (hτ : 0 < τ)
    (hchar : Φ.eval τ = τ * (derivative Φ).eval τ) {z : ℝ} (hz : 0 ≤ z) :
    Φ.eval τ / τ * z ≤ Φ.eval z := by
  have htan : ∑ n ∈ Finset.range (Φ.natDegree + 1), Φ.coeff n * (n : ℝ) * τ ^ n = Φ.eval τ := by
    rw [hchar, derivative_eval, sum_over_range _ (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel]; ring
  have hterm : ∀ n, Φ.coeff n * τ ^ n + Φ.coeff n * (n : ℝ) * τ ^ n * (z / τ - 1) ≤
      Φ.coeff n * z ^ n := by
    intro n
    have hb := one_add_mul_le_pow (a := z / τ - 1)
      (by have : 0 ≤ z / τ := by positivity
          linarith) n
    have hzy : z ^ n = τ ^ n * (1 + (z / τ - 1)) ^ n := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [hzy]
    nlinarith [mul_le_mul_of_nonneg_left hb (mul_nonneg (hΦ n) (pow_nonneg hτ.le n))]
  have h := Finset.sum_le_sum fun n (_ : n ∈ Finset.range (Φ.natDegree + 1)) => hterm n
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, htan, ← eval_eq_sum_range,
    ← eval_eq_sum_range] at h
  calc Φ.eval τ / τ * z = Φ.eval τ + Φ.eval τ * (z / τ - 1) := by field_simp; ring
    _ ≤ Φ.eval z := h

end Polynomial
