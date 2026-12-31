/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multiplicative functions on an additive semigroup of naturals

A positive function `h` on a set `S ⊆ ℕ` that contains `0`, is closed under addition, and
satisfies `h(a + b) = h(a)·h(b)` on `S` is geometric: `h(m) = x^m` on `S` for one `x > 0`.

## Main results

* `Nat.exists_pow_eq_of_mul_on_addClosed`.

## Modeling decisions

* `h` is real-valued on all of `ℕ`, and only its values on `S` are constrained.

## Scope

* A single existence statement; the base `x` is not given in closed form.

## References

* J. Aczél, *Lectures on Functional Equations and Their Applications*, Academic Press, 1966.

## Tags

multiplicative function, Cauchy functional equation, semigroup
-/

@[expose] public section

namespace Nat

/-- **A positive multiplicative function on an additive semigroup of naturals is geometric**: if
`S ⊆ ℕ` contains `0` and is closed under addition, and `h > 0` on `S` with
`h(a + b) = h(a)·h(b)` for `a, b ∈ S`, then `h(m) = x^m` on `S` for one `x > 0`. -/
theorem exists_pow_eq_of_mul_on_addClosed {S : Set ℕ} (h0 : (0 : ℕ) ∈ S)
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) {h : ℕ → ℝ} (hpos : ∀ m ∈ S, (0 : ℝ) < h m)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, h (a + b) = h a * h b) : ∃ x, (0 : ℝ) < x ∧ ∀ m ∈ S, h m = x ^ m := by
  have hh0 : h 0 = 1 := by
    have e := hmul 0 h0 0 h0
    rw [add_zero] at e
    have hp := hpos 0 h0
    nlinarith [mul_pos hp hp]
  have hk : ∀ a ∈ S, ∀ k : ℕ, k * a ∈ S ∧ h (k * a) = h a ^ k := by
    intro a ha k
    induction k with
    | zero => simpa using ⟨h0, hh0⟩
    | succ k ih =>
      refine ⟨by simpa [add_mul] using hadd _ ih.1 a ha, ?_⟩
      rw [add_mul, one_mul, hmul _ ih.1 a ha, ih.2, pow_succ]
  by_cases hex : ∃ M ∈ S, 0 < M
  · obtain ⟨M, hM, hMpos⟩ := hex
    have hMne : M ≠ 0 := hMpos.ne'
    set x : ℝ := h M ^ ((M : ℝ)⁻¹) with hx
    have hxpos : 0 < x := Real.rpow_pos_of_pos (hpos M hM) _
    have hxM : x ^ M = h M := Real.rpow_inv_natCast_pow (hpos M hM).le hMne
    refine ⟨x, hxpos, fun m hm => ?_⟩
    have e1 : h m ^ M = h M ^ m := by
      rw [← (hk m hm M).2, ← (hk M hM m).2, mul_comm]
    have e2 : (x ^ m) ^ M = h M ^ m := by rw [← pow_mul, mul_comm, pow_mul, hxM]
    exact (pow_left_inj₀ (hpos m hm).le (pow_nonneg hxpos.le m) hMne).1 (e1.trans e2.symm)
  · push Not at hex
    refine ⟨1, one_pos, fun m hm => ?_⟩
    have : m = 0 := Nat.le_zero.1 (hex m hm)
    subst this
    rw [hh0, pow_zero]

end Nat
