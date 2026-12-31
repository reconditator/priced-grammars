/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A bounded sequence with quadratic increments vanishes

A real sequence with `v 0 ≥ 0` whose increments are at least a fixed positive multiple of the
square of the next term, `v n + c·v(n+1)² ≤ v(n+1)`, is nondecreasing, and from any index `m` it
grows at least linearly at rate `c·v(m)²`. If it is bounded above it is therefore identically zero.

## Main results

* `eq_zero_of_add_mul_sq_le_of_le` — `0 < c`, `0 ≤ v 0`, `v n + c·v(n+1)² ≤ v(n+1)` and
  `v n ≤ B` at every `n`: `v n = 0` at every `n`.

## Modeling decisions

* The sequence is real-valued and indexed by `ℕ`; the bound `B` is any real number.

## Scope

Only this vanishing criterion; no rate is stated.

## Tags

sequence, quadratic recurrence, bounded monotone sequence
-/

@[expose] public section

/-- **A bounded sequence with quadratic increments vanishes**: if `0 < c`, `0 ≤ v 0`,
`v n + c·v(n+1)² ≤ v(n+1)` and `v n ≤ B` at every `n`, then `v n = 0` at every `n`. -/
theorem eq_zero_of_add_mul_sq_le_of_le {v : ℕ → ℝ} {c B : ℝ} (hc : 0 < c) (h0 : 0 ≤ v 0)
    (hstep : ∀ n, v n + c * v (n + 1) ^ 2 ≤ v (n + 1)) (hB : ∀ n, v n ≤ B) (n : ℕ) :
    v n = 0 := by
  have hmono : ∀ n, v n ≤ v (n + 1) := fun n => by nlinarith [hstep n, sq_nonneg (v (n + 1))]
  have hnn : ∀ n, 0 ≤ v n := by
    intro n
    induction n with
    | zero => exact h0
    | succ k ih => exact ih.trans (hmono k)
  have hge : ∀ m N, v m ≤ v (m + N) := by
    intro m N
    induction N with
    | zero => rfl
    | succ k ih => exact ih.trans (hmono (m + k))
  have hgrow : ∀ m N : ℕ, v m + N * (c * v m ^ 2) ≤ v (m + N) := by
    intro m N
    induction N with
    | zero => simp
    | succ k ih =>
      have hsq : v m ^ 2 ≤ v (m + k + 1) ^ 2 :=
        pow_le_pow_left₀ (hnn m) (hge m (k + 1)) 2
      have := hstep (m + k)
      have hc' := mul_le_mul_of_nonneg_left hsq hc.le
      rw [← add_assoc]
      push_cast
      linarith
  by_contra hne
  have hpos : 0 < c * v n ^ 2 := mul_pos hc (pow_pos ((hnn n).lt_of_ne (Ne.symm hne)) 2)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - v n) / (c * v n ^ 2))
  have h1 := hgrow n N
  have h2 := hB (n + N)
  rw [div_lt_iff₀ hpos] at hN
  linarith
