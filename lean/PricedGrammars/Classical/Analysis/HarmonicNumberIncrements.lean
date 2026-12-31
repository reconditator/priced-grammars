/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Increments of the harmonic numbers

Over `t` steps above `k` the harmonic numbers grow by at most `t/(k + 1)` and by at least
`t/(k + t + 1)`; hence `H_m ≤ H_k + (m - k)/(k + 1)` for all `m, k` (a negative right-hand
increment when `m < k`).

## Main results

* `harmonic_add_le` — `H_{k+t} ≤ H_k + t/(k + 1)`.
* `le_harmonic_add` — `H_m + t/(m + t + 1) ≤ H_{m+t}`.
* `harmonic_le_add_div` — `H_m ≤ H_k + (m - k)/(k + 1)`, all `m, k ∈ ℕ`, read in `ℝ`.
* `harmonic_nonneg` — `0 ≤ H_n`.

## Modeling decisions

* `harmonic n` is Mathlib's rational harmonic number, cast to `ℝ`.

## Scope

* Elementary two-sided increments only; no asymptotic expansion is stated.

## Tags

harmonic numbers, inequality
-/

@[expose] public section

noncomputable section



/-- The harmonic numbers grow by at most `1/(k + 1)` per step above `k`. -/
theorem harmonic_add_le (k t : ℕ) : (harmonic (k + t) : ℝ) ≤ harmonic k + t / (k + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, harmonic_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : ((k : ℝ) + t + 1)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have e : ((t : ℝ) + 1) / (k + 1) = t / (k + 1) + ((k : ℝ) + 1)⁻¹ := by
      field_simp
    rw [e]
    linarith

/-- The harmonic numbers grow by at least `t/(m + t + 1)` over `t` steps above `m`. -/
theorem le_harmonic_add (m t : ℕ) : (harmonic m : ℝ) + t / (m + t + 1) ≤ harmonic (m + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, harmonic_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : ((t : ℝ) + 1) / (m + (t + 1) + 1) ≤ ((t : ℝ) + 1) / (m + t + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have e : ((t : ℝ) + 1) / (m + t + 1) = t / (m + t + 1) + ((m : ℝ) + t + 1)⁻¹ := by
      field_simp
    linarith

/-- `H_m ≤ H_k + (m - k)/(k + 1)` for all `m, k`. -/
theorem harmonic_le_add_div (m k : ℕ) :
    (harmonic m : ℝ) ≤ harmonic k + ((m : ℝ) - k) / (k + 1) := by
  rcases le_total k m with hkm | hmk
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have := harmonic_add_le k t
    push_cast
    rwa [show (k : ℝ) + t - k = t by ring]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmk
    have := le_harmonic_add m t
    push_cast
    rw [show (m : ℝ) - (m + t) = -t by ring, neg_div]
    linarith

/-- **The harmonic numbers are nonnegative**: `0 ≤ H_n`. -/
theorem harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ harmonic n :=
  (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)).trans (log_add_one_le_harmonic n)

end
