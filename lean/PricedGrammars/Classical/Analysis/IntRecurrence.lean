/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# Two-sided second-order recurrences on the integers

A real sequence `f : ℤ → ℝ` solving `a(n)·f(n+1) + b(n)·f(n−1) = f(n)` with positive coefficients
can be solved forward (for `f(n+1)` from `f(n)` and `f(n−1)`, since `a(n) > 0`) and backward (for
`f(n−1)`, since `b(n) > 0`), so it is determined by its values at `0` and `1`. This module states
the uniqueness on the whole line and on every half line `n ≤ y`, `y > 0`, where the recurrence holds
below `y`.

## Main results

* `eq_zero_of_two_sided_recurrence` — `a, b > 0`: a solution on all of `ℤ` vanishing at `0` and
  `1` vanishes everywhere.
* `eq_zero_of_recurrence_of_lt` — `a, b > 0`, `y > 0`: a solution of the recurrence at every
  `n < y` vanishing at `0` and `1` vanishes at every `n ≤ y`.

## Modeling decisions

* Coefficients and solutions are real sequences on `ℤ`; positivity of the coefficients is asked
  at every integer, which is what the forward and backward steps use.

## Scope

* Only uniqueness from two values is stated; the space of solutions, its positive cone and the
  growth of solutions are not treated here.

## Tags

recurrence, second-order linear recurrence, integers, uniqueness
-/

@[expose] public section

/-- **A two-sided second-order recurrence with positive coefficients is determined by two
values**: a real solution of `a(n)·f(n+1) + b(n)·f(n−1) = f(n)` with `a, b > 0` vanishing at `0`
and `1` vanishes everywhere. -/
theorem eq_zero_of_two_sided_recurrence {a b f : ℤ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hrec : ∀ n, a n * f (n + 1) + b n * f (n - 1) = f n) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (n : ℤ) : f n = 0 := by
  have hp : ∀ k : ℕ, f k = 0 ∧ f (k + 1) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have e := hrec ((k : ℤ) + 1)
      rw [add_sub_cancel_right, ih.1, ih.2, mul_zero, add_zero] at e
      push_cast
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h (ha _).ne'
      · rwa [add_assoc] at h
  have hn : ∀ k : ℕ, f (-(k : ℤ)) = 0 ∧ f (-(k : ℤ) + 1) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      refine ⟨?_, by rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring]; exact ih.1⟩
      have e := hrec (-(k : ℤ))
      rw [ih.1, ih.2, mul_zero, zero_add] at e
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h (hb _).ne'
      · rwa [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  rcases le_or_gt 0 n with hn' | hn'
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    exact (hp k).1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    exact (hn k).1

/-- A solution of a two-sided recurrence with positive coefficients, holding below `y > 0` and
vanishing at `0` and `1`, vanishes up to `y`. -/
theorem eq_zero_of_recurrence_of_lt {a b f : ℤ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    {y : ℤ} (hy : 0 < y) (hrec : ∀ n < y, a n * f (n + 1) + b n * f (n - 1) = f n) (h0 : f 0 = 0)
    (h1 : f 1 = 0) {n : ℤ} (hn : n ≤ y) : f n = 0 := by
  have hp : ∀ k : ℕ, (k : ℤ) + 1 ≤ y → f k = 0 ∧ f (k + 1) = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      intro hk
      have ih' := ih (by push_cast at hk; omega)
      refine ⟨by exact_mod_cast ih'.2, ?_⟩
      have e := hrec ((k : ℤ) + 1) (by push_cast at hk; omega)
      rw [add_sub_cancel_right, ih'.1, ih'.2, mul_zero, add_zero] at e
      push_cast
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h (ha _).ne'
      · rwa [add_assoc] at h
  rcases le_or_gt 0 n with hn' | hn'
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rcases k with _ | k
    · simpa using h0
    · exact_mod_cast (hp k (by push_cast at hn; omega)).2
  · have hm : ∀ k : ℕ, f (-(k : ℤ)) = 0 ∧ f (-(k : ℤ) + 1) = 0 := by
      intro k
      induction k with
      | zero => exact ⟨by simpa using h0, by simpa using h1⟩
      | succ k ih =>
        refine ⟨?_, by rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring]
                       exact ih.1⟩
        have e := hrec (-(k : ℤ)) (by omega)
        rw [ih.1, ih.2, mul_zero, zero_add] at e
        rcases mul_eq_zero.1 e with h | h
        · exact absurd h (hb _).ne'
        · rwa [show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    exact (hm k).1
