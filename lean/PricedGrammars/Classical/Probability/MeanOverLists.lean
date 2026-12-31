/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Means over lists of independent entries

Masses `w` on a type give, for every length `n`, masses on the lists of `n` entries, the product of
the masses of the entries. This module defines the mean of a function of a list under them, by
recursion on the length, and proves its arithmetic.

## Main definitions

* `ENNReal.meanOverLists` — the mean of a function of a list over `n` independent entries.

## Main results

* `ENNReal.meanOverLists_mono`, `ENNReal.meanOverLists_add`, `ENNReal.meanOverLists_const_mul`,
  `ENNReal.meanOverLists_const` — the mean is monotone and linear, and that of a constant is the
  constant where the masses sum to one.
* `ENNReal.monotone_meanOverLists` — the means of a function that does not decrease when entries are
  appended do not decrease with the length, where the masses sum to one.

## Modeling decisions

* The masses and the values are in `[0, ∞]`. The masses need not sum to one where a statement does
  not ask it.

## Scope

* Finite lists only; no measure on infinite sequences enters.

## Tags

list, independent entries, mean, extended nonnegative reals
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

variable {D : Type*} (w : D → ℝ≥0∞)

/-- The mean of a function of a list over `n` independent entries with the masses `w`. -/
def meanOverLists : ℕ → (List D → ℝ≥0∞) → ℝ≥0∞
  | 0, Φ => Φ []
  | n + 1, Φ => ∑' σ, w σ * meanOverLists n fun L => Φ (σ :: L)

/-- **The mean over lists is monotone**: a function at most another at every list has at most its
mean over `n` entries. -/
theorem meanOverLists_mono {Φ Ψ : List D → ℝ≥0∞} (h : ∀ L, Φ L ≤ Ψ L) (n : ℕ) :
    meanOverLists w n Φ ≤ meanOverLists w n Ψ := by
  induction n generalizing Φ Ψ with
  | zero => exact h _
  | succ n ih => exact ENNReal.tsum_le_tsum fun σ => mul_le_mul_right (ih fun L => h _) _

/-- **The mean over lists is additive**: the mean of a sum of two functions of a list is the sum of
their means. -/
theorem meanOverLists_add (Φ Ψ : List D → ℝ≥0∞) (n : ℕ) :
    meanOverLists w n (fun L => Φ L + Ψ L) = meanOverLists w n Φ + meanOverLists w n Ψ := by
  induction n generalizing Φ Ψ with
  | zero => rfl
  | succ n ih =>
    simp only [meanOverLists]
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun σ => by rw [ih, mul_add]

/-- **A constant factor comes out of the mean over lists.** -/
theorem meanOverLists_const_mul (c : ℝ≥0∞) (Φ : List D → ℝ≥0∞) (n : ℕ) :
    meanOverLists w n (fun L => c * Φ L) = c * meanOverLists w n Φ := by
  induction n generalizing Φ with
  | zero => rfl
  | succ n ih =>
    simp only [meanOverLists]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => by rw [ih, mul_left_comm]

variable {w} (hw : ∑' σ, w σ = 1)
include hw

/-- **The mean of a constant over lists is the constant**, where the masses sum to one. -/
theorem meanOverLists_const (c : ℝ≥0∞) (n : ℕ) : meanOverLists w n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [meanOverLists, ih]
    rw [ENNReal.tsum_mul_right, hw, one_mul]

/-- The mean of a function that does not decrease when entries are appended does not decrease when
the length grows by one, where the masses sum to one. -/
theorem meanOverLists_le_succ {Φ : List D → ℝ≥0∞} (hΦ : ∀ L L', Φ L ≤ Φ (L ++ L')) (n : ℕ) :
    meanOverLists w n Φ ≤ meanOverLists w (n + 1) Φ := by
  induction n generalizing Φ with
  | zero =>
    calc Φ [] = ∑' σ, w σ * Φ [] := by rw [ENNReal.tsum_mul_right, hw, one_mul]
      _ ≤ _ := ENNReal.tsum_le_tsum fun σ => mul_le_mul_right (hΦ [] [σ]) _
  | succ n ih =>
    exact ENNReal.tsum_le_tsum fun σ => mul_le_mul_right (ih fun L L' => hΦ (σ :: L) L') _

/-- **The means over lists are monotone in the length** for a function that does not decrease when
entries are appended, where the masses sum to one. -/
theorem monotone_meanOverLists {Φ : List D → ℝ≥0∞} (hΦ : ∀ L L', Φ L ≤ Φ (L ++ L')) :
    Monotone fun n => meanOverLists w n Φ := monotone_nat_of_le_succ (meanOverLists_le_succ hw hΦ)

end ENNReal
