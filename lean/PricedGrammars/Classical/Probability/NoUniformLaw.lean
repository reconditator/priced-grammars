/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# No uniform probability vector on a countably infinite set

A family in `[0, ∞]` constant on an infinite index type sums to `0` or to `∞`, never to `1`: no
probability mass function on an infinite type gives every point the same mass.

## Main results

* `ENNReal.tsum_ne_one_of_forall_eq` — on an infinite type, a constant family does not sum to `1`.
* `PMF.not_forall_apply_eq` — a probability mass function on an infinite type is not constant.

## Modeling decisions

* **Masses in `[0, ∞]`.** The sum is a `tsum` in `ℝ≥0∞`, so a constant positive family sums to
  `∞` with no summability side condition.

## Scope

Only the absence of a uniform vector is stated.

## Tags

probability mass function, uniform distribution, infinite set
-/

@[expose] public section

open scoped ENNReal

variable {α : Type*} [Infinite α]

/-- **A constant family on an infinite type does not sum to one**: it sums to `0` or to `∞`. -/
theorem ENNReal.tsum_ne_one_of_forall_eq {f : α → ℝ≥0∞} {c : ℝ≥0∞} (hf : ∀ a, f a = c) :
    ∑' a, f a ≠ 1 := by
  rw [show f = fun _ => c from funext hf]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hc]
    exact ENNReal.top_ne_one

/-- **No uniform law on an infinite type**: a probability mass function on an infinite type does
not give every point the same mass. -/
theorem PMF.not_forall_apply_eq (p : PMF α) (c : ℝ≥0∞) : ¬ ∀ a, p a = c :=
  fun h => ENNReal.tsum_ne_one_of_forall_eq h p.tsum_coe
